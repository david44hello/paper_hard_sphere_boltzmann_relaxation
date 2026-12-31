-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchFinite
public import BoltzmannRelaxation.Proofs.RangeFinish
public import BoltzmannRelaxation.Proofs.StretchLate
public import BoltzmannRelaxation.Proofs.WeakStability
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.RangeFinish
import all BoltzmannRelaxation.Proofs.RangeDecay
import all BoltzmannRelaxation.Proofs.WeakStability
import all BoltzmannRelaxation.Proofs.LateStage

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 2600000

def v_Reached (α : ℕ → Stretch) (p W : ℝ) (k : ℕ → ℝ → Torus3 × Vec3 → ℝ)
    (N : ℕ → ℝ × Torus3 × Vec3 → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ P : ℝ, W ≤ P ∧ ∀ D : ℝ, 0 < D →
    ∀ᶠ n in atTop, ∃ (B : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ),
      @v_ApproxOn (α n) p T B (k n) (N n) ∧ @v_IsMild3DSolOn (α n) p T h ∧ h 0 = k n 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k n t z|) ≤ D

lemma v_weak_reached (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBoundedDiagonal)
    {α : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (α n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (α n).factor ≤ 2)
    {p A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hA : 1 ≤ A) (hf : ∀ s : Stretch, @v_IsMild3DSol s p f) (hpar : ParallelProfile f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    v_Reached α p (A + (A+A)) (fun n => @v_comparison (α n) f (h n))
      (fun n => residual (@v_comparison (α n) f (h n)) f) := by
  intro T hT
  let N := fun n => residual (@v_comparison (α n) f (h n)) f
  have hft (s) := v_c_global_on (speed := s) (hf s) hT.le
  have hc' := fun t (ht : t ∈ Icc (0:ℝ) T) => hc t ht.1
  obtain ⟨B,hB,ha,_,he⟩ := v_weak_comparison (a := α) (b := b) hZ4 hZ5 hBD hGLPS ha ha2 hp hT hA hft hpar hm hn hb hc' hw
  have hA' := zero_le_one.trans hA
  have hW : 1 ≤ A + (A+A) := hA.trans (le_add_of_nonneg_right (add_nonneg hA' hA'))
  obtain ⟨P,R,δ,hP,hR,hδ,hreach⟩ := v_reach_approximation hZ4 hZ5 hp hT hW hB
  have hev : ∀ᶠ n in atTop, defectMass T (N n) ≤ ENNReal.ofReal δ :=
    he.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have hlim : Tendsto (fun n => R * (defectMass T (N n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp he).const_mul R
  refine ⟨P,hP,?_⟩
  intro D hD
  filter_upwards [hev,hlim.eventually (ge_mem_nhds hD)] with n hn' hnd
  obtain ⟨g,hg,hg0,hgb,hgi⟩ := @hreach (α n) _ _ (ha n)
    (fun t ht => v_comparison_bound (speed := α n) (hft (α n)) ht hA' (hb n) hc') hn'
  exact ⟨B,g,ha n,hg,hg0,hgb,fun t ht => (hgi t ht).trans hnd⟩

lemma v_Reached.early {α : ℕ → Stretch} (hZ4 : ZhuGainLossZ4) {p W : ℝ}
    {k : ℕ → ℝ → Torus3 × Vec3 → ℝ} {N : ℕ → ℝ × Torus3 × Vec3 → ℝ}
    (hr : v_Reached α p W k N) (hp : 6 < p) {a : ℝ} (ha : 0 < a) :
    ∃ P : ℝ, W ≤ P ∧ ∀ᶠ n in atTop, ∀ T ≥ a, ∀ h : ℝ → Torus3 × Vec3 → ℝ,
      @v_IsMild3DSolOn (α n) p T h → h 0 = k n 0 →
        weightedSupENN3D p (h a) ≤ ENNReal.ofReal P := by
  obtain ⟨P,hP,hgood⟩ := hr a ha
  refine ⟨P,hP,?_⟩
  filter_upwards [hgood 1 zero_lt_one] with n hn
  obtain ⟨_,g,_,hg,he,hb,_⟩ := hn
  intro T hT h hh hh0
  letI : Stretch := α n
  rw [c_sup_congr (v_c_local_unique hZ4 hp ha.le (v_c_restrict hh hT) hg
    (hh0.trans he.symm) a ⟨ha.le,le_rfl⟩)]
  exact hb a ⟨ha.le,le_rfl⟩

variable [speed : Stretch]

private lemma v_uniform_reference {p m θ : ℝ} {u : Vec3}
    {f : ℝ → Torus3 × Vec3 → ℝ} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hf : v_IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)) :
    ∃ A : ℝ, ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨B,hB,hM⟩ := c_max_sup hp0 hm hθ u
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (hconv.eventually (ge_mem_nhds zero_lt_one)))
  obtain ⟨C,_,hC⟩ := hf.bounded_on_Icc a (ha a le_rfl).1
  refine ⟨max C (1+B),?_⟩
  intro t ht
  rcases le_total t a with h|h
  · exact (hC t ⟨ht,h⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hd := c_sup_le (c_diff_finite (u := u) hp0 hm hθ
    (v_c_finite (v_c_global_on hf ht) ⟨ht,le_rfl⟩)) (ha t h).2
  exact (c_add_back zero_le_one hB hd hM).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

lemma v_uniform_envelope {p m θ M : ℝ} {u : Vec3}
    {f : ℝ → Torus3 × Vec3 → ℝ} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hf : v_IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)) :
    ∃ A : ℝ, 1 ≤ A ∧ M ≤ A ∧ ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A := by
  obtain ⟨C,hC⟩ := v_uniform_reference hp hm hθ hf hconv
  exact ⟨max 1 (max M C),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    fun t ht => (hC t ht).trans (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

private lemma v_stabilizes_of_weak (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBoundedDiagonal)
    (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    {p M m θ : ℝ} {u : Vec3} {α : ℕ → Stretch} {f : ℝ → Torus3 × Vec3 → ℝ}
    {β : Stretch} (hα : Tendsto (fun n => (α n).factor) atTop (𝓝 β.factor))
    (hα2 : ∀ n, (α n).factor ≤ 2)
    (hp : 6 < p) (hf : ∀ s : Stretch, @v_IsMild3DSol s p f) (hpar : ParallelProfile f)
    (hm : 0 < m) (hθ : 0 < θ)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0))
    (h : ℕ → Torus3 × Vec3 → ℝ)
    (hd : ∀ n, Datum p (h n)) (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ᶠ n in atTop, @v_Relaxes (α n) p C rate (h n) := by
  obtain ⟨A,hA,hMA,hfA⟩ := v_uniform_envelope (speed := speed) (M := M) hp hm hθ (hf speed) hconv
  have hA0 := zero_le_one.trans hA
  have hmh := fun n => (hd n).meas
  have hnh := fun n => (hd n).nonneg
  have hbh := fun n => (hb n).trans (ENNReal.ofReal_le_ofReal hMA)
  let W := A + (A+A)
  have hW : 0 ≤ W := add_nonneg hA0 (add_nonneg hA0 hA0)
  let k := fun n => @v_comparison (α n) f (h n)
  let N := fun n => residual (k n) f
  have hk (n) (t) (ht : 0 ≤ t) : weightedSupENN3D p (k n t) ≤ ENNReal.ofReal W :=
    v_comparison_bound (speed := α n) (v_c_global_on (speed := α n) (hf (α n)) ht) ⟨ht,le_rfl⟩ hA0 (hbh n) (fun s hs => hfA s hs.1)
  have hr : v_Reached α p W k N := v_weak_reached (α := α) (b := β) hZ4 hZ5 hBD hGLPS hα hα2 hp hA hf hpar hmh hnh hbh hfA hw
  obtain ⟨δ,r,hδ,hr0,hfinish⟩ := v_near_finish hZ4 hZ5 hCIP hGLPS3 u hp hm hθ
  obtain ⟨ε,hε,hup⟩ := v_flux_upgrade hZ4 hZ5 u hp hm hθ hr0
  obtain ⟨ρ,c,hρ,hc,hν⟩ := decay_frequency hp u hm hθ
  let q := (p+4)/2
  have hq : 5 < q := by unfold q; linarith
  have hqp : q < p-1 := by unfold q; linarith
  obtain ⟨b,hb0,hwait⟩ := v_late_flux hZ5 hp hq (by linarith : q ≤ p) (half_pos hε) hc
  obtain ⟨a,ha,hlate⟩ := v_late_stage hZ4 hZ5 hp hq hqp hm hθ hA0 (half_pos hε)
    hc hρ hb0 hν hf hconv hfA hmh hnh hbh
  obtain ⟨U,hU,hUa⟩ := hr.early hZ4 hp ha
  have hU0 := hW.trans hU
  obtain ⟨L,hL,hacc⟩ := hwait (U+W) (add_nonneg hU0 hW)
  obtain ⟨V,hV,hVa⟩ := hr.early hZ4 hp (add_pos ha hL)
  obtain ⟨T,hT,hup'⟩ := hup V (hW.trans hV)
  let H := a+L+T
  have hH : 0 < H := add_pos (add_pos ha hL) hT
  obtain ⟨P,hP,hreach⟩ := hr H hH
  have hP0 := hW.trans hP
  obtain ⟨D,hD,hfl⟩ := hacc H P hH hP0
  obtain ⟨C,rate,hC,hrate,hfinal⟩ := hfinish H P hH hP0
  refine ⟨C,rate,hC,hrate,?_⟩
  have hev : ∀ᶠ n in atTop, (α n).factor ≤ 1+δ := Eventually.of_forall fun n => (hα2 n).trans (by linarith)
  filter_upwards [hUa,hVa,hreach D hD,hev] with n hu hv hn hαn
  letI : Stretch := α n
  obtain ⟨B,w,hk',hw',he,hb',hi⟩ := hn
  have hu' := hu H (by unfold H; linarith) w hw' he
  have hv' := hv H (le_add_of_nonneg_right hT.le) w hw' he
  have hflux := hfl a B w (k n) (N n) ha.le hw' hk'
    (fun s hs => ⟨hb' s hs,(hk n s hs.1).trans (ENNReal.ofReal_le_ofReal hP)⟩)
    (c_sub_bound hU0 hW hu' (hk n a ha.le)) (fun s hs => (hlate n s hs.1).2) hi
  rw [← v_comparison_initial f (hnh n)]
  change v_Relaxes p C rate (k n 0)
  rw [← he]
  refine hfinal hαn w hw' hb' (hup' (a+L) (add_pos ha hL).le w hw' hv' ?_)
  intro t ht
  exact flux_triangle hε (c_slice_meas hw'.meas t) (c_slice_meas hk'.meas t)
    (hflux t ht) (hlate n t ((le_add_of_nonneg_right hL.le).trans ht.1)).1

end BoltzmannRelaxation.PartII
