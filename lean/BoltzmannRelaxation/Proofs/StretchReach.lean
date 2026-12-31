-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
public import BoltzmannRelaxation.Proofs.StretchDrift
public import BoltzmannRelaxation.Proofs.StretchLocal
public import BoltzmannRelaxation.Proofs.StretchDefect
public import BoltzmannRelaxation.Proofs.ApproxReach
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.StretchLocal
import all BoltzmannRelaxation.Proofs.StretchDefect
import all BoltzmannRelaxation.Proofs.DefectRise
import all BoltzmannRelaxation.Proofs.DefectFlux
import all BoltzmannRelaxation.Proofs.FluxReach
import all BoltzmannRelaxation.Proofs.ApproxReach

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

set_option maxHeartbeats 1700000

structure v_ApproxOn (p T B : ℝ) (k : ℝ → Torus3 × Vec3 → ℝ)
    (N : ℝ × Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ k t z
  measN : Measurable N
  boundN : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume,
    |N (t,z)| ≤ B * ang z.2 ^ (1-p)
  mild_eq : ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => Q (fun v => k s ((v_shift3D s z).1, v)) z.2 -
      N (s, v_shift3D s z)) volume 0 t ∧
    k t (v_shift3D t z) = k 0 z + ∫ s in (0 : ℝ)..t,
      (Q (fun v => k s ((v_shift3D s z).1, v)) z.2 - N (s, v_shift3D s z))

private lemma v_error_lines {p B T : ℝ} {k : ℝ → CPhase → ℝ} {N : ℝ × CPhase → ℝ}
    (hk : v_ApproxOn p T B k N) :
    ∀ᵐ w : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      |N (s, v_shift3D s w)| ≤ B * ang w.2 ^ (1-p) := by
  have hm : MeasurableSet {z : ℝ × CPhase |
      |N (z.1, v_shift3D z.1 z.2)| ≤ B * ang z.2.2 ^ (1-p)} := by
    simp only [← Real.norm_eq_abs]
    apply measurableSet_le
    · exact (hk.measN.comp (measurable_fst.prodMk v_core_shift3D_meas)).norm
    · exact measurable_const.mul ((c_ang_meas.comp measurable_snd.snd).pow_const _)
  apply (Measure.ae_ae_comm hm).mp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (v_c_shift_mp s).quasiMeasurePreserving.ae (hk.boundN s hs)

private lemma v_defect_lines (hZ5 : ZhuCarlemanZ5)
    {p P t2 ε B : ℝ} (hB : 0 ≤ B) (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ [sv : Stretch], ∀ T : ℝ, 0 < T → T ≤ t2 →
      ∀ (h k : ℝ → CPhase → ℝ) (N : ℝ × CPhase → ℝ),
        v_IsMild3DSolOn p T h → v_ApproxOn p T B k N → h 0 = k 0 →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        ∀ b : ℝ, 0 ≤ b →
          (∀ s ∈ Icc (0 : ℝ) T,
            fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
          ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z : CPhase ∂volume,
            |h t z - k t z| ≤ B * t2 * ang z.2 ^ (1-p) +
              ε + L * v_cTravel (fun s y => h s y - k s y) t z := by
  let e := ε / t2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C, hC, hsrc⟩ := c_source_difference hZ5 hp hP he
  refine ⟨C, hC, ?_⟩
  intro sv T hT hT' h k N hh hk heq hb b hb' hflux t ht
  let d := fun s y => h s y - k s y
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hhb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).1
  have hkb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).2
  have hdb : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hhb s hs) (hkb s hs)
  have hgood := (v_c_good_lines hh.meas hhb).and
    ((v_c_good_lines hk.meas hkb).and ((v_c_good_lines hd hdb).and
      ((v_c_point_lines hP hh.meas hhb).and (v_c_point_lines hP hk.meas hkb))))
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hgood,
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae (v_error_lines hk),
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae hh.mild_eq,
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae hk.mild_eq] with z hz hN hh' hk'
  let w := v_shift3D (-t) z
  let f := fun s => (cMoment d s (v_shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hm : Measurable (fun s : ℝ => (s, (v_shift3D s w).1)) :=
      measurable_id.prodMk
        (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
    exact ((c_moment_meas hd).comp hm).ennreal_toReal
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b := by
    filter_upwards [hz.2.2.1, ae_restrict_mem measurableSet_Icc] with s hs hs'
    have hm := hs.2.trans (hflux s (hsub hs'))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
      (le_of_eq (ENNReal.toReal_ofReal hb'))
  obtain ⟨hi, htravel⟩ := c_travel_integral ht.1 hb' hfm hfn hfb
  have hboth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      cRise (v_cPathDiff h k w) (v_cPathSource h k w) s ≤ e + C * f s ∧
      cRise (v_cPathDiff k h w) (v_cPathSource k h w) s ≤ e + C * f s := by
    filter_upwards [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs' hd' hv hv' hst
    let x := (v_shift3D s w).1
    let F := fun u => h s (x, u)
    let G := fun u => k s (x, u)
    have hf : CVelProfile p P F :=
      ⟨(c_slice_meas hh.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hh.nonneg s (hsub hst) (x, u), hs.1⟩
    have hg : CVelProfile p P G :=
      ⟨(c_slice_meas hk.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hk.nonneg s (hsub hst) (x, u), hs'.1⟩
    have hfe : f s = ∫ u : Vec3, ang u * |F u - G u| :=
      c_moment_real (d := d) (x := x) hp (add_nonneg hP hP)
        (c_slice_meas hd s) hd'.1
    have hfe' : f s = ∫ u : Vec3, ang u * |G u - F u| := by
      rw [hfe]
      apply integral_congr_ae
      filter_upwards with u
      rw [abs_sub_comm]
    have hpos : 0 ≤ e + C * f s := add_nonneg he.le (mul_nonneg hC.le (hfn s))
    constructor
    · by_cases hsg : 0 ≤ v_cPathDiff h k w s
      · rw [cRise, Set.indicator_of_mem
          (show s ∈ {s | 0 ≤ v_cPathDiff h k w s} from hsg)]
        refine max_le ?_ hpos
        rw [hfe]
        exact hsrc F G hf hg w.2 hv' (sub_nonneg.mp hsg)
      · rw [cRise, Set.indicator_of_notMem
          (show s ∉ {s | 0 ≤ v_cPathDiff h k w s} from hsg)]
        exact hpos
    · by_cases hsg : 0 ≤ v_cPathDiff k h w s
      · rw [cRise, Set.indicator_of_mem
          (show s ∈ {s | 0 ≤ v_cPathDiff k h w s} from hsg)]
        refine max_le ?_ hpos
        rw [hfe']
        exact hsrc G F hg hf w.2 hv (sub_nonneg.mp hsg)
      · rw [cRise, Set.indicator_of_notMem
          (show s ∉ {s | 0 ≤ v_cPathDiff k h w s} from hsg)]
        exact hpos
  let E := fun s => N (s, v_shift3D s w)
  let R := B * ang z.2 ^ (1-p)
  have hR : 0 ≤ R := mul_nonneg hB (Real.rpow_nonneg (ang_pos _).le _)
  have hE : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |E s| ≤ R :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hN
  have hm : Measurable (fun s : ℝ => (s, v_shift3D s w)) :=
    measurable_id.prodMk (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const))
  have heq' : v_cPathDiff h k w 0 = 0 := by simp [v_cPathDiff, heq]
  have hfwd : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => v_cPathSource h k w s + E s) volume 0 r ∧
      v_cPathDiff h k w r = v_cPathDiff h k w 0 +
        ∫ s in (0 : ℝ)..r, v_cPathSource h k w s + E s := by
    intro r hr
    have h₁ := hh' r (hsub hr)
    have h₂ := hk' r (hsub hr)
    have he : (fun s => v_cPathSource h k w s + E s) =
        fun s => Q (fun u => h s ((v_shift3D s w).1, u)) w.2 -
          (Q (fun u => k s ((v_shift3D s w).1, u)) w.2 - N (s, v_shift3D s w)) := by
      funext s
      unfold v_cPathSource E
      ring
    rw [he]
    refine ⟨h₁.1.sub h₂.1, ?_⟩
    unfold v_cPathDiff w
    rw [v_c_shift_zero, h₁.2, h₂.2, intervalIntegral.integral_sub h₁.1 h₂.1]
    ring
  have hrev : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => v_cPathSource k h w s + -E s) volume 0 r ∧
      v_cPathDiff k h w r = v_cPathDiff k h w 0 +
        ∫ s in (0 : ℝ)..r, v_cPathSource k h w s + -E s := by
    intro r hr
    have he : (fun s => v_cPathSource k h w s + -E s) =
        fun s => -(v_cPathSource h k w s + E s) := by
      funext s
      unfold v_cPathSource
      ring
    rw [he]
    refine ⟨(hfwd r hr).1.neg, ?_⟩
    rw [intervalIntegral.integral_neg]
    have he' := (hfwd r hr).2
    unfold v_cPathDiff at *
    linarith only [he']
  have h₁ := rise_estimate ht.1 ((hh.meas.comp hm).sub (hk.meas.comp hm)) heq'
      hfwd hi (hboth.mono fun _ hs => hs.1) hE
  have h₂ := rise_estimate ht.1 ((hk.meas.comp hm).sub (hh.meas.comp hm))
      (show v_cPathDiff k h w 0 = 0 by simp [v_cPathDiff, heq]) hrev hi
      (hboth.mono fun _ hs => hs.2) (hE.mono fun s hs => by simpa using hs :
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |-E s| ≤ R)
  have hw : v_shift3D t w = z := by
    unfold w
    rw [v_c_shift_add, neg_add_cancel, v_c_shift_zero]
  change h t (v_shift3D t w) - k t (v_shift3D t w) ≤ _ at h₁
  change k t (v_shift3D t w) - h t (v_shift3D t w) ≤ _ at h₂
  rw [hw] at h₁ h₂
  have hrt : (e + R) * t ≤ B * t2 * ang z.2 ^ (1-p) + ε := by
    apply (mul_le_mul_of_nonneg_left (ht.2.trans hT') (add_nonneg he.le hR)).trans
    have he' : e * t2 = ε := div_mul_cancel₀ _ ht2.ne'
    unfold R
    rw [add_mul, he']
    exact le_of_eq (by ring)
  change |h t z - k t z| ≤ B * t2 * ang z.2 ^ (1-p) + ε +
    C * ∫ s in Icc (0 : ℝ) t, f s
  exact (abs_sub_le_iff.mpr ⟨h₁,h₂⟩).trans (add_le_add hrt le_rfl)

lemma v_defect_flux (hZ5 : ZhuCarlemanZ5) {p A B T : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P : ℝ, 0 ≤ P → ∃ D : ℝ, 0 < D ∧ ∀ [sv : Stretch],
      ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        v_IsMild3DSolOn p S h → v_ApproxOn p S B k N → h 0 = k 0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) →
        (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (k t) ≤ ENNReal.ofReal A) →
        (∀ t ∈ Icc (0 : ℝ) S,
          (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤ D) →
        ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal M := by
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  obtain ⟨K', hK', hflux'⟩ := flux_constant (p := p - 1) (by linarith)
  let a : Torus3 × Vec3 → ℝ := fun z => B * T * ang z.2 ^ (1-p)
  have hma : Measurable a := measurable_const.mul
    ((c_ang_meas.comp measurable_snd).pow_const _)
  have hna (z) : 0 ≤ a z :=
    mul_nonneg (mul_nonneg hB hT.le) (Real.rpow_nonneg (ang_pos _).le _)
  have hfa : fluxNorm3D a ≤ ENNReal.ofReal (K' * (B * T)) := by
    apply hflux' _ (mul_nonneg hB hT.le)
    apply c_bound_of_ae
    filter_upwards with z
    rw [abs_of_nonneg (hna z)]
    unfold a
    rw [mul_left_comm, ← Real.rpow_add (ang_pos _), show p - 1 + (1 - p) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine ⟨K * A + (K' * (B * T) + 2), by positivity, ?_⟩
  intro P hP
  let W := P + A
  have hW : 0 ≤ W := add_nonneg hP hA
  obtain ⟨δ, hδ, havg⟩ := v_c_spatial_average hp hW hT zero_lt_one
  obtain ⟨L, hL, hline⟩ := v_defect_lines hZ5 hB hp hW hT hδ
  obtain ⟨C, hC, hspace⟩ := havg L hL
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro sv S hS hST h k N hh hk heq hb hc herr t ht
  let d := fun s z => h s z - k s z
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hdb (s) (hs : s ∈ Icc (0 : ℝ) S) :
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal W :=
    c_sub_bound hP hA (hb s hs) (hc s hs)
  have hline' := hline S hS hST h k N hh hk heq
    (fun s hs => ⟨(hb s hs).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hA)),
      (hc s hs).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hP))⟩)
    (K * W) (mul_nonneg hK.le hW) (fun s hs => hflux _ hW _ (hdb s hs)) t ht
  let g := fun z => max (|d t z| - a z) 0
  have hng (z) : 0 ≤ g z := le_max_right _ _
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) S := Icc_subset_Icc le_rfl ht.2
  have hfg : fluxNorm3D g ≤ ENNReal.ofReal 2 := by
    have h := hspace t C⁻¹ ht.1 (ht.2.trans hST) (inv_pos.mpr hC).le d hd
      (fun s hs => hdb s (hsub hs)) (fun s hs => herr s (hsub hs)) g
    rw [mul_inv_cancel₀ hC.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
    apply h
    · filter_upwards with z
      rw [abs_of_nonneg (hng z)]
      exact max_le (sub_le_self _ (hna z)) (abs_nonneg _)
    · filter_upwards [hline'] with z hz
      rw [abs_of_nonneg (hng z)]
      have htr : 0 ≤ v_cTravel d t z := integral_nonneg fun _ => ENNReal.toReal_nonneg
      change |d t z| ≤ a z + δ + L * v_cTravel d t z at hz
      exact max_le (by linarith only [hz]) (add_nonneg hδ.le (mul_nonneg hL.le htr))
  have hfd : fluxNorm3D (d t) ≤ fluxNorm3D a + fluxNorm3D g := by
    apply c_flux_dom hma
    filter_upwards with z
    rw [abs_of_nonneg (hna z), abs_of_nonneg (hng z)]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have hfh : fluxNorm3D (h t) ≤ fluxNorm3D (k t) + fluxNorm3D (d t) := by
    apply c_flux_dom (c_slice_meas hk.meas t)
    filter_upwards with z
    have he : k t z + d t z = h t z := by unfold d; ring
    exact he ▸ (abs_add_le (k t z) (d t z))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hfh.trans (add_le_add (hflux _ hA _ (hc t ht)) (hfd.trans (add_le_add hfa hfg)))

lemma v_flux_reach
    (hZ4 : ZhuGainLossZ4) {p T A L : ℝ}
    (hp : 6 < p) (hT : 0 < T)
    (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ M : ℝ, A ≤ M ∧ ∀ [sv : Stretch],
      ∀ h0 : (Torus3 × Vec3) → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal A →
        (∀ S : ℝ, 0 < S → S ≤ T →
          ∀ h : ℝ → (Torus3 × Vec3) → ℝ, v_IsMild3DSolOn p S h → h 0 = h0 →
            (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
            ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal L) →
        ∃ h : ℝ → (Torus3 × Vec3) → ℝ, v_IsMild3DSolOn p T h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ M := by
  obtain ⟨η, C, hη, hη', hC, hcloc⟩ := v_lem_Cloc hZ4 p hp
  have hA0 : 0 ≤ A := by linarith
  let B := max A (η⁻¹ * A * Real.exp (η⁻¹ * C * (L * T)))
  have hAB : A ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hA.trans hAB
  have hB0 : 0 ≤ B := hA0.trans hAB
  let M := max B (2 * B / η)
  have hBM : B ≤ M := le_max_left _ _
  have hM : 2 * B / η ≤ M := le_max_right _ _
  refine ⟨M, hAB.trans hBM, ?_⟩
  intro sv h0 hm hn hb hcontrol
  obtain ⟨hlocal,hgrowth⟩ := @hcloc sv
  obtain ⟨τ, hτ, hloc⟩ := hlocal B hB
  have hboot : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → (Torus3 × Vec3) → ℝ, v_IsMild3DSolOn p S h → h 0 = h0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro S hS hST h hh he hbound t ht
    have hq' := hcontrol S hS hST h hh he hbound
    have hfi := c_flux_integral_bound (h := h) ht.1 hL
      (fun s hs => hq' s ⟨hs.1, hs.2.trans ht.2⟩)
    have hfi' : cFluxInt h t ≤ L * T :=
      hfi.trans (mul_le_mul_of_nonneg_left (ht.2.trans hST) hL)
    have h00 : weightedNorm3D p (h 0) ≤ A := by
      rw [he]
      exact c_norm_le hA0 hb
    have hexp : Real.exp (η⁻¹ * C * cFluxInt h t) ≤
        Real.exp (η⁻¹ * C * (L * T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfi' (by positivity))
    refine (hgrowth S h hS.le hh t ht).trans ?_
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h00 (by positivity))
      hexp (Real.exp_pos _).le (by positivity)
  have hind : ∀ n : ℕ, ∀ S : ℝ, 0 < S → S ≤ T → S ≤ (n : ℝ) * τ →
      ∃ h : ℝ → (Torus3 × Vec3) → ℝ, v_IsMild3DSolOn p S h ∧ h 0 = h0 ∧
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro S hS _ hSn
      simp only [Nat.cast_zero, zero_mul] at hSn
      exact False.elim ((not_le_of_gt hS) hSn)
    | succ n ih =>
      intro S hS hST hSn
      rw [Nat.cast_succ, add_mul, one_mul] at hSn
      by_cases hsmall : S ≤ τ
      · obtain ⟨h, hh, he, hbound, _⟩ := hloc h0 hm hn
          (hb.trans (ENNReal.ofReal_le_ofReal hAB))
        have hh' := v_c_restrict hh hsmall
        refine ⟨h, hh', he, hboot S hS hST h hh' he ?_⟩
        intro t ht
        exact (hbound t ⟨ht.1, ht.2.trans hsmall⟩).trans hM
      · let a := S - τ
        have ha : 0 < a := sub_pos.mpr (lt_of_not_ge hsmall)
        have haS : a ≤ S := sub_le_self _ hτ.le
        have han : a ≤ (n : ℝ) * τ := by unfold a; linarith
        obtain ⟨h, hh, he, hbound⟩ := ih a ha (haS.trans hST) han
        have hat : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
        have hac := c_sup_le (v_c_finite hh hat) (hbound a hat)
        obtain ⟨k, hk, hk0, hkb, _⟩ := hloc (h a) (c_slice_meas hh.meas a)
          (hh.nonneg a hat) hac
        have hsum : a + τ = S := sub_add_cancel _ _
        have hj := v_c_join_on ha.le hτ.le hh hk hk0
        rw [hsum] at hj
        have hj0 : cJoin a h k 0 = h0 := (c_join_left ha.le).trans he
        refine ⟨cJoin a h k, hj, hj0, hboot S hS hST _ hj hj0 ?_⟩
        intro t ht
        rcases le_total t a with hta | hat'
        · rw [c_join_left hta]
          exact (hbound t ⟨ht.1, hta⟩).trans hBM
        · rw [c_join_right hk0 hat']
          exact (hkb (t - a) ⟨sub_nonneg.mpr hat', by linarith [ht.2]⟩).trans hM
  obtain ⟨n, hn'⟩ := exists_nat_gt (T / τ)
  obtain ⟨h, hh, he, hbound⟩ := hind n T hT le_rfl ((div_lt_iff₀ hτ).mp hn').le
  exact ⟨h, hh, he, fun t ht => (hbound t ht).trans hBM⟩

lemma v_ApproxOn.restrict {p T S B : ℝ} {k : ℝ → Torus3 × Vec3 → ℝ}
    {N : ℝ × Torus3 × Vec3 → ℝ} (hk : v_ApproxOn p T B k N) (h : S ≤ T) :
    v_ApproxOn p S B k N := by
  have hs : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc le_rfl h
  refine ⟨hk.meas, fun t ht => hk.nonneg t (hs ht), hk.measN,
    fun t ht => hk.boundN t (hs ht), ?_⟩
  filter_upwards [hk.mild_eq] with z hz
  exact fun t ht => hz t (hs ht)

lemma v_defect_control (hZ4 : ZhuGainLossZ4) {p T P B : ℝ}
    (hp : 6 < p) (hT : 0 < T) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ [sv : Stretch],
      ∀ (k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
      v_ApproxOn p T B k N → defectMass T N < ⊤ →
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
      ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSolOn p S h → h 0 = k 0 →
      (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) →
      ∀ t ∈ Icc (0 : ℝ) S, (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤
        R * (defectMass T N).toReal := by
  obtain ⟨C, hC, hstab⟩ := v_defect_stability hZ4 p hp
  refine ⟨Real.exp (C * P * T), Real.exp_pos _, ?_⟩
  intro sv k N hk hfin hb S hS hST h hh he hc
  let μ := (volume.restrict (Ioo (0:ℝ) T)).prod (volume : Measure (Torus3 × Vec3))
  let f := fun z : ℝ × Torus3 × Vec3 => ang z.2.2 ^ 2 * |N z|
  have hfn : ∀ᵐ z ∂μ, 0 ≤ f z :=
    ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hfm : Measurable f := by
    simp only [f, ← Real.norm_eq_abs]
    exact ((c_ang_meas.comp measurable_snd.snd).pow_const (2 : ℕ)).mul hk.measN.norm
  have hfi : Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hchange : (∫⁻ z, ‖f z‖ₑ ∂μ) = defectMass T N := by
      apply lintegral_congr_ae
      filter_upwards [hfn] with z hz
      rw [Real.enorm_eq_ofReal hz]
    exact hchange ▸ hfin
  have hn : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ z ∂volume, |N (t, z)| ≤ B := by
    intro t ht
    filter_upwards [hk.boundN t ht] with z hz
    exact hz.trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang _) (by linarith)))
  obtain ⟨J, hJ, heq, hj⟩ := v_source_paths hT.le hB hk.measN hn hfi
  have hJmass : (∫ z, J z) = (defectMass T N).toReal := by
    rw [heq]
    exact integral_eq_lintegral_of_nonneg_ae hfn hfi.aestronglyMeasurable
  have hsub : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc le_rfl hST
  have hstep := hstab S P hS.le hP h k hh.meas hk.meas
    (fun t ht z => ⟨hh.nonneg t ht z, hk.nonneg t (hsub ht) z⟩)
    (fun t ht => ⟨hc t ht, hb t (hsub ht)⟩) N J B hk.measN hJ hB
  have hje : ∀ᵐ z ∂volume,
      (∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) S), |N (s, v_shift3D s z)| ≤ B) ∧
      ∀ t ∈ Icc (0 : ℝ) S, ang z.2 ^ 2 * (∫ s in (0 : ℝ)..t, |N (s, v_shift3D s z)|) ≤ J z := by
    filter_upwards [hj] with z hz
    exact ⟨ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hST) le_rfl) hz.1,
      fun t ht => hz.2 t (hsub ht)⟩
  intro t ht
  refine (hstep hje ?_ t ht).trans ?_
  · filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
    exact fun r hr => ⟨(hz r hr).2, (hz' r (hsub hr)).2⟩
  · simp only [he, sub_self, abs_zero, mul_zero, integral_zero, zero_add, hJmass]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) (by positivity)))
      ENNReal.toReal_nonneg

theorem v_reach_approximation (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p T A B : ℝ} (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ P R δ : ℝ, A ≤ P ∧ 0 < R ∧ 0 < δ ∧ ∀ [sv : Stretch],
      ∀ (k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
      v_ApproxOn p T B k N →
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k t) ≤ ENNReal.ofReal A) →
      defectMass T N ≤ ENNReal.ofReal δ →
      ∃ h : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSolOn p T h ∧ h 0 = k 0 ∧
        (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
        ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤
          R * (defectMass T N).toReal := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨L, hL, hflux⟩ := v_defect_flux hZ5 hp hA' hB hT
  obtain ⟨P, hP, hreach⟩ := v_flux_reach hZ4 hp hT hA hL
  have hP' := hA'.trans hP
  obtain ⟨D, hD, hd⟩ := hflux P hP'
  obtain ⟨R, hR, hr⟩ := v_defect_control hZ4 hp hT hP' hB
  refine ⟨P, R, D/R, hP, hR, div_pos hD hR, ?_⟩
  intro sv k N hk hb he
  have hfin := lt_of_le_of_lt he ENNReal.ofReal_lt_top
  have hcontrol := hr k N hk hfin (fun t ht =>
    (hb t ht).trans (ENNReal.ofReal_le_ofReal hP))
  have hsmall : R * (defectMass T N).toReal ≤ D := by
    rw [mul_comm, ← le_div_iff₀ hR]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (le_of_eq (ENNReal.toReal_ofReal (div_pos hD hR).le))
  have hz : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,hT.le⟩
  have hstart := hreach (k 0) (c_slice_meas hk.meas 0) (hk.nonneg 0 hz) (hb 0 hz)
  have hs : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSolOn p S h → h 0 = k 0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ P) →
        ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal L := by
    intro S hS hST h hh heq hbounds
    have hsup := fun t (ht : t ∈ Icc (0 : ℝ) S) =>
      c_sup_le (v_c_finite hh ht) (hbounds t ht)
    apply hd S hS hST h k N hh (hk.restrict hST) heq hsup
      (fun t ht => hb t ⟨ht.1, ht.2.trans hST⟩)
    exact fun t ht => (hcontrol S hS hST h hh heq hsup t ht).trans hsmall
  obtain ⟨h, hh, heq, hbounds⟩ := hstart hs
  have hsup := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    c_sup_le (v_c_finite hh ht) (hbounds t ht)
  exact ⟨h, hh, heq, hsup, hcontrol T hT le_rfl h hh heq hsup⟩

end BoltzmannRelaxation.PartII
