-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartB_LinearDecayBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Weighted mild solutions of `∂ₜ f + v · ∇ₓ f = G f + F - ν f` -/

/-- `g` is measurable and bounded by `A` in the supremum norm with weight `w`. -/
private def LinWB (w : Vec3 → ℝ) (A : ℝ) (g : Vec3 → ℝ) : Prop :=
  Measurable g ∧ ∀ v, w v * |g v| ≤ A

/-- A linear gain operator `G` that is dominated by the damping `ν` in the weight `w`:
its norm is at most `α (ν + Λ)` with `α < 1`, where `Λ` is the exponential rate that results. -/
private structure LinGain (w ν : Vec3 → ℝ) (G : (Vec3 → ℝ) → Vec3 → ℝ) (α Λ : ℝ) : Prop where
  w_pos : ∀ v, 0 < w v
  ν_meas : Measurable ν
  rate : ∀ v, 0 ≤ ν v + Λ
  α_nonneg : 0 ≤ α
  α_lt : α < 1
  meas : ∀ f : ℝ → NearPhase → ℝ, Measurable (Function.uncurry f) →
    Measurable (fun p : ℝ × NearPhase => G (fun y => f p.1 (p.2.1, y)) p.2.2)
  sub : ∀ (g g' : Vec3 → ℝ) (A A' : ℝ), 0 ≤ A → 0 ≤ A' → LinWB w A g → LinWB w A' g' →
    ∀ v, G (fun y => g y - g' y) v = G g v - G g' v
  bound : ∀ (g : Vec3 → ℝ) (A : ℝ), 0 ≤ A → LinWB w A g →
    ∀ v, w v * |G g v| ≤ α * A * (ν v + Λ)

/-- The right-hand side `G f + F - ν f`. -/
private noncomputable def linRhs (ν : Vec3 → ℝ) (G : (Vec3 → ℝ) → Vec3 → ℝ)
    (F f : ℝ → NearPhase → ℝ) (p : ℝ × NearPhase) : ℝ :=
  G (fun y => f p.1 (p.2.1, y)) p.2.2 + F p.1 p.2 - ν p.2.2 * f p.1 p.2

/-- `f` solves `∂ₜ f + v · ∇ₓ f = G f + F - ν f` along characteristics for all `t ≥ 0`. -/
private def LinMild (ν : Vec3 → ℝ) (G : (Vec3 → ℝ) → Vec3 → ℝ)
    (F f : ℝ → NearPhase → ℝ) : Prop :=
  ∀ z : NearPhase, ∀ t ≥ 0,
    IntervalIntegrable (fun s => linRhs ν G F f (s, shift3D s z)) volume 0 t ∧
    f t (shift3D t z) = f 0 z + ∫ s in (0 : ℝ)..t, linRhs ν G F f (s, shift3D s z)

private def LinWDist (w : Vec3 → ℝ) (L A : ℝ) (f g : ℝ → NearPhase → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ z, w z.2 * |f t z - g t z| ≤ A * Real.exp (L * t)

private def LinWTube (w : Vec3 → ℝ) (L A : ℝ) (f : ℝ → NearPhase → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧
  (∀ t < 0, ∀ z, f t z = 0) ∧
  LinWDist w L A f (fun _ _ => 0)

set_option maxHeartbeats 1400000 in
/-- Picard iteration in a weighted tube, for any contraction factor `α < 1`. -/
private lemma lin_picard_fixed_w
    {w : Vec3 → ℝ} (hw : ∀ v, 0 < w v) {L A α : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hα1 : α < 1)
    (Φ : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ)
    (hmap : ∀ f, LinWTube w L A f → LinWTube w L A (Φ f))
    (hcontract : ∀ f g, LinWTube w L A f → LinWTube w L A g →
      ∀ B : ℝ, 0 ≤ B → LinWDist w L B f g →
        LinWDist w L (α * B) (Φ f) (Φ g)) :
    ∃ f, LinWTube w L A f ∧ Φ f = f := by
  let u : ℕ → ℝ → NearPhase → ℝ := Nat.rec (fun _ _ => 0) (fun _ f => Φ f)
  have hu (n : ℕ) : LinWTube w L A (u n) := by
    induction n with
    | zero =>
      refine ⟨measurable_const, fun _ _ _ => rfl, fun t _ z => ?_⟩
      change w z.2 * |(0 : ℝ) - 0| ≤ A * Real.exp (L * t)
      simp only [sub_self, abs_zero, mul_zero]
      exact mul_nonneg hA (Real.exp_pos (L * t)).le
    | succ n ih => exact hmap _ ih
  let D : ℕ → ℝ := fun n => α ^ n * A
  have hD (n : ℕ) : 0 ≤ D n := mul_nonneg (pow_nonneg hα _) hA
  have hD0 : Tendsto D atTop (𝓝 0) := by
    simpa only [D, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα hα1).mul_const A
  have hpair (n k : ℕ) : LinWDist w L (D n) (u (k + n)) (u n) := by
    induction n with
    | zero =>
      change LinWDist w L (α ^ 0 * A) (u k) (fun _ _ => 0)
      rw [pow_zero, one_mul]
      exact (hu k).2.2
    | succ n ih =>
      have he : D (n + 1) = α * D n := by unfold D; rw [pow_succ]; ring
      rw [he, Nat.add_succ]
      exact hcontract _ _ (hu (k + n)) (hu n) _ (hD n) ih
  have htail (n m : ℕ) (hnm : n ≤ m) : LinWDist w L (D n) (u m) (u n) := by
    simpa only [Nat.sub_add_cancel hnm] using hpair n (m - n)
  have hc (t : ℝ) (z : NearPhase) : CauchySeq (fun n => u n t z) := by
    by_cases ht : 0 ≤ t
    · have hwz : 0 < w z.2 := hw z.2
      have hlim : Tendsto (fun n => D n * Real.exp (L * t)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hD0.mul_const (Real.exp (L * t))
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := eventually_atTop.mp
        (hlim.eventually (gt_mem_nhds (mul_pos hwz (half_pos hε))))
      have hclose (m : ℕ) (hm : n ≤ m) : dist (u m t z) (u n t z) < ε / 2 := by
        rw [Real.dist_eq]
        apply lt_of_mul_lt_mul_left _ hwz.le
        exact lt_of_le_of_lt (htail n m hm t ht z) (hn n le_rfl)
      refine ⟨n, fun i hi j hj => ?_⟩
      calc dist (u i t z) (u j t z)
          ≤ dist (u i t z) (u n t z) + dist (u n t z) (u j t z) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [dist_comm (u n t z) (u j t z)]
            exact add_lt_add (hclose i hi) (hclose j hj)
        _ = ε := add_halves ε
    · push Not at ht
      have hconst : (fun n => u n t z) = fun _ => 0 := funext fun n => (hu n).2.1 t ht z
      rw [hconst]; exact cauchySeq_const 0
  choose f hf using fun t z => cauchySeq_tendsto_of_complete (hc t z)
  have hfm : Measurable (Function.uncurry f) :=
    measurable_of_tendsto_metrizable (f := fun n => Function.uncurry (u n))
      (fun n => (hu n).1) (tendsto_pi_nhds.mpr fun p => hf p.1 p.2)
  have hdist_lim : ∀ {B : ℝ} {h : ℝ → NearPhase → ℝ},
      (∀ᶠ n in atTop, LinWDist w L B (u n) h) → LinWDist w L B f h := by
    intro B h hb t ht z
    have hlim := ((hf t z).sub_const (h t z)).abs.const_mul (w z.2)
    exact le_of_tendsto hlim (hb.mono fun n hn => hn t ht z)
  have hft : LinWTube w L A f := by
    refine ⟨hfm, fun t ht z => ?_, hdist_lim (Eventually.of_forall fun n => (hu n).2.2)⟩
    have hconst : (fun n => u n t z) = fun _ => 0 := funext fun n => (hu n).2.1 t ht z
    have hlim := hf t z
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hfu (n : ℕ) : LinWDist w L (D n) f (u n) :=
    hdist_lim ((eventually_ge_atTop n).mono fun m hm => htail n m hm)
  refine ⟨f, hft, ?_⟩
  funext t z
  by_cases ht : 0 ≤ t
  · have hlim : Tendsto (fun n => α * D n * Real.exp (L * t)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hD0.const_mul α).mul_const (Real.exp (L * t))
    have hs : Tendsto (fun n => u (n + 1) t z) atTop (𝓝 (f t z)) :=
      (hf t z).comp (tendsto_add_atTop_nat 1)
    have hl : Tendsto (fun n => w z.2 * |Φ f t z - u (n + 1) t z|)
        atTop (𝓝 (w z.2 * |Φ f t z - f t z|)) :=
      ((tendsto_const_nhds.sub hs).abs).const_mul _
    have hz : w z.2 * |Φ f t z - f t z| ≤ 0 :=
      le_of_tendsto_of_tendsto hl hlim (Eventually.of_forall fun n =>
        hcontract f (u n) hft (hu n) _ (hD n) (hfu n) t ht z)
    have hwz : 0 < w z.2 := hw z.2
    have hh : |Φ f t z - f t z| ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact hz) hwz
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  · push Not at ht
    rw [(hmap f hft).2.1 t ht z, hft.2.1 t ht z]

/-- Measurability of the Duhamel integral for a jointly measurable source. -/
private lemma lin_duh_meas {ν : Vec3 → ℝ} (hν : Measurable ν) {g0 : NearPhase → ℝ}
    (hg0 : Measurable g0) {H : ℝ × NearPhase → ℝ} (hH : Measurable H) :
    Measurable (fun p : ℝ × NearPhase =>
      nearDuh (ν p.2.2) (g0 (shift3D (-p.1) p.2)) (fun s => H (s, shift3D (s - p.1) p.2)) p.1) := by
  have hG : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
      nearAccum (ν p.1.2.2) (fun s => H (s, shift3D (s - p.1.1) p.1.2)) p.2) := by
    unfold nearAccum
    have h1 : Measurable (fun p : (ℝ × NearPhase) × ℝ => Real.exp (ν p.1.2.2 * p.2)) :=
      ((hν.comp measurable_fst.snd.snd).mul measurable_snd).exp
    have harg : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
        (p.2, shift3D (p.2 - p.1.1) p.1.2)) :=
      measurable_snd.prodMk (near_shift3D_meas.comp
        ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))
    exact h1.mul (hH.comp harg)
  have hset : MeasurableSet {q : (ℝ × NearPhase) × ℝ | q.2 ∈ Ioc (0 : ℝ) q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hind : Measurable (fun q : (ℝ × NearPhase) × ℝ =>
      if q.2 ∈ Ioc (0 : ℝ) q.1.1 then
        nearAccum (ν q.1.2.2) (fun s => H (s, shift3D (s - q.1.1) q.1.2)) q.2
      else 0) := Measurable.ite hset hG measurable_const
  have hI : Measurable (fun p : ℝ × NearPhase =>
      ∫ s in Ioc (0 : ℝ) p.1,
        nearAccum (ν p.2.2) (fun s => H (s, shift3D (s - p.1) p.2)) s) := by
    have heq : (fun p : ℝ × NearPhase =>
        ∫ s in Ioc (0 : ℝ) p.1,
          nearAccum (ν p.2.2) (fun s => H (s, shift3D (s - p.1) p.2)) s) =
        fun p => ∫ s : ℝ,
          if s ∈ Ioc (0 : ℝ) p.1 then
            nearAccum (ν p.2.2) (fun s => H (s, shift3D (s - p.1) p.2)) s
          else 0 := by
      funext p
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun s => by
        by_cases hs : s ∈ Ioc (0 : ℝ) p.1 <;> simp [hs])
    rw [heq]
    exact hind.stronglyMeasurable.integral_prod_right.measurable
  unfold nearDuh
  have he : Measurable (fun p : ℝ × NearPhase => Real.exp (-ν p.2.2 * p.1)) :=
    (((hν.comp measurable_snd.snd).neg).mul measurable_fst).exp
  have ha : Measurable (fun p : ℝ × NearPhase => g0 (shift3D (-p.1) p.2)) :=
    hg0.comp (near_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd))
  exact he.mul (ha.add hI)

/-- A source with an exponential bound in the weight is integrable along characteristics. -/
private lemma lin_source_integrable {w : Vec3 → ℝ} (hw : ∀ v, 0 < w v)
    {H : ℝ × NearPhase → ℝ} (hH : Measurable H) {c Λ : ℝ} (z : NearPhase)
    (hb : ∀ s ≥ 0, ∀ x, w z.2 * |H (s, (x, z.2))| ≤ c * Real.exp (Λ * s))
    (D a t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (nearAccum D (fun s => H (s, shift3D (s - a) z))) (Ioc (0 : ℝ) t) volume := by
  have hPm : Measurable (fun s => H (s, shift3D (s - a) z)) :=
    hH.comp (measurable_id.prodMk (near_shift3D_meas.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const)))
  refine lin_duh_integrable ht hPm (C := c / w z.2) (L := Λ) fun s hs => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (hw z.2), mul_comm]
  exact hb s hs.1 (shift3D (s - a) z).1

/-- Duhamel's formula is the mild equation. -/
private lemma lin_duh_to_mild {w ν : Vec3 → ℝ} (hw : ∀ v, 0 < w v)
    {H : ℝ × NearPhase → ℝ} (hH : Measurable H) {c Λ : ℝ} {g0 : NearPhase → ℝ}
    {f : ℝ → NearPhase → ℝ}
    (z : NearPhase)
    (hb : ∀ s ≥ 0, ∀ x, w z.2 * |H (s, (x, z.2))| ≤ c * Real.exp (Λ * s))
    (hduh : ∀ t ≥ 0, ∀ x : Torus3, f t (x, z.2) = nearDuh (ν z.2) (g0 (shift3D (-t) (x, z.2)))
      (fun s => H (s, shift3D (s - t) (x, z.2))) t)
    (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => H (s, shift3D s z) - ν z.2 * f s (shift3D s z)) volume 0 t ∧
    f t (shift3D t z) = g0 z + ∫ s in (0 : ℝ)..t, (H (s, shift3D s z) - ν z.2 * f s (shift3D s z)) := by
  let P : ℝ → ℝ := fun s => H (s, shift3D s z)
  have hsh (s r : ℝ) : shift3D (s - r) (shift3D r z) = shift3D s z := by
    rw [near_shift_add]; congr 1; ring
  have hduh_z (r : ℝ) (hr : 0 ≤ r) : f r (shift3D r z) = nearDuh (ν z.2) (g0 z) P r := by
    have h1 : f r (shift3D r z) = nearDuh (ν z.2) (g0 (shift3D (-r) (shift3D r z)))
        (fun s => H (s, shift3D (s - r) (shift3D r z))) r := hduh r hr (shift3D r z).1
    rw [near_shift_add, add_neg_cancel, near_shift_zero] at h1
    simpa only [hsh] using h1
  have hPi : IntervalIntegrable (nearAccum (ν z.2) P) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simpa only [sub_zero] using lin_source_integrable hw hH z hb (ν z.2) 0 t ht
  have hP0 : IntervalIntegrable P volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have h1 := lin_source_integrable hw hH z hb 0 0 t ht
    refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioc
    change Real.exp (0 * s) * H (s, shift3D (s - 0) z) = H (s, shift3D s z)
    rw [zero_mul, Real.exp_zero, one_mul, sub_zero]
  have hac := near_duh_ac (a := g0 z) ht hPi
  have hcont : ContinuousOn (fun s => nearDuh (ν z.2) (g0 z) P s) (Icc (0 : ℝ) t) := by
    unfold nearDuh
    have h1 : ContinuousOn (fun s : ℝ => ∫ r in Ioc (0 : ℝ) s, nearAccum (ν z.2) P r) (Icc (0 : ℝ) t) := by
      have h2 : IntegrableOn (nearAccum (ν z.2) P) (Icc (0 : ℝ) t) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hPi
      exact intervalIntegral.continuousOn_primitive h2
    exact (show Continuous (fun s : ℝ => Real.exp (-ν z.2 * s)) by fun_prop).continuousOn.mul
      (continuousOn_const.add h1)
  have hy : IntervalIntegrable (fun s => ν z.2 * nearDuh (ν z.2) (g0 z) P s) volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ _
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])
  have hcongr (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      P s - ν z.2 * nearDuh (ν z.2) (g0 z) P s = H (s, shift3D s z) - ν z.2 * f s (shift3D s z) := by
    rw [hduh_z s hs.1.le]
  refine ⟨(hP0.sub hy).congr fun s hs => ?_, ?_⟩
  · rw [uIoc_of_le ht] at hs
    exact hcongr s hs
  · rw [hduh_z t ht, hac, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hcongr s hs

private lemma lin_wb_slice {w : Vec3 → ℝ} {f : ℝ → NearPhase → ℝ}
    (hfm : Measurable (Function.uncurry f)) {t A : ℝ} (x : Torus3)
    (hb : ∀ v, w v * |f t (x, v)| ≤ A) : LinWB w A (fun y => f t (x, y)) :=
  ⟨hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)), hb⟩

set_option maxHeartbeats 1600000 in
/-- Existence for the inhomogeneous equation, with the exponential bound that the gain allows. -/
private lemma lin_inhom_exists {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ)
    {F : ℝ → NearPhase → ℝ} (hFm : Measurable (Function.uncurry F)) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ≥ 0, ∀ z, w z.2 * |F s z| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ))
    {g0 : NearPhase → ℝ} (hg0m : Measurable g0) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hg0b : ∀ z, w z.2 * |g0 z| ≤ A0) :
    ∃ f : ℝ → NearPhase → ℝ, Measurable (Function.uncurry f) ∧ f 0 = g0 ∧
      (∀ t ≥ 0, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t)) ∧
      LinMild ν G F f := by
  have h1α : 0 < 1 - α := by linarith [hG.α_lt]
  let A : ℝ := A0 + CF / (1 - α)
  have hdiv : 0 ≤ CF / (1 - α) := div_nonneg hCF h1α.le
  have hA : 0 ≤ A := add_nonneg hA0 hdiv
  have hAA : α * A + CF ≤ A := by
    have h1 : CF = (CF / (1 - α)) * (1 - α) := (div_mul_cancel₀ CF h1α.ne').symm
    have h2 : 0 ≤ (1 - α) * A0 := mul_nonneg h1α.le hA0
    unfold A
    nlinarith
  let H : (ℝ → NearPhase → ℝ) → ℝ × NearPhase → ℝ := fun f p =>
    G (fun y => f p.1 (p.2.1, y)) p.2.2 + F p.1 p.2
  let Φ : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun f t z =>
    if 0 ≤ t then
      nearDuh (ν z.2) (g0 (shift3D (-t) z)) (fun s => H f (s, shift3D (s - t) z)) t
    else 0
  have hHm (f : ℝ → NearPhase → ℝ) (hf : Measurable (Function.uncurry f)) : Measurable (H f) :=
    (hG.meas f hf).add hFm
  have hslice (f : ℝ → NearPhase → ℝ) (B : ℝ) (hf : LinWTube w Λ B f) (s : ℝ) (hs : 0 ≤ s)
      (x : Torus3) : LinWB w (B * Real.exp (Λ * s)) (fun y => f s (x, y)) :=
    lin_wb_slice hf.1 x fun v => by simpa only [sub_zero] using hf.2.2 s hs (x, v)
  have hHb (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (s : ℝ) (hs : 0 ≤ s) (z : NearPhase) :
      w z.2 * |H f (s, z)| ≤ A * Real.exp (Λ * s) * (ν z.2 + Λ) := by
    have h1 := hG.bound _ _ (mul_nonneg hA (Real.exp_pos _).le) (hslice f A hf s hs z.1) z.2
    have h2 := hFb s hs z
    have h3 : |H f (s, z)| ≤ |G (fun y => f s (z.1, y)) z.2| + |F s z| := abs_add_le _ _
    have h4 : 0 ≤ Real.exp (Λ * s) * (ν z.2 + Λ) := mul_nonneg (Real.exp_pos _).le (hG.rate _)
    calc w z.2 * |H f (s, z)|
        ≤ w z.2 * (|G (fun y => f s (z.1, y)) z.2| + |F s z|) :=
          mul_le_mul_of_nonneg_left h3 (hG.w_pos _).le
      _ = w z.2 * |G (fun y => f s (z.1, y)) z.2| + w z.2 * |F s z| := mul_add _ _ _
      _ ≤ α * (A * Real.exp (Λ * s)) * (ν z.2 + Λ) + CF * Real.exp (Λ * s) * (ν z.2 + Λ) :=
          add_le_add h1 h2
      _ = (α * A + CF) * (Real.exp (Λ * s) * (ν z.2 + Λ)) := by ring
      _ ≤ A * (Real.exp (Λ * s) * (ν z.2 + Λ)) := mul_le_mul_of_nonneg_right hAA h4
      _ = A * Real.exp (Λ * s) * (ν z.2 + Λ) := by ring
  have hHb' (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (z : NearPhase) :
      ∀ s ≥ 0, ∀ x, w z.2 * |H f (s, (x, z.2))| ≤ (A * (ν z.2 + Λ)) * Real.exp (Λ * s) := by
    intro s hs x
    exact (hHb f hf s hs (x, z.2)).trans_eq (by ring)
  have hint (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      IntegrableOn (nearAccum (ν z.2) (fun s => H f (s, shift3D (s - t) z))) (Ioc (0 : ℝ) t) volume :=
    lin_source_integrable hG.w_pos (hHm f hf.1) z (hHb' f hf z) (ν z.2) t t ht
  have hzero_int (D t : ℝ) : IntegrableOn (nearAccum D (fun _ => 0)) (Ioc (0 : ℝ) t) volume := by
    have hze : nearAccum D (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
    rw [hze]; exact integrableOn_zero
  have hzero_duh (D t : ℝ) : nearDuh D 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
  have hmap : ∀ f, LinWTube w Λ A f → LinWTube w Λ A (Φ f) := by
    intro f hf
    refine ⟨Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (lin_duh_meas hG.ν_meas hg0m (hHm f hf.1)) measurable_const,
      fun t ht z => by simp [Φ, not_le.mpr ht], fun t ht z => ?_⟩
    simp only [Φ, if_pos ht]
    rw [← hzero_duh (ν z.2) t]
    refine near_duh_estimate ht (hG.w_pos z.2).le (hint f hf t ht z) (hzero_int _ _) ?_ ?_
    · rw [sub_zero]
      exact (hg0b (shift3D (-t) z)).trans (le_add_of_nonneg_right hdiv)
    · intro s hs
      rw [sub_zero]
      exact hHb f hf s hs.1 (shift3D (s - t) z)
  have hcontract : ∀ f g, LinWTube w Λ A f → LinWTube w Λ A g →
      ∀ B : ℝ, 0 ≤ B → LinWDist w Λ B f g → LinWDist w Λ (α * B) (Φ f) (Φ g) := by
    intro f g hf hg B hB hfg t ht z
    simp only [Φ, if_pos ht]
    refine near_duh_estimate ht (hG.w_pos z.2).le (hint f hf t ht z) (hint g hg t ht z) ?_ ?_
    · rw [sub_self, abs_zero, mul_zero]; exact mul_nonneg hG.α_nonneg hB
    · intro s hs
      let x := (shift3D (s - t) z).1
      have hfs := hslice f A hf s hs.1 x
      have hgs := hslice g A hg s hs.1 x
      have hA' : 0 ≤ A * Real.exp (Λ * s) := mul_nonneg hA (Real.exp_pos _).le
      have hds : LinWB w (B * Real.exp (Λ * s)) (fun y => f s (x, y) - g s (x, y)) :=
        ⟨hfs.1.sub hgs.1, fun v => hfg s hs.1 (x, v)⟩
      have h1 : H f (s, shift3D (s - t) z) - H g (s, shift3D (s - t) z) =
          G (fun y => f s (x, y) - g s (x, y)) z.2 := by
        rw [hG.sub _ _ _ _ hA' hA' hfs hgs z.2]
        change (G (fun y => f s (x, y)) z.2 + F s (shift3D (s - t) z)) -
          (G (fun y => g s (x, y)) z.2 + F s (shift3D (s - t) z)) = _
        ring
      change w z.2 * |H f (s, shift3D (s - t) z) - H g (s, shift3D (s - t) z)| ≤ _
      rw [h1]
      exact (hG.bound _ _ (mul_nonneg hB (Real.exp_pos _).le) hds z.2).trans_eq (by ring)
  obtain ⟨f, hft, hfix⟩ := lin_picard_fixed_w hG.w_pos hA hG.α_nonneg hG.α_lt Φ hmap hcontract
  have hduh (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      f t z = nearDuh (ν z.2) (g0 (shift3D (-t) z)) (fun s => H f (s, shift3D (s - t) z)) t := by
    have h1 := congrFun (congrFun hfix t) z
    simpa only [Φ, if_pos ht] using h1.symm
  have hf0 : f 0 = g0 := by
    funext z
    rw [hduh 0 le_rfl z]
    simp [nearDuh, near_shift_zero]
  refine ⟨f, hft.1, hf0, fun t ht z => by simpa only [sub_zero] using hft.2.2 t ht z, ?_⟩
  intro z t ht
  rw [hf0]
  exact lin_duh_to_mild hG.w_pos (hHm f hft.1) z (hHb' f hft z)
    (fun t ht x => hduh t ht (x, z.2)) t ht

set_option maxHeartbeats 1600000 in
/-- Comparison estimate: a bounded mild solution obeys the bound that the gain allows. -/
private lemma lin_inhom_bound {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → NearPhase → ℝ} (hfm : Measurable (Function.uncurry f)) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ B)
    {A0 : ℝ} (hA0 : 0 ≤ A0) (hf0 : ∀ z, w z.2 * |f 0 z| ≤ A0) {CF : ℝ} (hCF : 0 ≤ CF)
    (hch : ∀ z : NearPhase, ∃ R : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) T, w z.2 * |R s| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun s => G (fun y => f s ((shift3D s z).1, y)) z.2 + R s -
          ν z.2 * f s (shift3D s z)) volume 0 t ∧
        f t (shift3D t z) = f 0 z + ∫ s in (0 : ℝ)..t,
          (G (fun y => f s ((shift3D s z).1, y)) z.2 + R s - ν z.2 * f s (shift3D s z))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t) := by
  have h1α : 0 < 1 - α := by linarith [hG.α_lt]
  let A : ℝ := A0 + CF / (1 - α)
  have hdiv : 0 ≤ CF / (1 - α) := div_nonneg hCF h1α.le
  have hA : 0 ≤ A := add_nonneg hA0 hdiv
  have hAA : α * A + CF ≤ A := by
    have h1 : CF = (CF / (1 - α)) * (1 - α) := (div_mul_cancel₀ CF h1α.ne').symm
    have h2 : 0 ≤ (1 - α) * A0 := mul_nonneg h1α.le hA0
    unfold A
    nlinarith
  let B' : ℝ := B * Real.exp (|Λ| * T)
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.exp_pos _).le
  have hBB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : B ≤ B' * Real.exp (Λ * t) := by
    unfold B'
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hB (Real.one_le_exp ?_)
    have h1 : -(|Λ| * T) ≤ Λ * t := by
      have h2 : |Λ| * t ≤ |Λ| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      have h3 : -|Λ| * t ≤ Λ * t := mul_le_mul_of_nonneg_right (neg_abs_le Λ) ht.1
      linarith
    linarith
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : NearPhase,
      w z.2 * |f t z| ≤ (α ^ n * B' + A) * Real.exp (Λ * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht z
      rw [pow_zero, one_mul, add_mul]
      exact ((hfb t ht z).trans (hBB t ht)).trans
        (le_add_of_nonneg_right (mul_nonneg hA (Real.exp_pos _).le))
    | succ n ih =>
      intro t ht z
      let z0 := shift3D (-t) z
      have hz0 : shift3D t z0 = z := by
        unfold z0; rw [near_shift_add, neg_add_cancel, near_shift_zero]
      obtain ⟨R, hR, hch0⟩ := hch z0
      let P : ℝ → ℝ := fun s => G (fun y => f s ((shift3D s z0).1, y)) z.2 + R s
      let y : ℝ → ℝ := fun s => f s (shift3D s z0)
      have hym : Measurable y :=
        hfm.comp (measurable_id.prodMk (near_shift3D_meas.comp (measurable_id.prodMk measurable_const)))
      have hyi : IntervalIntegrable y volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        refine (integrableOn_const (C := B / w z.2) (by simp)).mono' hym.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, le_div_iff₀ (hG.w_pos z.2), mul_comm]
        exact hfb s ⟨hs.1.le, hs.2⟩ (shift3D s z0)
      have hPi : IntervalIntegrable P volume 0 T := by
        have h1 := (hch0 T ⟨hT, le_rfl⟩).1.add (hyi.const_mul (ν z.2))
        refine h1.congr fun s _ => ?_
        change (G (fun y => f s ((shift3D s z0).1, y)) z.2 + R s - ν z.2 * f s (shift3D s z0)) +
          ν z.2 * f s (shift3D s z0) = _
        ring
      have hduh := lin_char_to_duh hT hPi (y := y) (a := f 0 z0) (D := ν z.2)
        (fun r hr => hch0 r hr) t ht
      change f t (shift3D t z0) = _ at hduh
      rw [hz0] at hduh
      have hzd : nearDuh (ν z.2) 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
      have hPt : IntegrableOn (nearAccum (ν z.2) P) (Ioc (0 : ℝ) t) volume := by
        have h1 : IntervalIntegrable P volume 0 t := hPi.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (h1.continuousOn_mul (show Continuous (fun s => Real.exp (ν z.2 * s)) by fun_prop).continuousOn)
      have hαn : 0 ≤ α ^ n * B' := mul_nonneg (pow_nonneg hG.α_nonneg _) hB'
      have hAn : α ^ (n + 1) * B' = α * (α ^ n * B') := by rw [pow_succ]; ring
      have hsub : nearDuh (ν z.2) (f 0 z0) P t =
          nearDuh (ν z.2) (f 0 z0) P t - nearDuh (ν z.2) 0 (fun _ => 0) t := by rw [hzd, sub_zero]
      rw [hduh, hsub]
      refine near_duh_estimate ht.1 (hG.w_pos z.2).le hPt ?_ ?_ ?_
      · have hze : nearAccum (ν z.2) (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
        rw [hze]; exact integrableOn_zero
      · rw [sub_zero]
        have h1 : w z.2 * |f 0 z0| ≤ A0 := hf0 z0
        have h2 : 0 ≤ α ^ (n + 1) * B' := mul_nonneg (pow_nonneg hG.α_nonneg _) hB'
        exact h1.trans ((le_add_of_nonneg_right hdiv).trans (le_add_of_nonneg_left h2))
      · intro s hs
        rw [sub_zero]
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hsl : LinWB w ((α ^ n * B' + A) * Real.exp (Λ * s)) (fun y => f s ((shift3D s z0).1, y)) :=
          lin_wb_slice hfm _ fun v => ih s hsT ((shift3D s z0).1, v)
        have h1 := hG.bound _ _ (mul_nonneg (add_nonneg hαn hA) (Real.exp_pos _).le) hsl z.2
        have h2 : w z.2 * |R s| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ) := hR s hsT
        have h4 : 0 ≤ Real.exp (Λ * s) * (ν z.2 + Λ) := mul_nonneg (Real.exp_pos _).le (hG.rate _)
        calc w z.2 * |P s|
            ≤ w z.2 * (|G (fun y => f s ((shift3D s z0).1, y)) z.2| + |R s|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (hG.w_pos _).le
          _ = w z.2 * |G (fun y => f s ((shift3D s z0).1, y)) z.2| + w z.2 * |R s| := mul_add _ _ _
          _ ≤ α * ((α ^ n * B' + A) * Real.exp (Λ * s)) * (ν z.2 + Λ) +
                CF * Real.exp (Λ * s) * (ν z.2 + Λ) := add_le_add h1 h2
          _ = (α * (α ^ n * B') + (α * A + CF)) * (Real.exp (Λ * s) * (ν z.2 + Λ)) := by ring
          _ ≤ (α * (α ^ n * B') + A) * (Real.exp (Λ * s) * (ν z.2 + Λ)) :=
              mul_le_mul_of_nonneg_right (by linarith) h4
          _ = (α ^ (n + 1) * B' + A) * Real.exp (Λ * s) * (ν z.2 + Λ) := by rw [hAn]; ring
  intro t ht z
  have hlim : Tendsto (fun n : ℕ => (α ^ n * B' + A) * Real.exp (Λ * t)) atTop
      (𝓝 ((0 * B' + A) * Real.exp (Λ * t))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hG.α_nonneg hG.α_lt).mul_const B').add_const A).mul_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n t ht z)

/-- The comparison estimate for a global mild solution. -/
private lemma lin_mild_bound {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {T : ℝ} (hT : 0 ≤ T)
    {F f : ℝ → NearPhase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf : LinMild ν G F f)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ B)
    {A0 : ℝ} (hA0 : 0 ≤ A0) (hf0 : ∀ z, w z.2 * |f 0 z| ≤ A0) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |F s z| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t) :=
  lin_inhom_bound hG hT hfm hB hfb hA0 hf0 hCF fun z =>
    ⟨fun s => F s (shift3D s z), fun s hs => hFb s hs (shift3D s z), fun t ht => hf z t ht.1⟩

/-- Difference of two mild solutions. -/
private lemma lin_mild_sub {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {F1 F2 f1 f2 : ℝ → NearPhase → ℝ}
    (hf1m : Measurable (Function.uncurry f1)) (hf2m : Measurable (Function.uncurry f2))
    (hb1 : ∀ t ≥ 0, ∃ A ≥ 0, ∀ z, w z.2 * |f1 t z| ≤ A)
    (hb2 : ∀ t ≥ 0, ∃ A ≥ 0, ∀ z, w z.2 * |f2 t z| ≤ A)
    (h1 : LinMild ν G F1 f1) (h2 : LinMild ν G F2 f2) :
    LinMild ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) := by
  intro z t ht
  obtain ⟨hi1, he1⟩ := h1 z t ht
  obtain ⟨hi2, he2⟩ := h2 z t ht
  have hrhs (s : ℝ) (hs : 0 ≤ s) :
      linRhs ν G F1 f1 (s, shift3D s z) - linRhs ν G F2 f2 (s, shift3D s z) =
        linRhs ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) (s, shift3D s z) := by
    obtain ⟨A1, hA1, hB1⟩ := hb1 s hs
    obtain ⟨A2, hA2, hB2⟩ := hb2 s hs
    have h3 := hG.sub _ _ A1 A2 hA1 hA2
      (lin_wb_slice hf1m (shift3D s z).1 fun v => hB1 ((shift3D s z).1, v))
      (lin_wb_slice hf2m (shift3D s z).1 fun v => hB2 ((shift3D s z).1, v)) (shift3D s z).2
    unfold linRhs
    dsimp only
    rw [h3]
    ring
  have hcongr : ∀ s ∈ uIoc (0 : ℝ) t,
      linRhs ν G F1 f1 (s, shift3D s z) - linRhs ν G F2 f2 (s, shift3D s z) =
        linRhs ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) (s, shift3D s z) := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    exact hrhs s hs.1.le
  refine ⟨(hi1.sub hi2).congr hcongr, ?_⟩
  have h4 : (∫ s in (0 : ℝ)..t, linRhs ν G (fun t z => F1 t z - F2 t z)
      (fun t z => f1 t z - f2 t z) (s, shift3D s z)) =
      (∫ s in (0 : ℝ)..t, linRhs ν G F1 f1 (s, shift3D s z)) -
        ∫ s in (0 : ℝ)..t, linRhs ν G F2 f2 (s, shift3D s z) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    exact (hcongr s hs).symm
  rw [h4]
  change f1 t (shift3D t z) - f2 t (shift3D t z) = f1 0 z - f2 0 z + _
  rw [he1, he2]
  ring

/-- Time translation of a mild solution. -/
private lemma lin_mild_translate {ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ}
    {F f : ℝ → NearPhase → ℝ} (h : LinMild ν G F f) {a : ℝ} (ha : 0 ≤ a) :
    LinMild ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z) := by
  intro z t ht
  let z0 := shift3D (-a) z
  have hz0 (s : ℝ) : shift3D (a + s) z0 = shift3D s z := by
    unfold z0; rw [near_shift_add]; congr 1; ring
  have hz00 : shift3D a z0 = z := by
    have h1 := hz0 0
    rwa [add_zero, near_shift_zero] at h1
  obtain ⟨hi1, he1⟩ := h z0 a ha
  obtain ⟨hi2, he2⟩ := h z0 (a + t) (add_nonneg ha ht)
  have hi3 : IntervalIntegrable (fun s => linRhs ν G F f (s, shift3D s z0)) volume a (a + t) :=
    hi1.symm.trans hi2
  have hcomp (s : ℝ) : linRhs ν G F f (a + s, shift3D (a + s) z0) =
      linRhs ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z) (s, shift3D s z) := by
    rw [hz0 s]; rfl
  have hi4 : IntervalIntegrable (fun s => linRhs ν G F f (a + s, shift3D (a + s) z0)) volume 0 t := by
    have h1 := hi3.comp_add_left a
    simpa only [sub_self, add_sub_cancel_left] using h1
  refine ⟨hi4.congr fun s _ => hcomp s, ?_⟩
  have h5 : (∫ s in (0 : ℝ)..t, linRhs ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z)
      (s, shift3D s z)) = ∫ s in a..(a + t), linRhs ν G F f (s, shift3D s z0) := by
    have h6 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t)
      (fun s => linRhs ν G F f (s, shift3D s z0)) a
    rw [add_zero] at h6
    rw [← h6]
    exact intervalIntegral.integral_congr fun s _ => (hcomp s).symm
  rw [h5]
  change f (a + t) (shift3D t z) = f (a + 0) z + _
  have h7 := intervalIntegral.integral_add_adjacent_intervals hi1 hi3
  rw [hz00] at he1
  rw [hz0 t] at he2
  rw [add_zero, he2, he1, ← h7]
  ring

end BoltzmannRelaxation
