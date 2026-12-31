-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.SphereGeometry
public import BoltzmannRelaxation.Proofs.PartA_H_K
public import BoltzmannRelaxation.Proofs.PartA_Flux_Loss

@[expose] public section

/-!
# Part A Main Proof: Contraction (`prop:contr`) and Theorem 2.1 (`thm:A`)

Proves:
- `prop_contr` (Proposition 3.6): if `∫_{t-T}^t 𝔇 ≤ δ`, then
  `‖f(t)‖_p ≤ (1 - η/2) sup_{s ∈ [t-T, t]} ‖f(s)‖_p + C₂`.
- `thm_A_proved` (Theorem 2.1 / `thm:A`): uniform weighted supremum bound
  `‖f(t)‖_p ≤ C (1 + ‖f₀‖_p)` for all `t ≥ 0`.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ### 1. Product a.e. helper, AC product rule, Duhamel inequality, and positive-part mild equation -/

/-- If `P : Torus1 × Vec3 → Prop` has measurable set `{xv | P xv}` and holds for a.e. `x` for
every `v`, then `P` holds for a.e. `(x, v)`. -/
lemma ae_prod_of_forall_ae_fst {P : Torus1 × Vec3 → Prop}
    (hmeas : MeasurableSet {xv : Torus1 × Vec3 | P xv})
    (h : ∀ v : Vec3, ∀ᵐ x : Torus1 ∂volume, P (x, v)) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, P xv := by
  rw [ae_iff]
  have hS : MeasurableSet {xv : Torus1 × Vec3 | ¬ P xv} := hmeas.compl
  have hvol : (volume : Measure (Torus1 × Vec3)) {xv | ¬ P xv} =
      ∫⁻ xv : Torus1 × Vec3, ({xv | ¬ P xv} : Set (Torus1 × Vec3)).indicator (fun _ => (1 : ℝ≥0∞)) xv :=
    (lintegral_indicator_one hS).symm
  rw [hvol, Measure.volume_eq_prod, lintegral_prod_symm _ (measurable_const.indicator hS).aemeasurable]
  have hzero : ∀ v : Vec3,
      ∫⁻ x : Torus1, ({xv | ¬ P xv} : Set (Torus1 × Vec3)).indicator (fun _ => (1 : ℝ≥0∞)) (x, v) = 0 := by
    intro v
    rw [lintegral_eq_zero_iff' (by
      exact ((measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)).aemeasurable)]
    filter_upwards [h v] with x hx
    simp [Set.indicator, hx]
  simp [hzero]

/-- Product rule for absolutely continuous functions on `[a, t]` (proved via Fubini on `[a, t]²`):
if `y(s) = y(a) + ∫_a^s y'` and `w(s) = w(a) + ∫_a^s w'` with `y', w'` interval-integrable on `[a, t]`,
then `y(t) w(t) - y(a) w(a) = ∫_a^t (y'(s) w(s) + y(s) w'(s)) ds`. -/
theorem ac_prod_sub_eq_integral
    {a t : ℝ} (hat : a ≤ t)
    {y y' w w' : ℝ → ℝ}
    (hy' : IntervalIntegrable y' volume a t)
    (hw' : IntervalIntegrable w' volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ τ in a..s, y' τ)
    (hw : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, w' τ) :
    y t * w t - y a * w a = ∫ s in a..t, (y' s * w s + y s * w' s) := by
  let μ : Measure ℝ := volume.restrict (Ioc a t)
  have hy'_int : Integrable y' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hy'
  have hw'_int : Integrable w' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hw'
  -- Joint integrability of `(s, τ) ↦ y' s * w' τ` on `Ioc a t × Ioc a t`
  have hprod_int : Integrable (fun p : ℝ × ℝ => y' p.1 * w' p.2) (μ.prod μ) :=
    hy'_int.mul_prod hw'_int
  let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hT1_meas : MeasurableSet T1 := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hT2_meas : MeasurableSet T2 := isOpen_lt continuous_fst continuous_snd |>.measurableSet
  have hdisj : Disjoint T1 T2 :=
    Set.disjoint_left.mpr fun p hp1 hp2 => not_lt_of_ge (show p.2 ≤ p.1 from hp1) (show p.1 < p.2 from hp2)
  have hunion : T1 ∪ T2 = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, T1, T2, Set.mem_ofPred_eq]
    exact le_or_gt p.2 p.1
  have hT1_int : Integrable (T1.indicator (fun p : ℝ × ℝ => y' p.1 * w' p.2)) (μ.prod μ) :=
    hprod_int.indicator hT1_meas
  have hT2_int : Integrable (T2.indicator (fun p : ℝ × ℝ => y' p.1 * w' p.2)) (μ.prod μ) :=
    hprod_int.indicator hT2_meas
  -- Sum of integrals over `T1` and `T2` equals `(∫ y') * (∫ w')`
  have hsum_T :
      (∫ p : ℝ × ℝ, T1.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, T2.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      (∫ s in a..t, y' s) * (∫ τ in a..t, w' τ) := by
    rw [← integral_add hT1_int hT2_int]
    have hadd : (fun p : ℝ × ℝ =>
        T1.indicator (fun p => y' p.1 * w' p.2) p + T2.indicator (fun p => y' p.1 * w' p.2) p) =
        (fun p => y' p.1 * w' p.2) := by
      ext p
      have h1 := congrFun (Set.indicator_union_of_disjoint hdisj (fun p : ℝ × ℝ => y' p.1 * w' p.2)) p
      rw [hunion, Set.indicator_univ] at h1
      exact h1.symm
    rw [hadd, integral_prod_mul, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  -- Evaluate `∫_{T1}` by integrating `τ` first
  have hT1_eval :
      (∫ p : ℝ × ℝ, T1.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      ∫ s in Ioc a t, y' s * (∫ τ in a..s, w' τ) := by
    rw [integral_prod _ hT1_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hs.1), ← integral_const_mul]
    have hind : (fun τ : ℝ => T1.indicator (fun p => y' p.1 * w' p.2) (s, τ)) =
        (Iic s).indicator (fun τ => y' s * w' τ) := by
      ext τ; by_cases h : τ ≤ s <;> simp [T1, h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic s ∩ Ioc a t = Ioc a s := by
      ext τ; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2 hs.2⟩⟩
    rw [hinter]
  -- Evaluate `∫_{T2}` by integrating `s` first (swap)
  have hT2_eval :
      (∫ p : ℝ × ℝ, T2.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      ∫ τ in Ioc a t, (∫ s in a..τ, y' s) * w' τ := by
    rw [integral_prod_symm _ hT2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hτ.1), ← integral_mul_const]
    have hind : (fun s : ℝ => T2.indicator (fun p => y' p.1 * w' p.2) (s, τ)) =
        (Iio τ).indicator (fun s => y' s * w' τ) := by
      ext s; by_cases h : s < τ <;> simp [T2, h]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Iio τ ∩ Ioc a t = Ioo a τ := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans (le_of_lt h2) hτ.2⟩⟩
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  -- Put everything together
  have h1_int : Integrable (fun s => y' s * w a) μ := hy'_int.mul_const (w a)
  have h2_int : Integrable (fun s => y' s * ∫ τ in a..s, w' τ) μ := by
    have hw'_on : IntegrableOn w' (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hcont : ContinuousOn (fun s => ∫ τ in a..s, w' τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hw'_on
      rwa [uIcc_of_le hat] at this
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hy'_int.norm.const_mul (max M 0)).mono'
      (hy'_int.aestronglyMeasurable.mul
        ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hms : ‖∫ τ in a..s, w' τ‖ ≤ max M 0 :=
      le_trans (hM s (Ioc_subset_Icc_self hs)) (le_max_left _ _)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hms (norm_nonneg _)
  have h3_int : Integrable (fun s => y a * w' s) μ := hw'_int.const_mul (y a)
  have h4_int : Integrable (fun s => (∫ τ in a..s, y' τ) * w' s) μ := by
    have hy'_on : IntegrableOn y' (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hcont : ContinuousOn (fun s => ∫ τ in a..s, y' τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hy'_on
      rwa [uIcc_of_le hat] at this
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hw'_int.norm.const_mul (max M 0)).mono'
      (((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hw'_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hms : ‖∫ τ in a..s, y' τ‖ ≤ max M 0 :=
      le_trans (hM s (Ioc_subset_Icc_self hs)) (le_max_left _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hms (norm_nonneg _)
  have hrhs : (∫ s in a..t, (y' s * w s + y s * w' s)) =
      (∫ s in Ioc a t, y' s * w a) + (∫ s in Ioc a t, y' s * ∫ τ in a..s, w' τ) +
      (∫ s in Ioc a t, y a * w' s) + (∫ s in Ioc a t, (∫ τ in a..s, y' τ) * w' s) := by
    rw [intervalIntegral.integral_of_le hat]
    have hcongr : EqOn (fun s => y' s * w s + y s * w' s)
        (fun s => (y' s * w a + y' s * ∫ τ in a..s, w' τ) +
          (y a * w' s + (∫ τ in a..s, y' τ) * w' s)) (Ioc a t) := by
      intro s hs
      have hsI : s ∈ Icc a t := Ioc_subset_Icc_self hs
      dsimp only
      rw [hy s hsI, hw s hsI]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have h12 : Integrable (fun s => y' s * w a + y' s * ∫ τ in a..s, w' τ) μ := h1_int.add h2_int
    have h34 : Integrable (fun s => y a * w' s + (∫ τ in a..s, y' τ) * w' s) μ := h3_int.add h4_int
    change (∫ s, ((y' s * w a + y' s * ∫ τ in a..s, w' τ) +
      (y a * w' s + (∫ τ in a..s, y' τ) * w' s)) ∂μ) = _
    rw [integral_add h12 h34, integral_add h1_int h2_int, integral_add h3_int h4_int]
    dsimp only [μ]
    ring
  rw [hrhs, ← hT1_eval, ← hT2_eval]
  have h1_val : (∫ s in Ioc a t, y' s * w a) = (∫ s in a..t, y' s) * w a := by
    rw [integral_mul_const, intervalIntegral.integral_of_le hat]
  have h3_val : (∫ s in Ioc a t, y a * w' s) = y a * (∫ s in a..t, w' s) := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hat]
  rw [h1_val, h3_val, hy t ⟨hat, le_rfl⟩, hw t ⟨hat, le_rfl⟩]
  linarith [hsum_T]

/-- **Duhamel / integrating-factor inequality along characteristics:**
If `y(s) = y(a) + ∫_a^s (P(τ) - N(τ) y(τ)) dτ` on `[a, t]` with `N ≥ 0`, `h ≥ 0`, `A ≥ 0`,
and `P(τ) ≤ A N(τ) + h(τ)` for a.e. `τ ∈ [a, t]`, then
`y(t) ≤ y(a) exp(-∫_a^t N) + A (1 - exp(-∫_a^t N)) + ∫_a^t h`. -/
theorem duhamel_ineq_ac
    {a t A : ℝ} (hat : a ≤ t) (_hA : 0 ≤ A)
    {y P N h : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc a t, 0 ≤ N τ)
    (hh_nn : ∀ τ ∈ Icc a t, 0 ≤ h τ)
    (hN_int : IntervalIntegrable N volume a t)
    (hP_int : IntervalIntegrable P volume a t)
    (hNy_int : IntervalIntegrable (fun τ => N τ * y τ) volume a t)
    (hh_int : IntervalIntegrable h volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ τ in a..s, (P τ - N τ * y τ))
    (hbound : ∀ᵐ τ ∂volume.restrict (Icc a t), P τ ≤ A * N τ + h τ) :
    y t ≤ y a * Real.exp (-(∫ τ in a..t, N τ)) +
      A * (1 - Real.exp (-(∫ τ in a..t, N τ))) +
      ∫ τ in a..t, h τ := by
  let E : ℝ → ℝ := fun s => ∫ τ in a..s, N τ
  let w : ℝ → ℝ := fun s => Real.exp (E s)
  have hE_nn : ∀ s ∈ Icc a t, 0 ≤ E s := by
    intro s hs
    dsimp [E]
    exact intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_le : ∀ s ∈ Icc a t, E s ≤ E t := by
    intro s hs
    dsimp [E]
    have h1 : IntervalIntegrable N volume a s :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable N volume s t :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hrem : 0 ≤ ∫ τ in s..t, N τ :=
      intervalIntegral.integral_nonneg hs.2 fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hE_cont : ContinuousOn E (Icc a t) := by
    have hN_on : IntegrableOn N (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have := intervalIntegral.continuousOn_primitive_interval hN_on
    rwa [uIcc_of_le hat] at this
  have hw_cont : ContinuousOn w (Icc a t) := Real.continuous_exp.comp_continuousOn hE_cont
  -- `w(s) = 1 + ∫_a^s (N τ * w τ)` via `ac_comp_sub_eq_integral`
  have hw_eq : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, N τ * w τ := by
    intro s hs
    have hE_s_int : IntervalIntegrable N volume a s :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hcomp := ac_comp_sub_eq_integral (a := a) (t := s) (c := 1) (B := E t + 1)
      hs.1 zero_lt_one (by linarith [hE_nn t ⟨hat, le_rfl⟩])
      (g := fun u => E u + 1) (q := N)
      (Ψ := fun z => Real.exp (z - 1)) (Ψ' := fun z => Real.exp (z - 1))
      hE_s_int
      (fun u _ => by dsimp [E]; simp [add_comm])
      (fun u hu => ⟨by linarith [hE_nn u ⟨hu.1, le_trans hu.2 hs.2⟩],
                    by linarith [hE_le u ⟨hu.1, le_trans hu.2 hs.2⟩]⟩)
      (fun z _ => by simpa using ((hasDerivAt_id z).sub_const 1).exp)
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
    have hwa : w a = 1 := by simp [w, E]
    have hrew : (fun τ => Real.exp (E τ + 1 - 1) * N τ) = (fun τ => N τ * w τ) := by
      ext τ; simp [w, mul_comm]
    rw [hrew] at hcomp
    simp only [add_sub_cancel_right] at hcomp
    change w s - Real.exp (E a) = ∫ τ in a..s, N τ * w τ at hcomp
    linarith
  have hw'_int : IntervalIntegrable (fun τ => N τ * w τ) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hN_on : IntegrableOn N (Icc a t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hN_int
    refine (hN_on.norm.const_mul (Real.exp (E t))).mono'
      (hN_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hprod := ac_prod_sub_eq_integral hat (hP_int.sub hNy_int) hw'_int hy hw_eq
  have hcancel : (fun s => (P s - N s * y s) * w s + y s * (N s * w s)) = (fun s => P s * w s) := by
    ext s; ring
  rw [hcancel] at hprod
  -- Bound `∫_a^t P s * w s ≤ A * (w t - 1) + w t * ∫_a^t h s`
  have hPw_int : IntervalIntegrable (fun s => P s * w s) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hP_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hP_int
    refine (hP_on.norm.const_mul (Real.exp (E t))).mono'
      (hP_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hhw_int : IntervalIntegrable (fun s => h s * w s) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hh_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hh_int
    refine (hh_on.norm.const_mul (Real.exp (E t))).mono'
      (hh_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hmono : (∫ s in a..t, P s * w s) ≤ ∫ s in a..t, (A * (N s * w s) + h s * w s) := by
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hPw_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp ((hw'_int.const_mul A).add hhw_int)) ?_
    have hae := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbound
    filter_upwards [hae] with τ hτ
    have hwpos : 0 ≤ w τ := (Real.exp_pos _).le
    nlinarith
  have hhw_le : (∫ s in a..t, h s * w s) ≤ w t * ∫ s in a..t, h s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hat hhw_int (hh_int.const_mul (w t)) fun τ hτ => ?_
    have := Real.exp_le_exp.mpr (hE_le τ hτ)
    have hh0 := hh_nn τ hτ
    nlinarith
  have hwt_eq : ∫ τ in a..t, N τ * w τ = w t - 1 := by
    have h1 := hw_eq t ⟨hat, le_rfl⟩
    have hwa : w a = 1 := by simp [w, E]
    linarith
  have hwa : w a = 1 := by simp [w, E]
  have hstep : y t * w t - y a ≤ A * (w t - 1) + w t * ∫ τ in a..t, h τ := by
    rw [intervalIntegral.integral_add (hw'_int.const_mul A) hhw_int,
      intervalIntegral.integral_const_mul, hwt_eq] at hmono
    rw [hwa, mul_one] at hprod
    linarith
  -- Multiply by `exp(-E t) > 0`
  have hexp_pos : 0 < Real.exp (-E t) := Real.exp_pos _
  have hmul : (y t * w t) * Real.exp (-E t) ≤
      (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t) :=
    mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
  have hcancel_exp : w t * Real.exp (-E t) = 1 := by
    dsimp [w]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlhs : (y t * w t) * Real.exp (-E t) = y t := by
    rw [mul_assoc, hcancel_exp, mul_one]
  have hrhs : (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t) =
      y a * Real.exp (-E t) + A * (1 - Real.exp (-E t)) + ∫ τ in a..t, h τ := by
    calc (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t)
        = y a * Real.exp (-E t) + A * (w t * Real.exp (-E t) - Real.exp (-E t)) +
          (w t * Real.exp (-E t)) * ∫ τ in a..t, h τ := by ring
      _ = y a * Real.exp (-E t) + A * (1 - Real.exp (-E t)) + ∫ τ in a..t, h τ := by
          rw [hcancel_exp, one_mul]
  linarith

/-- Symmetric indicator for the chain rule on `z ↦ max (z - c) 0`:
equals `1` for `z > c`, `1/2` for `z = c`, and `0` for `z < c`. -/
noncomputable def posPartDeriv (c z : ℝ) : ℝ :=
  if c < z then 1 else if z = c then (1 / 2 : ℝ) else 0

lemma abs_posPartDeriv_le_one (c z : ℝ) : |posPartDeriv c z| ≤ 1 := by
  unfold posPartDeriv
  split_ifs <;> norm_num

/-- Exact mild equation for the positive part `max (g s - c) 0` of an AC function
`g(s) = g(a) + ∫_a^s q(τ) dτ` (proved via the smooth approximation `((z - c) + √((z - c)² + ε²))/2`
and Dominated Convergence, requiring no Stampacchia level-set lemma). -/
theorem ac_pos_part_sub_eq_integral
    {a t : ℝ} (hat : a ≤ t) (c : ℝ)
    {g q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a t)
    (hg : ∀ s ∈ Icc a t, g s = g a + ∫ τ in a..s, q τ) :
    IntervalIntegrable (fun τ => posPartDeriv c (g τ) * q τ) volume a t ∧
    max (g t - c) 0 - max (g a - c) 0 = ∫ τ in a..t, posPartDeriv c (g τ) * q τ := by
  have hg_cont : ContinuousOn g (Icc a t) := by
    have hq_on : IntegrableOn q (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hprim : ContinuousOn (fun s => ∫ τ in a..s, q τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hq_on
      rwa [uIcc_of_le hat] at this
    exact (continuousOn_const.add hprim).congr fun s hs => hg s hs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_bd : ∀ s ∈ Icc a t, 1 ≤ g s + (|M| + 1) ∧ g s + (|M| + 1) ≤ 2 * |M| + 1 := by
    intro s hs
    have h1 : |g s| ≤ M := by simpa [Real.norm_eq_abs] using hM s hs
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : -|M| ≤ g s ∧ g s ≤ |M| := abs_le.mp (le_trans h1 h2)
    constructor <;> linarith
  -- Smooth approximation `φ_n(z) = ((z - c) + √((z - c)² + ε_n²)) / 2`, `ε_n = 1/(n+1)`
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  let φ : ℕ → ℝ → ℝ := fun n z => ((z - c) + Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2
  let φ' : ℕ → ℝ → ℝ := fun n z => (1 + (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2
  have hφ_deriv : ∀ n z, HasDerivAt (φ n) (φ' n z) z := by
    intro n z
    have hpos : 0 < (z - c) ^ 2 + (ε n) ^ 2 := by have := hε_pos n; positivity
    have hsub : HasDerivAt (fun u : ℝ => u - c) 1 z := (hasDerivAt_id z).sub_const c
    have hsq : HasDerivAt (fun u : ℝ => (u - c) ^ 2 + (ε n) ^ 2) (2 * (z - c)) z := by
      have h1 := hsub.pow 2
      convert h1.add_const ((ε n) ^ 2) using 1; ring
    have hrt : HasDerivAt (fun u : ℝ => Real.sqrt ((u - c) ^ 2 + (ε n) ^ 2))
        ((z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) z := by
      have hpow_d := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
      have heq_f : (fun u : ℝ => Real.sqrt ((u - c) ^ 2 + (ε n) ^ 2)) =
          fun u => ((u - c) ^ 2 + (ε n) ^ 2) ^ (1 / 2 : ℝ) := by
        ext u; exact Real.sqrt_eq_rpow _
      rw [heq_f]
      convert hpow_d using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
      have hrt_ne : Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    exact (hsub.add hrt).div_const 2
  have hφ'_cont : ∀ n, Continuous (φ' n) := by
    intro n
    have hpos : ∀ z : ℝ, Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) ≠ 0 := fun z =>
      ne_of_gt (Real.sqrt_pos.mpr (by have := hε_pos n; positivity))
    exact (continuous_const.add ((continuous_id.sub continuous_const).div
      (Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).pow 2).add continuous_const))
      hpos)).div_const 2
  -- Apply `ac_comp_sub_eq_integral` to `g + (|M| + 1)`
  have hstep : ∀ n : ℕ,
      φ n (g t) - φ n (g a) = ∫ τ in a..t, φ' n (g τ) * q τ := by
    intro n
    let sh : ℝ := |M| + 1
    have hcomp := ac_comp_sub_eq_integral (a := a) (t := t) (c := 1) (B := 2 * |M| + 1)
      hat zero_lt_one (by linarith [abs_nonneg M])
      (g := fun s => g s + sh) (q := q)
      (Ψ := (φ n) ∘ fun z => z - sh) (Ψ' := fun z => φ' n (z - sh))
      hq
      (fun s hs => by rw [hg s hs]; ring)
      hg_bd
      (fun z _ => by
        have hcomp_d := (hφ_deriv n (z - sh)).comp z ((hasDerivAt_id' z).sub_const sh)
        rwa [mul_one] at hcomp_d)
      ((hφ'_cont n).comp (continuous_id.sub continuous_const)).continuousOn
    simpa [sh, Function.comp] using hcomp
  -- Pointwise convergence `φ n z → max (z - c) 0`
  have hφ_lim : ∀ z : ℝ, Tendsto (fun n => φ n z) atTop (nhds (max (z - c) 0)) := by
    intro z
    have hε0 : Tendsto ε atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun n => (z - c) ^ 2 + (ε n) ^ 2) atTop (nhds ((z - c) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε0.pow 2)
    have hrt : Tendsto (fun n => Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds |z - c|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.continuous_sqrt.tendsto _).comp hsq
    have hcomb : Tendsto (fun n => ((z - c) + Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2)
        atTop (nhds (((z - c) + |z - c|) / 2)) :=
      (tendsto_const_nhds.add hrt).div_const 2
    have hmax : ((z - c) + |z - c|) / 2 = max (z - c) 0 := by
      rcases le_total (z - c) 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge]; ring
    rwa [hmax] at hcomb
  -- Pointwise convergence `φ' n z → posPartDeriv c z`
  have hφ'_lim : ∀ z : ℝ, Tendsto (fun n => φ' n z) atTop (nhds (posPartDeriv c z)) := by
    intro z
    have hε0 : Tendsto ε atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun n => (z - c) ^ 2 + (ε n) ^ 2) atTop (nhds ((z - c) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε0.pow 2)
    have hrt : Tendsto (fun n => Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds |z - c|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.continuous_sqrt.tendsto _).comp hsq
    unfold posPartDeriv
    split_ifs with hgt heq
    · have hpos : 0 < z - c := sub_pos.mpr hgt
      have habs : |z - c| = z - c := abs_of_pos hpos
      rw [habs] at hrt
      have hdiv : Tendsto (fun n => (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := z - c)).div hrt (ne_of_gt hpos)
        rw [div_self (ne_of_gt hpos)] at h
        exact h
      have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).div_const 2
      simpa [φ'] using hcomb
    · subst heq
      have hconst : (fun n => φ' n z) = fun _ => (1 / 2 : ℝ) := by
        ext n; simp [φ']
      rw [hconst]; exact tendsto_const_nhds
    · have hlt : z < c := lt_of_le_of_ne (le_of_not_gt hgt) heq
      have hneg : z - c < 0 := sub_neg.mpr hlt
      have habs : |z - c| = -(z - c) := abs_of_neg hneg
      rw [habs] at hrt
      have hdiv : Tendsto (fun n => (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds (-1)) := by
        have hne : -(z - c) ≠ 0 := by linarith
        have hrat : (z - c) / -(z - c) = -1 := by field_simp
        have h := (tendsto_const_nhds (x := z - c)).div hrt hne
        rw [hrat] at h
        exact h
      have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).div_const 2
      simpa [φ'] using hcomb
  -- Uniform bound `|φ' n z| ≤ 1`
  have hφ'_bd : ∀ n z, |φ' n z| ≤ 1 := by
    intro n z
    have hpos : 0 < Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) :=
      Real.sqrt_pos.mpr (by have := hε_pos n; positivity)
    have hle : |z - c| ≤ Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
    have hdiv : |(z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hle
    have ⟨h1, h2⟩ := abs_le.mp hdiv
    dsimp [φ']
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Dominated convergence on `Ioc a t`
  let μ : Measure ℝ := volume.restrict (Ioc a t)
  have hq_int : Integrable q μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq
  have hmeas_n : ∀ n, AEStronglyMeasurable (fun τ => φ' n (g τ) * q τ) μ := fun n =>
    (((hφ'_cont n).comp_continuousOn hg_cont).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.mul hq_int.aestronglyMeasurable
  have hmeas_lim : AEStronglyMeasurable (fun τ => posPartDeriv c (g τ) * q τ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n
      (Eventually.of_forall fun τ => (hφ'_lim (g τ)).mul_const (q τ))
  have hint_lim : Integrable (fun τ => posPartDeriv c (g τ) * q τ) μ := by
    refine hq_int.norm.mono' hmeas_lim (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |posPartDeriv c (g τ)| * ‖q τ‖ ≤ 1 * ‖q τ‖ :=
          mul_le_mul_of_nonneg_right (abs_posPartDeriv_le_one c (g τ)) (norm_nonneg _)
      _ = ‖q τ‖ := one_mul _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr hint_lim, ?_⟩
  have hdom : Tendsto (fun n => ∫ τ in Ioc a t, φ' n (g τ) * q τ) atTop
      (nhds (∫ τ in Ioc a t, posPartDeriv c (g τ) * q τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ => ‖q τ‖) hmeas_n hq_int.norm ?_
      (Eventually.of_forall fun τ => (hφ'_lim (g τ)).mul_const (q τ))
    intro n
    refine Eventually.of_forall fun τ => ?_
    rw [norm_mul, Real.norm_eq_abs]
    calc |φ' n (g τ)| * ‖q τ‖ ≤ 1 * ‖q τ‖ :=
          mul_le_mul_of_nonneg_right (hφ'_bd n (g τ)) (norm_nonneg _)
      _ = ‖q τ‖ := one_mul _
  have hlim_lhs : Tendsto (fun n => φ n (g t) - φ n (g a)) atTop
      (nhds (max (g t - c) 0 - max (g a - c) 0)) :=
    (hφ_lim (g t)).sub (hφ_lim (g a))
  have hstep' : ∀ n, φ n (g t) - φ n (g a) = ∫ τ in Ioc a t, φ' n (g τ) * q τ := by
    intro n; rw [hstep n, intervalIntegral.integral_of_le hat]
  simp_rw [hstep'] at hlim_lhs
  rw [intervalIntegral.integral_of_le hat]
  exact tendsto_nhds_unique hlim_lhs hdom

/-! ### 2. `Q⁺` finiteness, symmetry, splitting, and Gaussian square-root bound -/

/-- If `g, h ≥ 0` are measurable and `‖⟨·⟩^p g‖_∞, ‖⟨·⟩^p h‖_∞ < ∞` with `p > 6`, then
`∫⁻ v, QplusENN g h v < ⊤`, and in particular `QplusENN g h v < ⊤` for a.e. `v ∈ ℝ³`. -/
lemma lintegral_QplusENN_lt_top_of_weightedSup
    {p : ℝ} (hp : 6 < p) {g h : Vec3 → ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ v, 0 ≤ g v) (hh_nn : ∀ v, 0 ≤ h v)
    (hg_bd : weightedSupENNVel p g < ⊤) (hh_bd : weightedSupENNVel p h < ⊤) :
    (∫⁻ v : Vec3, QplusENN g h v) < ⊤ := by
  set Mg : ℝ := weightedNormVel p g
  set Mh : ℝ := weightedNormVel p h
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMh_nn : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hg_ae : ∀ᵐ u : Vec3 ∂volume, ang u ^ p * g u ≤ Mg := by
    filter_upwards [ae_le_essSup (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |g u|)) (μ := volume)]
      with u hu
    rw [abs_of_nonneg (hg_nn u)] at hu
    have h1 : ENNReal.ofReal (ang u ^ p * g u) ≤ ENNReal.ofReal Mg := by
      change ENNReal.ofReal (ang u ^ p * g u) ≤ ENNReal.ofReal (weightedSupENNVel p g).toReal
      rwa [ENNReal.ofReal_toReal hg_bd.ne]
    exact (ENNReal.ofReal_le_ofReal_iff hMg_nn).mp h1
  have hh_ae : ∀ᵐ u : Vec3 ∂volume, ang u ^ p * h u ≤ Mh := by
    filter_upwards [ae_le_essSup (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|)) (μ := volume)]
      with u hu
    rw [abs_of_nonneg (hh_nn u)] at hu
    have h1 : ENNReal.ofReal (ang u ^ p * h u) ≤ ENNReal.ofReal Mh := by
      change ENNReal.ofReal (ang u ^ p * h u) ≤ ENNReal.ofReal (weightedSupENNVel p h).toReal
      rwa [ENNReal.ofReal_toReal hh_bd.ne]
    exact (ENNReal.ofReal_le_ofReal_iff hMh_nn).mp h1
  have hrew : (∫⁻ v : Vec3, QplusENN g h v) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb := by
    unfold QplusENN
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hrew]
  have hexch := collision_exchange_lintegral
    (fun _ _ v' w' => ENNReal.ofReal (g v' * h w'))
    (ENNReal.measurable_ofReal.comp ((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
      (hh_meas.comp (measurable_snd.comp measurable_snd))))
  rw [hexch]
  have hinner : ∀ v w : Vec3,
      (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * h w) ∂sphereProb) =
      ENNReal.ofReal (‖v - w‖ * (g v * h w)) := by
    intro v w
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [hinner]
  have hbound : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * h w))) ≤
      ENNReal.ofReal (2 * Mg * Mh) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
        (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
    have hsplit : ENNReal.ofReal (2 * Mg * Mh) *
          (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
          (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) =
        ∫⁻ v : Vec3, ∫⁻ w : Vec3,
          ENNReal.ofReal (2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1))) := by
      have hm1 : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-(p - 1)))) := by
        unfold ang angR; fun_prop
      calc ENNReal.ofReal (2 * Mg * Mh) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1))))
          = (∫⁻ v : Vec3, ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
              rw [lintegral_const_mul _ hm1]
        _ = ∫⁻ v : Vec3, (ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
              have hm2 : Measurable (fun v : Vec3 => ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) :=
                measurable_const.mul hm1
              exact (lintegral_mul_const _ hm2).symm
        _ = ∫⁻ v : Vec3, ∫⁻ w : Vec3,
              ENNReal.ofReal (2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1))) := by
              refine lintegral_congr fun v => ?_
              rw [← lintegral_const_mul _ hm1]
              refine lintegral_congr fun w => ?_
              have h1 : 0 ≤ 2 * Mg * Mh := by positivity
              have h2 : 0 ≤ ang v ^ (-(p - 1)) := by have := ang_pos v; positivity
              rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
    rw [hsplit]
    refine lintegral_mono_ae ?_
    filter_upwards [hg_ae] with v hv
    refine lintegral_mono_ae ?_
    filter_upwards [hh_ae] with w hw
    refine ENNReal.ofReal_le_ofReal ?_
    have hvw := norm_sub_le_two_ang_mul v w
    have hgv : g v ≤ Mg * ang v ^ (-p) := by
      have hpos : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hv
    have hhw : h w ≤ Mh * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hw
    have hang_v : ang v * ang v ^ (-p) = ang v ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos v).le (by linarith : (1 : ℝ) + -p ≠ 0)]
      ring_nf
    have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]
      ring_nf
    have hprod_le : g v * h w ≤ (Mg * ang v ^ (-p)) * (Mh * ang w ^ (-p)) :=
      mul_le_mul hgv hhw (hh_nn w) (mul_nonneg hMg_nn (Real.rpow_nonneg (ang_pos v).le _))
    calc ‖v - w‖ * (g v * h w)
        ≤ (2 * ang v * ang w) * ((Mg * ang v ^ (-p)) * (Mh * ang w ^ (-p))) :=
          mul_le_mul hvw hprod_le (mul_nonneg (hg_nn v) (hh_nn w))
            (by have := ang_pos v; have := ang_pos w; positivity)
      _ = 2 * Mg * Mh * (ang v * ang v ^ (-p)) * (ang w * ang w ^ (-p)) := by ring
      _ = 2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1)) := by rw [hang_v, hang_w]
  refine lt_of_le_of_lt hbound ?_
  have hfin : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) hfin

/-- `Qplus g h v = (QplusENN g h v).toReal` whenever `g, h ≥ 0` are measurable and
`QplusENN g h v < ⊤`. -/
lemma Qplus_eq_toReal_QplusENN
    {g h : Vec3 → ℝ} (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ v, 0 ≤ g v) (hh_nn : ∀ v, 0 ≤ h v) {v : Vec3}
    (hfin : QplusENN g h v < ⊤) :
    Qplus g h v = (QplusENN g h v).toReal := by
  let F : Vec3 × Sphere2 → ℝ := fun p => ‖v - p.1‖ * (g (vPost v p.1 p.2.1) * h (wPost v p.1 p.2.1))
  have hF_meas : Measurable F := by
    dsimp only [F]; unfold vPost wPost
    exact (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul
      ((hg_meas.comp (by fun_prop)).mul (hh_meas.comp (by fun_prop)))
  have hF_nn : ∀ p : Vec3 × Sphere2, 0 ≤ F p := fun p =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg_nn _) (hh_nn _))
  have hF_int : Integrable F ((volume : Measure Vec3).prod sphereProb) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∀ p : Vec3 × Sphere2, ‖F p‖ₑ = ENNReal.ofReal (F p) := fun p => by
      rw [Real.eNorm_eq_ofReal (hF_nn p)]
    simp_rw [hnorm]
    rw [MeasureTheory.lintegral_prod (fun p : Vec3 × Sphere2 => ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    exact hfin
  have hprod_eq : Qplus g h v = ∫ p : Vec3 × Sphere2, F p ∂((volume : Measure Vec3).prod sphereProb) :=
    (integral_prod F hF_int).symm
  rw [hprod_eq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
    hF_meas.aestronglyMeasurable]
  congr 1
  rw [MeasureTheory.lintegral_prod (fun p : Vec3 × Sphere2 => ENNReal.ofReal (F p))
    (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
  rfl

/-- Symmetry `QplusENN h g v = QplusENN g h v` via `σ ↦ -σ` on `𝕊²`. -/
lemma QplusENN_symm (g h : Vec3 → ℝ) (v : Vec3) :
    QplusENN h g v = QplusENN g h v := by
  unfold QplusENN
  refine lintegral_congr fun w => ?_
  let negR : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have hmp_area := sphereArea_isometry_invariant negR
  let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
  have hfNeg_meas : Measurable fNeg :=
    (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hfNeg_emb : MeasurableEmbedding fNeg :=
    (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
  have hmp_prob : MeasurePreserving fNeg sphereProb sphereProb := by
    refine ⟨hfNeg_meas, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1
      exact hmp_area.map_eq
    · exact hfNeg_meas.aemeasurable
  rw [← hmp_prob.lintegral_comp_emb hfNeg_emb]
  refine lintegral_congr fun σ => ?_
  have hv' : vPost v w (fNeg σ).1 = wPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  have hw' : wPost v w (fNeg σ).1 = vPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  rw [hv', hw', mul_comm (h (wPost v w σ.1))]

/-- Pointwise splitting `Qplus f f v ≤ Qplus G G v + 2 * (QplusENN F G v).toReal + Qplus F F v`
for a.e. `v` whenever `0 ≤ f ≤ G + F` and `f, G, F` have finite `‖·‖_p`. -/
lemma Qplus_le_split_ae
    {p : ℝ} (hp : 6 < p) {f G F : Vec3 → ℝ}
    (hf_meas : Measurable f) (hG_meas : Measurable G) (hF_meas : Measurable F)
    (hf_nn : ∀ v, 0 ≤ f v) (hG_nn : ∀ v, 0 ≤ G v) (hF_nn : ∀ v, 0 ≤ F v)
    (hle : ∀ v, f v ≤ G v + F v)
    (hf_bd : weightedSupENNVel p f < ⊤) (hG_bd : weightedSupENNVel p G < ⊤)
    (hF_bd : weightedSupENNVel p F < ⊤) :
    ∀ᵐ v : Vec3 ∂volume,
      Qplus f f v ≤ Qplus G G v + 2 * (QplusENN F G v).toReal + Qplus F F v := by
  have hm_Q : ∀ (a b : Vec3 → ℝ), Measurable a → Measurable b → Measurable (QplusENN a b) := by
    intro a b ha hb
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
    have hm2 : Measurable (fun vw : Vec3 × Vec3 =>
        ∫⁻ σ : Sphere2, ENNReal.ofReal (‖vw.1 - vw.2‖ * (a (vPost vw.1 vw.2 σ.1) * b (wPost vw.1 vw.2 σ.1))) ∂sphereProb) :=
      hm1.lintegral_prod_right'
    exact hm2.lintegral_prod_right'
  have hff_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN f f v < ⊤ :=
    ae_lt_top (hm_Q f f hf_meas hf_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hf_meas hf_meas hf_nn hf_nn hf_bd hf_bd).ne
  have hGG_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN G G v < ⊤ :=
    ae_lt_top (hm_Q G G hG_meas hG_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hG_meas hG_meas hG_nn hG_nn hG_bd hG_bd).ne
  have hFG_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN F G v < ⊤ :=
    ae_lt_top (hm_Q F G hF_meas hG_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hF_meas hG_meas hF_nn hG_nn hF_bd hG_bd).ne
  have hFF_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN F F v < ⊤ :=
    ae_lt_top (hm_Q F F hF_meas hF_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hF_meas hF_meas hF_nn hF_nn hF_bd hF_bd).ne
  filter_upwards [hff_ae, hGG_ae, hFG_ae, hFF_ae] with v hff hGG hFG hFF
  rw [Qplus_eq_toReal_QplusENN hf_meas hf_meas hf_nn hf_nn hff,
      Qplus_eq_toReal_QplusENN hG_meas hG_meas hG_nn hG_nn hGG,
      Qplus_eq_toReal_QplusENN hF_meas hF_meas hF_nn hF_nn hFF]
  have hGF : QplusENN G F v = QplusENN F G v := QplusENN_symm F G v
  have hENN4 : QplusENN f f v ≤ QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := by
    let term : (Vec3 → ℝ) → (Vec3 → ℝ) → Vec3 → Sphere2 → ℝ≥0∞ := fun a b w σ =>
      ENNReal.ofReal (‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1)))
    have hmσ : ∀ (a b : Vec3 → ℝ) (w : Vec3), Measurable a → Measurable b →
        Measurable (fun σ : Sphere2 => term a b w σ) := by
      intro a b w ha hb
      dsimp only [term]; unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
    have hmw : ∀ (a b : Vec3 → ℝ), Measurable a → Measurable b →
        Measurable (fun w : Vec3 => ∫⁻ σ : Sphere2, term a b w σ ∂sphereProb) := by
      intro a b ha hb
      have hjoint : Measurable (fun p : Vec3 × Sphere2 => term a b p.1 p.2) := by
        dsimp only [term]; unfold vPost wPost
        exact ENNReal.measurable_ofReal.comp
          ((by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul
            ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
      exact hjoint.lintegral_prod_right'
    have hpt_w : ∀ w : Vec3,
        (∫⁻ σ : Sphere2, term f f w σ ∂sphereProb) ≤
        (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb) := by
      intro w
      have hs1 := hmσ G G w hG_meas hG_meas
      have hs2 := hmσ F G w hF_meas hG_meas
      have hs3 := hmσ G F w hG_meas hF_meas
      have hs12 : Measurable (fun σ : Sphere2 => term G G w σ + term F G w σ) := hs1.add hs2
      have hs123 : Measurable (fun σ : Sphere2 => term G G w σ + term F G w σ + term G F w σ) := hs12.add hs3
      rw [← lintegral_add_left hs1, ← lintegral_add_left hs12, ← lintegral_add_left hs123]
      refine lintegral_mono fun σ => ?_
      dsimp only [term]
      have hprod : f (vPost v w σ.1) * f (wPost v w σ.1) ≤
          G (vPost v w σ.1) * G (wPost v w σ.1) +
          F (vPost v w σ.1) * G (wPost v w σ.1) +
          G (vPost v w σ.1) * F (wPost v w σ.1) +
          F (vPost v w σ.1) * F (wPost v w σ.1) := by
        have h1 := hle (vPost v w σ.1)
        have h2 := hle (wPost v w σ.1)
        have hn1 := hf_nn (vPost v w σ.1)
        have hn2 := hf_nn (wPost v w σ.1)
        nlinarith [hG_nn (vPost v w σ.1), hG_nn (wPost v w σ.1),
                   hF_nn (vPost v w σ.1), hF_nn (wPost v w σ.1)]
      have hmul := mul_le_mul_of_nonneg_left hprod (norm_nonneg (v - w))
      calc ENNReal.ofReal (‖v - w‖ * (f (vPost v w σ.1) * f (wPost v w σ.1)))
          ≤ ENNReal.ofReal (‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) +
              ‖v - w‖ * (F (vPost v w σ.1) * G (wPost v w σ.1)) +
              ‖v - w‖ * (G (vPost v w σ.1) * F (wPost v w σ.1)) +
              ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1))) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by
            have h1nn : 0 ≤ ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hG_nn _) (hG_nn _))
            have h2nn : 0 ≤ ‖v - w‖ * (F (vPost v w σ.1) * G (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hF_nn _) (hG_nn _))
            have h3nn : 0 ≤ ‖v - w‖ * (G (vPost v w σ.1) * F (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hG_nn _) (hF_nn _))
            have h4nn : 0 ≤ ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hF_nn _) (hF_nn _))
            rw [ENNReal.ofReal_add (by linarith) h4nn,
                ENNReal.ofReal_add (by linarith) h3nn,
                ENNReal.ofReal_add h1nn h2nn]
    have hsum_w :
        (∫⁻ w : Vec3, (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb)) =
        QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := by
      have hm1 := hmw G G hG_meas hG_meas
      have hm2 := hmw F G hF_meas hG_meas
      have hm3 := hmw G F hG_meas hF_meas
      have hm12 : Measurable (fun w : Vec3 =>
          (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) + (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb)) :=
        hm1.add hm2
      have hm123 : Measurable (fun w : Vec3 =>
          (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) + (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb)) :=
        hm12.add hm3
      rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
      rfl
    calc QplusENN f f v = ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, term f f w σ ∂sphereProb := rfl
      _ ≤ ∫⁻ w : Vec3, ((∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb)) := lintegral_mono hpt_w
      _ = QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := hsum_w
  have hENN : QplusENN f f v ≤ QplusENN G G v + QplusENN F G v + QplusENN F G v + QplusENN F F v := by
    rwa [hGF] at hENN4
  have htop : QplusENN G G v + QplusENN F G v + QplusENN F G v + QplusENN F F v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩, hFG.ne⟩, hFF.ne⟩
  have htoR := ENNReal.toReal_mono htop hENN
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩, hFG.ne⟩) hFF.ne,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩) hFG.ne,
      ENNReal.toReal_add hGG.ne hFG.ne] at htoR
  linarith

/-- Square-root Maxwellian `G(v) = exp(λ) √(M(v))` for `M = maxwellian m0 0 temp`. -/
noncomputable def sqrtMaxw (m0 temp lam : ℝ) (v : Vec3) : ℝ :=
  Real.exp lam * Real.sqrt (maxwellian m0 0 temp v)

lemma sqrtMaxw_eq_const_exp {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp) (v : Vec3) :
    sqrtMaxw m0 temp lam v =
      (Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))) *
        Real.exp (-‖v‖ ^ 2 / (4 * temp)) := by
  unfold sqrtMaxw maxwellian
  simp only [sub_zero]
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
  ring_nf

lemma sqrtMaxw_mul_post {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp)
    (v w : Vec3) (σ : Sphere2) :
    sqrtMaxw m0 temp lam (vPost v w σ.1) * sqrtMaxw m0 temp lam (wPost v w σ.1) =
      sqrtMaxw m0 temp lam v * sqrtMaxw m0 temp lam w := by
  unfold sqrtMaxw
  have h1 : Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
      Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1)) =
      Real.sqrt (maxwellian m0 0 temp v) * Real.sqrt (maxwellian m0 0 temp w) := by
    rw [← Real.sqrt_mul (maxwellian_pos hm0 htemp 0 _).le,
        ← Real.sqrt_mul (maxwellian_pos hm0 htemp 0 _).le,
        maxwellian_mul_post]
  calc Real.exp lam * Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
        (Real.exp lam * Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1)))
      = Real.exp lam ^ 2 * (Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
          Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1))) := by ring
    _ = Real.exp lam ^ 2 * (Real.sqrt (maxwellian m0 0 temp v) *
          Real.sqrt (maxwellian m0 0 temp w)) := by rw [h1]
    _ = Real.exp lam * Real.sqrt (maxwellian m0 0 temp v) *
        (Real.exp lam * Real.sqrt (maxwellian m0 0 temp w)) := by ring

/-- `Qplus G G v = G v * nu G v` for `G = sqrtMaxw m0 temp lam`, and `G` has finite `‖·‖_p`. -/
lemma sqrtMaxw_Qplus_and_bound {p m0 temp lam : ℝ} (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    (∀ v : Vec3, Qplus (sqrtMaxw m0 temp lam) (sqrtMaxw m0 temp lam) v =
      sqrtMaxw m0 temp lam v * nu (sqrtMaxw m0 temp lam) v) ∧
    weightedSupENNVel p (sqrtMaxw m0 temp lam) < ⊤ ∧
    Integrable (fun w : Vec3 => ang w * sqrtMaxw m0 temp lam w) volume := by
  let G := sqrtMaxw m0 temp lam
  have hQ : ∀ v : Vec3, Qplus G G v = G v * nu G v := by
    intro v
    unfold Qplus nu
    have hinner : ∀ w : Vec3,
        ∫ σ : Sphere2, ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) ∂sphereProb =
        G v * (‖v - w‖ * G w) := by
      intro w
      have hconst : ∀ σ : Sphere2,
          ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) = G v * (‖v - w‖ * G w) := fun σ => by
        rw [sqrtMaxw_mul_post hm0 htemp]; ring
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    rw [integral_const_mul]
  -- Write `G = c * maxwellian 1 0 (2 * temp)` to reuse `maxwellian_weighted_bound`
  set c : ℝ := Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
      (2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hG_eq : ∀ v : Vec3, G v = c * maxwellian 1 0 (2 * temp) v := by
    intro v
    rw [show G v = sqrtMaxw m0 temp lam v from rfl, sqrtMaxw_eq_const_exp hm0 htemp v]
    unfold maxwellian
    simp only [sub_zero, one_mul]
    have hpow_cancel : (2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2) *
        (2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h2 : 2 * (2 * temp) = 4 * temp := by ring
    rw [h2]
    calc Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
            Real.exp (-‖v‖ ^ 2 / (4 * temp))
        = Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
            ((2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2) *
              (2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2)) *
            Real.exp (-‖v‖ ^ 2 / (4 * temp)) := by rw [hpow_cancel, mul_one]
      _ = c * ((2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * temp))) := by
          dsimp [c]; ring
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p 1 (2 * temp) 0 (by linarith) zero_lt_one (by linarith)
  have hG_bd : weightedSupENNVel p G < ⊤ := by
    have hle : weightedSupENNVel p G ≤ ENNReal.ofReal (c * KM) := by
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hG_eq v, abs_of_nonneg (mul_nonneg hc_pos.le (maxwellian_pos zero_lt_one (by linarith) 0 v).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hKM v
      nlinarith
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hG_int : Integrable (fun w : Vec3 => ang w * G w) volume := by
    have hdom : Integrable (fun w : Vec3 => (c * KM) * ang w ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul (c * KM)
    have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
    refine hdom.mono' ((by unfold ang angR; fun_prop : Measurable ang).mul hG_meas).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have hG_nn : 0 ≤ G w := by rw [hG_eq w]; exact mul_nonneg hc_pos.le (maxwellian_pos zero_lt_one (by linarith) 0 w).le
    rw [Real.norm_of_nonneg (mul_nonneg (ang_pos w).le hG_nn)]
    have h1 := hKM w
    have hGw : ang w ^ p * G w ≤ c * KM := by rw [hG_eq w]; nlinarith
    have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
    have hGw' : G w ≤ (c * KM) * ang w ^ (-p) := by
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hGw
    have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
    calc ang w * G w ≤ ang w * ((c * KM) * ang w ^ (-p)) :=
          mul_le_mul_of_nonneg_left hGw' (ang_pos w).le
      _ = (c * KM) * (ang w * ang w ^ (-p)) := by ring
      _ = (c * KM) * ang w ^ (-(p - 1)) := by rw [hang_w]
  exact ⟨hQ, hG_bd, hG_int⟩

/-! ### 3. Carleman `Q⁺(F, G)` bound and 2D slab `|w₀ - v₀| < θ` estimate -/

/-- By Carleman (`hZ5`), `plane_radial_integral`, and `lintegral_div_norm_eq_sphere_radial`:
for any nonnegative measurable `g : ℝ³ → ℝ`, `G = sqrtMaxw m0 temp lam`, and every `v ∈ ℝ³`,
`QplusENN g G v ≤ ENNReal.ofReal (C_G) * ∫⁻ w, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖`
where `C_G = 4 * temp * exp(λ) * √(m0 * (2π * temp)^(-3/2))`. -/
lemma carleman_FG_bound
    (hZ5 : ZhuCarlemanZ5) {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp)
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ w, 0 ≤ g w) (v : Vec3) :
    let CG : ℝ := 4 * temp * Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
    QplusENN g (sqrtMaxw m0 temp lam) v ≤
      ENNReal.ofReal CG * ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖ := by
  intro CG
  let G := sqrtMaxw m0 temp lam
  set c0 : ℝ := Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
  have hG_nn : ∀ w, 0 ≤ G w := fun w => by unfold G sqrtMaxw; positivity
  rw [hZ5 g G hg_meas hG_meas hg_nn hG_nn v]
  -- Evaluate the 1D exponential integral `∫₀^∞ exp(-u / (4 * temp)) du = 4 * temp`
  have hexp_int : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u / (4 * temp)))) =
      ENNReal.ofReal (4 * temp) := by
    let F : ℝ → ℝ := fun u => -(4 * temp) * Real.exp (-u / (4 * temp))
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-u / (4 * temp))) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => -s / (4 * temp)) (-(4 * temp)⁻¹) u := by
        have h := (hasDerivAt_neg u).div_const (4 * temp)
        convert h using 1
        ring
      convert h1.exp.const_mul (-(4 * temp)) using 1
      have hne : (4 * temp : ℝ) ≠ 0 := by positivity
      field_simp
    have htend : Tendsto F atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => u / (4 * temp)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      have h2 : Tendsto (fun u : ℝ => Real.exp (-(u / (4 * temp)))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have hF : F = fun u => -(4 * temp) * Real.exp (-(u / (4 * temp))) := by
        ext u; simp [F, neg_div]
      rw [hF]; simpa using h2.const_mul (-(4 * temp))
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-u / (4 * temp))) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
        (fun u hu => hderiv u (le_of_lt hu)) (fun u _ => (Real.exp_pos _).le) htend
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu => hderiv u (le_of_lt hu)) hint htend
    have hF0 : F 0 = -(4 * temp) := by simp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u => (Real.exp_pos _).le)]
    congr 1; linarith
  -- Bound the inner plane integral for each `ω : Sphere2`
  have hplane : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ s in Ioi (0 : ℝ),
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) ≤
      ENNReal.ofReal (Real.pi * CG) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)) := by
    intro ω
    have hfactor : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        (∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) =
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
      intro θ _
      have hinner : ∀ s ∈ Ioi (0 : ℝ),
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) =
          (ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) *
            (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
        intro s hs
        have hs0 : 0 ≤ s := le_of_lt hs
        have hm_r : Measurable (fun r : ℝ =>
            ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) :=
          ENNReal.measurable_ofReal.mul (ENNReal.measurable_ofReal.comp (hG_meas.comp (by fun_prop)))
        rw [← lintegral_const_mul _ hm_r]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 ≤ r := le_of_lt hr
        rw [ENNReal.ofReal_mul (mul_nonneg hs0 (hg_nn _)),
            ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul hr0]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      have hm_s : Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) :=
        ENNReal.measurable_ofReal.mul
          (ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_const.add (measurable_id.smul_const ω.1))))
      exact lintegral_mul_const _ hm_s
    rw [setLIntegral_congr_fun measurableSet_Ioc hfactor]
    have hm_θ : Measurable (fun θ : ℝ =>
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
      have hm_od : Measurable (fun θ : ℝ => orthoDir ω θ) := by unfold orthoDir; fun_prop
      have hjoint : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal p.2 * ENNReal.ofReal (G (v + p.2 • orthoDir ω p.1))) :=
        (ENNReal.measurable_ofReal.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp (hG_meas.comp
            (measurable_const.add (measurable_snd.smul (hm_od.comp measurable_fst)))))
      exact hjoint.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    rw [lintegral_const_mul _ hm_θ, mul_comm]
    gcongr
    -- Apply `plane_radial_integral` to `F(u) = ENNReal.ofReal (c0 * exp(-u / (4 * temp)))`
    have hG_rad : ∀ θ r : ℝ,
        ENNReal.ofReal (G (v + r • orthoDir ω θ)) =
          ENNReal.ofReal (c0 * Real.exp (-‖v + r • orthoDir ω θ‖ ^ 2 / (4 * temp))) := by
      intro θ r
      rw [show G (v + r • orthoDir ω θ) = sqrtMaxw m0 temp lam (v + r • orthoDir ω θ) from rfl,
          sqrtMaxw_eq_const_exp hm0 htemp]
    simp_rw [hG_rad]
    rw [plane_radial_integral ω v (fun u => ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp))))
      (ENNReal.measurable_ofReal.comp (by fun_prop))]
    have hsub : Ioi ((inner ℝ v ω.1) ^ 2) ⊆ Ioi (0 : ℝ) :=
      fun u hu => lt_of_le_of_lt (sq_nonneg _) hu
    calc ENNReal.ofReal Real.pi *
            ∫⁻ u in Ioi ((inner ℝ v ω.1) ^ 2), ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp)))
        ≤ ENNReal.ofReal Real.pi *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp))) := by
          gcongr
      _ = ENNReal.ofReal Real.pi *
            (ENNReal.ofReal c0 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u / (4 * temp)))) := by
          congr 1
          simp_rw [ENNReal.ofReal_mul hc0_pos.le]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
      _ = ENNReal.ofReal (Real.pi * CG) := by
          rw [hexp_int, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hc0_pos.le)]
          congr 1; dsimp [CG, c0]; ring
  calc ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ s in Ioi (0 : ℝ),
                ∫⁻ r in Ioi (0 : ℝ),
                  ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ))))
            ∂sphereArea
      ≤ ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (ENNReal.ofReal (Real.pi * CG) *
              ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)))
            ∂sphereArea := by
        gcongr
        exact hplane _
    _ = ENNReal.ofReal CG *
          ∫⁻ ω : Sphere2,
            (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)))
            ∂sphereArea := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [Real.pi_ne_zero]
    _ = ENNReal.ofReal CG * ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖ := by
        rw [lintegral_div_norm_eq_sphere_radial v (fun w => ENNReal.ofReal (g w))
          (ENNReal.measurable_ofReal.comp hg_meas)]

/-- Slab bound for the singular kernel `‖v - w‖⁻¹`: for `p > 6`, `θ > 0`, and any `v ∈ ℝ³`,
`∫⁻_{w : |w 0 - v 0| < θ} ang w ^ (-p) / ‖v - w‖ dw ≤ 6 * π * θ`. -/
lemma inv_norm_slab_bound {p θ : ℝ} (hp : 6 < p) (hθ : 0 < θ) (v : Vec3) :
    (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
      ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖) ≤
      ENNReal.ofReal (6 * Real.pi * θ) := by
  -- Factor `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` via `(w 0, (w 1, w 2))`
  let eFin : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
  have heFin_mp : MeasurePreserving eFin volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
      volume_preserving_finTwoArrow ℝ
    have h3 : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod h2
    have h1' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
        volume (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using h1
    simpa only [eFin, MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using h3.comp h1'
  let e3 : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans eFin
  have he3_mp : MeasurePreserving e3 volume volume :=
    heFin_mp.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have he3_apply : ∀ w : Vec3, e3 w = (w 0, (w 1, w 2)) := fun _ => rfl
  -- Pointwise domination using `w' = (w 1, w 2)` and `v' = (v 1, v 2)`
  let h2 : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) /
      ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2))
  have hh2_meas : Measurable h2 :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).div (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hS_meas : MeasurableSet {w : Vec3 | |w 0 - v 0| < θ} :=
    isOpen_lt (by fun_prop : Continuous fun w : Vec3 => |w 0 - v 0|) continuous_const |>.measurableSet
  have hdom : (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
        ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖) ≤
      ∫⁻ w : Vec3,
        (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0) := by
    rw [← lintegral_indicator hS_meas]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ {w : Vec3 | |w 0 - v 0| < θ}
    · have hw_lt : |w 0 - v 0| < θ := hw
      have hw' : w 0 ∈ Ioo (v 0 - θ) (v 0 + θ) := by
        have := abs_lt.mp hw_lt; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      have h1 : ang w ^ (-p) ≤ (1 + w 1 ^ 2 + w 2 ^ 2) ^ (-2 : ℝ) := by
        have hbase : 1 + w 1 ^ 2 + w 2 ^ 2 ≤ ang w ^ 2 := by
          rw [ang_sq, norm_sq_vec3]; linarith [sq_nonneg (w 0)]
        have hpos1 : 0 < 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity
        have hge1 : 1 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 := by linarith [sq_nonneg (w 1), sq_nonneg (w 2)]
        calc ang w ^ (-p) ≤ ang w ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
          _ = (ang w ^ 2) ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast (ang w) 2, ← Real.rpow_mul (ang_pos w).le]; norm_num
          _ ≤ (1 + w 1 ^ 2 + w 2 ^ 2) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos hpos1 hbase (by norm_num)
      have h2_norm : Real.sqrt ((w 1 - v 1) ^ 2 + (w 2 - v 2) ^ 2) ≤ ‖v - w‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (v - w)), norm_sq_vec3]
        apply Real.sqrt_le_sqrt
        have h0 : (v - w) 0 = v 0 - w 0 := rfl
        have h1' : (v - w) 1 = v 1 - w 1 := rfl
        have h2' : (v - w) 2 = v 2 - w 2 := rfl
        rw [h0, h1', h2']; nlinarith [sq_nonneg (v 0 - w 0)]
      dsimp [h2]
      exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2_norm)
    · have hw' : w 0 ∉ Ioo (v 0 - θ) (v 0 + θ) := fun hmem =>
        hw (show |w 0 - v 0| < θ from abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  -- Change coordinates via `e3` and factor `w 0` from `(w 1, w 2)`
  have hfactor : (∫⁻ w : Vec3,
        (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0)) =
      ENNReal.ofReal (2 * θ) * ∫⁻ q : ℝ × ℝ, h2 q := by
    have hcomp : (∫⁻ w : Vec3,
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0)) =
        ∫⁻ p : ℝ × (ℝ × ℝ), (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1 := by
      rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]
      rfl
    rw [hcomp, Measure.volume_eq_prod, lintegral_prod]
    · have hinner : ∀ x : ℝ,
          (∫⁻ q : ℝ × ℝ, (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 q) x) =
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => ∫⁻ q : ℝ × ℝ, h2 q) x := by
        intro x; by_cases hx : x ∈ Ioo (v 0 - θ) (v 0 + θ) <;> simp [hx]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      rw [show (v 0 + θ) - (v 0 - θ) = 2 * θ by ring, mul_comm]
    · have hm : Measurable (fun p : ℝ × (ℝ × ℝ) =>
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1) := by
        have : (fun p : ℝ × (ℝ × ℝ) => (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1) =
            ((Ioo (v 0 - θ) (v 0 + θ) ×ˢ (Set.univ : Set (ℝ × ℝ)))).indicator (fun p => h2 p.2) := by
          ext p; by_cases h : p.1 ∈ Ioo (v 0 - θ) (v 0 + θ) <;> simp [h]
        rw [this]
        exact (hh2_meas.comp measurable_snd).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
      exact hm.aemeasurable
  -- Bound `∫⁻ q : ℝ × ℝ, h2 q ≤ ENNReal.ofReal (3 * Real.pi)` by splitting `{‖q - v'‖ ≤ 1}` and `{> 1}`
  have h2D : (∫⁻ q : ℝ × ℝ, h2 q) ≤ ENNReal.ofReal (3 * Real.pi) := by
    let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2) ≤ 1}
    have hB_meas : MeasurableSet B :=
      isClosed_le (by fun_prop) continuous_const |>.measurableSet
    rw [← lintegral_add_compl h2 hB_meas]
    -- Part 1: on `B`, `(1 + q1^2 + q2^2)^(-2) ≤ 1`, translate by `(v 1, v 2)` and use `polarCoord`
    have hB1 : (∫⁻ q in B, h2 q) ≤ ENNReal.ofReal (2 * Real.pi) := by
      have h1 : (∫⁻ q in B, h2 q) ≤
          ∫⁻ q : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) (q.1 - v 1, q.2 - v 2) := by
        rw [← lintegral_indicator hB_meas]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ B
        · have hq' : (q.1 - v 1, q.2 - v 2) ∈ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := hq
          simp only [Set.indicator_of_mem hq, Set.indicator_of_mem hq', h2]
          have hle1 : (1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ) ≤ 1 := by
            have hge1 : 1 ≤ 1 + q.1 ^ 2 + q.2 ^ 2 := by linarith [sq_nonneg q.1, sq_nonneg q.2]
            exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
          rw [div_eq_mul_inv]
          calc ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) *
                (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹
              ≤ ENNReal.ofReal 1 * (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹ := by
                gcongr
            _ = (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹ := by simp
        · simp [Set.indicator_of_notMem hq]
      refine le_trans h1 ?_
      have htr : (∫⁻ q : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) (q.1 - v 1, q.2 - v 2)) =
          ∫⁻ z : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) z := by
        let G0 : ℝ × ℝ → ℝ≥0∞ := ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
          (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
        have heq : (fun q : ℝ × ℝ => G0 (q.1 - v 1, q.2 - v 2)) = fun q => G0 (q + (-(v 1), -(v 2))) := by
          ext q; simp only [sub_eq_add_neg]; rfl
        change (∫⁻ q : ℝ × ℝ, G0 (q.1 - v 1, q.2 - v 2)) = ∫⁻ z : ℝ × ℝ, G0 z
        rw [heq]
        exact MeasureTheory.lintegral_add_right_eq_self G0 (-(v 1), -(v 2))
      rw [htr, ← lintegral_comp_polarCoord_symm,
          show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
          Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · have hinner : ∀ r : ℝ,
            (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r •
                ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                  (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                  (polarCoord.symm (r, θ))) ≤
            (Ioc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) r := by
          intro r
          by_cases hr : r ∈ Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hr]
            have hrpos : 0 < r := hr.1
            have hsimp : ∀ θ : ℝ,
                ENNReal.ofReal r •
                  ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                    (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                    (polarCoord.symm (r, θ)) = 1 := by
              intro θ
              have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
                simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
              have hrt : Real.sqrt ((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) = r := by
                rw [hsq, Real.sqrt_sq hrpos.le]
              have hmem : polarCoord.symm (r, θ) ∈ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := by
                change Real.sqrt _ ≤ 1; rw [hrt]; exact hr.2
              simp only [Set.indicator_of_mem hmem, hrt, smul_eq_mul]
              exact ENNReal.mul_inv_cancel (by simp [hrpos]) ENNReal.ofReal_ne_top
            simp_rw [hsimp]
            rw [setLIntegral_const, one_mul, Real.volume_Ioo,
                show Real.pi - -Real.pi = 2 * Real.pi by ring]
          · rw [Set.indicator_of_notMem hr]
            have hzero : ∀ θ : ℝ,
                ENNReal.ofReal r •
                  ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                    (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                    (polarCoord.symm (r, θ)) = 0 := by
              intro θ
              by_cases hr0 : r ≤ 0
              · simp [ENNReal.ofReal_of_nonpos hr0]
              · have hr1 : 1 < r := by
                  have hgt : 0 < r := lt_of_not_ge hr0
                  by_contra hle; exact hr ⟨hgt, le_of_not_gt hle⟩
                have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
                  simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
                have hrt : Real.sqrt ((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) = r := by
                  rw [hsq, Real.sqrt_sq (by linarith)]
                have hnot : polarCoord.symm (r, θ) ∉ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := by
                  change ¬ Real.sqrt _ ≤ 1; rw [hrt]; linarith
                rw [Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
            simp_rw [hzero]; simp
        refine le_trans (lintegral_mono hinner) ?_
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Ioc_inter_Ioi, max_self, setLIntegral_const, Real.volume_Ioc]
        norm_num
      · have hB0_meas : MeasurableSet {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} :=
          isClosed_le (by fun_prop) continuous_const |>.measurableSet
        have hm_ind : Measurable (({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)) :=
          (ENNReal.measurable_ofReal.comp (by fun_prop)).inv.indicator hB0_meas
        exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hm_ind.comp continuous_polarCoord_symm.measurable)).aemeasurable
    -- Part 2: on `Bᶜ`, `‖q - v'‖⁻¹ ≤ 1`, and `∫_{ℝ²} (1 + ‖q‖²)^{-2} dq = π`
    have hB2 : (∫⁻ q in Bᶜ, h2 q) ≤ ENNReal.ofReal Real.pi := by
      have hle : (∫⁻ q in Bᶜ, h2 q) ≤
          ∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) := by
        rw [← lintegral_indicator hB_meas.compl]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ Bᶜ
        · rw [Set.indicator_of_mem hq]
          have hgt : 1 < Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2) := lt_of_not_ge hq
          dsimp [h2]
          calc ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) /
                ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2))
              ≤ ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) / ENNReal.ofReal 1 :=
                ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hgt.le) _
            _ = ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) := by simp
        · simp [Set.indicator_of_notMem hq]
      refine le_trans hle ?_
      rw [← lintegral_comp_polarCoord_symm,
          show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
          Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · have hinner : ∀ r : ℝ,
            (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • ENNReal.ofReal ((1 + (polarCoord.symm (r, θ)).1 ^ 2 +
                (polarCoord.symm (r, θ)).2 ^ 2) ^ (-2 : ℝ))) =
            ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ)) := by
          intro r
          have hrad : ∀ θ : ℝ,
              1 + (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = 1 + r ^ 2 := by
            intro θ; simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
          simp_rw [hrad, smul_eq_mul, setLIntegral_const, Real.volume_Ioo,
            show Real.pi - -Real.pi = 2 * Real.pi by ring]
          by_cases hr : 0 ≤ r
          · rw [← ENNReal.ofReal_mul hr, mul_comm]
          · have h1 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hr)
            have h2 : ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ)) = 0 :=
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (by positivity))
            rw [h1, h2]; simp
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        -- `∫₀^∞ r (1 + r²)^(-2) dr = 1/2`
        have hr_int : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ))) =
            ENNReal.ofReal (1 / 2) := by
          let F : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (1 + r ^ 2)⁻¹
          have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * (1 + r ^ 2) ^ (-2 : ℝ)) r := by
            intro r _
            have hpos : 0 < 1 + r ^ 2 := by positivity
            have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
              have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
              exact hp.const_add 1
            have h2 := (h1.inv (ne_of_gt hpos)).const_mul (-(1 / 2 : ℝ))
            convert h2 using 1
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
            field_simp
          have htend : Tendsto F atTop (nhds 0) := by
            have h1 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
              tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero)
            simpa [F] using (tendsto_inv_atTop_zero.comp h1).const_mul (-(1 / 2 : ℝ))
          have hint : IntegrableOn (fun r : ℝ => r * (1 + r ^ 2) ^ (-2 : ℝ)) (Ioi 0) volume :=
            integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
              (fun r hr => hderiv r (le_of_lt hr))
              (fun r hr => by have : 0 < r := hr; positivity) htend
          have hval := integral_Ioi_of_hasDerivAt_of_tendsto
            (hderiv 0 le_rfl).continuousAt.continuousWithinAt
            (fun r hr => hderiv r (le_of_lt hr)) hint htend
          have hF0 : F 0 = -(1 / 2 : ℝ) := by simp [F]
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                have : 0 < r := hr; positivity)]
          congr 1; rw [hval, hF0]; ring
        rw [hr_int, ← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
    calc (∫⁻ q in B, h2 q) + (∫⁻ q in Bᶜ, h2 q)
        ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal Real.pi := add_le_add hB1 hB2
      _ = ENNReal.ofReal (3 * Real.pi) := by
          rw [← ENNReal.ofReal_add (by positivity) Real.pi_pos.le]; congr 1; ring
  calc (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
          ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖)
      ≤ ENNReal.ofReal (2 * θ) * ∫⁻ q : ℝ × ℝ, h2 q := by rw [← hfactor]; exact hdom
    _ ≤ ENNReal.ofReal (2 * θ) * ENNReal.ofReal (3 * Real.pi) := by gcongr
    _ = ENNReal.ofReal (6 * Real.pi * θ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! ### 4. Relative-entropy tail bounds (`eq:Fsmall`) for `F = (f - G)_+` -/

/-- Relative-entropy smallness of `F = (f - G)_+` where `G = exp(λ) √(M)` (eq. (3.4)):
for `λ ≥ max 4 (2 + |log M_max|)` and all `s ≥ 0`:
1. `∫ F(s) ≤ 2 (H₀ + 1) / λ`,
2. `∫ ⟨v⟩ F(s) ≤ (1 + max temp 2) (H₀ + 1) / √λ`. -/
lemma relEntropy_pos_part_bounds
    (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 lam : ℝ} (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (_hH0 : 0 ≤ H0)
    (hlam : max 4 (2 + |Real.log (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))|) ≤ lam)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    {s : ℝ} (hs : 0 ≤ s) :
    let F : Torus1 × Vec3 → ℝ := fun yw => max (f s yw - sqrtMaxw m0 temp lam yw.2) 0
    Integrable F volume ∧
    Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F yw) volume ∧
    (∫ yw : Torus1 × Vec3, F yw) ≤ 2 * (H0 + 1) / lam ∧
    (∫ yw : Torus1 × Vec3, ang yw.2 * F yw) ≤ (1 + max temp 2) * (H0 + 1) / Real.sqrt lam := by
  intro F
  let Meq : Vec3 → ℝ := maxwellian m0 0 temp
  let Mmax : ℝ := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hMmax_pos : 0 < Mmax := by dsimp [Mmax]; positivity
  have hlam4 : 4 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := by linarith
  have hlam_log : 2 + |Real.log Mmax| ≤ lam := le_trans (le_max_right _ _) hlam
  have hMeq_pos : ∀ v : Vec3, 0 < Meq v := fun v => maxwellian_pos hm0 htemp 0 v
  have hfs_meas : Measurable (f s) := hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hF_meas : Measurable F := (hfs_meas.sub (by unfold sqrtMaxw maxwellian; fun_prop)).max measurable_const
  -- Relative entropy bound at time `s` from `lem_H`
  obtain ⟨hH_cons, hH_dec⟩ := lem_H hZ4 hsol hdat
  have hH_s_nn : 0 ≤ relEntropy1D (f s) Meq := (hH_cons s hs).2.2.2
  have hH_s_le : relEntropy1D (f s) Meq ≤ H0 := by
    have h1 := hH_dec 0 s le_rfl hs
    have h2 : ENNReal.ofReal (relEntropy1D (f s) Meq) ≤ ENNReal.ofReal (relEntropy1D (f 0) Meq) :=
      le_trans le_self_add h1
    exact le_trans ((ENNReal.ofReal_le_ofReal_iff (hH_cons 0 le_rfl).2.2.2).mp h2) hH_init
  -- Integrability of the nonnegative relative-entropy density `r(f s, Meq)`
  let rDens : Torus1 × Vec3 → ℝ := fun yw =>
    f s yw * Real.log (f s yw / Meq yw.2) - f s yw + Meq yw.2
  have hr_nn : ∀ yw, 0 ≤ rDens yw := fun yw =>
    relEntropy_integrand_nonneg (hsol.nonneg s hs yw) (hMeq_pos yw.2)
  have hr_int : Integrable rDens volume := by
    obtain ⟨Ms, hMs_nn, hMs⟩ := hsol.bounded_on_Icc s hs
    have hfs_bd : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ang yw.2 ^ p * f s yw ≤ Ms := by
      filter_upwards [ae_le_essSup (f := fun yw : Torus1 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f s yw|)) (μ := volume)]
        with yw hyw
      rw [abs_of_nonneg (hsol.nonneg s hs yw)] at hyw
      exact (ENNReal.ofReal_le_ofReal_iff hMs_nn).mp (le_trans hyw (hMs s ⟨hs, le_rfl⟩))
    -- `0 ≤ rDens ≤ C_r * ang ^ (-4)` a.e. (wait: `f log(f / M) ≤ f (log(Ms) + |log Mmax| + |v|²/(2 temp))` + `M`)
    have hMeq_int : Integrable (fun yw : Torus1 × Vec3 => Meq yw.2) volume := by
      have h1 : Integrable Meq volume :=
        (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < (2 * temp)⁻¹)).const_mul Mmax |>.congr
          (Eventually.of_forall fun v => by
            unfold Meq maxwellian Mmax
            simp only [sub_zero, div_eq_mul_inv]
            congr 1; congr 1; ring)
      rw [Measure.volume_eq_prod]
      simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : Torus1 => (1 : ℝ)) volume).mul_prod h1
    have hdom_vel : Integrable (fun yw : Torus1 × Vec3 =>
        (Ms * (max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1)) *
          ang yw.2 ^ (-(p - 2)) + Meq yw.2) volume := by
      have h1 : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 ^ (-(p - 2))) volume := by
        rw [Measure.volume_eq_prod]
        simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : Torus1 => (1 : ℝ)) volume).mul_prod
          (integrable_ang_rpow_neg (by linarith : 3 < p - 2))
      exact (h1.const_mul _).add hMeq_int
    have hr_meas : Measurable rDens := by
      dsimp only [rDens]
      have hM_m : Measurable (fun yw : Torus1 × Vec3 => Meq yw.2) := by unfold Meq maxwellian; fun_prop
      exact ((hfs_meas.mul (Real.measurable_log.comp (hfs_meas.div hM_m))).sub hfs_meas).add hM_m
    refine hdom_vel.mono' hr_meas.aestronglyMeasurable ?_
    filter_upwards [hfs_bd] with yw hyw
    rw [Real.norm_of_nonneg (hr_nn yw)]
    have hf0 : 0 ≤ f s yw := hsol.nonneg s hs yw
    have hf_le : f s yw ≤ Ms * ang yw.2 ^ (-p) := by
      have hpos : 0 < ang yw.2 ^ p := Real.rpow_pos_of_pos (ang_pos yw.2) p
      rw [Real.rpow_neg (ang_pos yw.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hyw
    have hlog_le : f s yw * Real.log (f s yw / Meq yw.2) ≤
        f s yw * (max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ * ‖yw.2‖ ^ 2) := by
      by_cases hfz : f s yw = 0
      · simp [hfz]
      have hfpos : 0 < f s yw := lt_of_le_of_ne hf0 (Ne.symm hfz)
      have h1 : f s yw ≤ Ms + 1 := by
        have hge1 : 1 ≤ ang yw.2 ^ p := Real.one_le_rpow (one_le_ang yw.2) (by linarith)
        have : f s yw ≤ ang yw.2 ^ p * f s yw := le_mul_of_one_le_left hf0 hge1
        linarith
      have hlogM : Real.log (Meq yw.2) = Real.log Mmax - ‖yw.2‖ ^ 2 / (2 * temp) := by
        unfold Meq maxwellian Mmax
        simp only [sub_zero]
        rw [Real.log_mul (ne_of_gt hMmax_pos) (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hdiv : Real.log (f s yw / Meq yw.2) ≤
          max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ * ‖yw.2‖ ^ 2 := by
        rw [Real.log_div hfpos.ne' (hMeq_pos yw.2).ne', hlogM]
        have hlf : Real.log (f s yw) ≤ Real.log (Ms + 1) :=
          Real.log_le_log hfpos h1
        have hlm : -Real.log Mmax ≤ |Real.log Mmax| := neg_le_abs _
        have hdiv_eq : ‖yw.2‖ ^ 2 / (2 * temp) = (2 * temp)⁻¹ * ‖yw.2‖ ^ 2 := by ring
        linarith [le_max_left (Real.log (Ms + 1)) 0]
      exact mul_le_mul_of_nonneg_left hdiv hf0
    have hang2 : ang yw.2 ^ 2 * ang yw.2 ^ (-p) = ang yw.2 ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang yw.2) 2, ← Real.rpow_add (ang_pos yw.2)]; ring_nf
    have hge1 : 1 ≤ ang yw.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖yw.2‖]
    have hnsq : ‖yw.2‖ ^ 2 ≤ ang yw.2 ^ 2 := by rw [ang_sq]; linarith
    have hcoeff : max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ * ‖yw.2‖ ^ 2 ≤
        (max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1) * ang yw.2 ^ 2 := by
      have hA : 0 ≤ max (Real.log (Ms + 1)) 0 + |Real.log Mmax| := by positivity
      have hB : 0 ≤ (2 * temp)⁻¹ := by positivity
      nlinarith
    have hstep1 : f s yw * Real.log (f s yw / Meq yw.2) ≤
        (Ms * (max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1)) *
          ang yw.2 ^ (-(p - 2)) := by
      calc f s yw * Real.log (f s yw / Meq yw.2)
          ≤ f s yw * ((max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1) * ang yw.2 ^ 2) :=
            le_trans hlog_le (mul_le_mul_of_nonneg_left hcoeff hf0)
        _ ≤ (Ms * ang yw.2 ^ (-p)) *
              ((max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1) * ang yw.2 ^ 2) :=
            mul_le_mul_of_nonneg_right hf_le (by positivity)
        _ = (Ms * (max (Real.log (Ms + 1)) 0 + |Real.log Mmax| + (2 * temp)⁻¹ + 1)) *
              (ang yw.2 ^ 2 * ang yw.2 ^ (-p)) := by ring
        _ = _ := by rw [hang2]
    dsimp [rDens]; linarith
  -- Pointwise lower bound on `rDens`: `F yw * (lam / 2 + ‖v‖² / (4 * temp)) ≤ rDens yw`
  have hpt : ∀ yw : Torus1 × Vec3,
      F yw * (lam / 2 + ‖yw.2‖ ^ 2 / (4 * temp)) ≤ rDens yw := by
    intro yw
    by_cases hgt : sqrtMaxw m0 temp lam yw.2 < f s yw
    · have hF_eq : F yw = f s yw - sqrtMaxw m0 temp lam yw.2 := max_eq_left (sub_nonneg.mpr hgt.le)
      have hF_nn : 0 ≤ F yw := by dsimp [F]; exact le_max_right _ _
      have hF_le : F yw ≤ f s yw := by rw [hF_eq]; linarith [show 0 ≤ sqrtMaxw m0 temp lam yw.2 by unfold sqrtMaxw; positivity]
      have hfpos : 0 < f s yw := lt_of_le_of_lt (by unfold sqrtMaxw; positivity) hgt
      have hGpos : 0 < sqrtMaxw m0 temp lam yw.2 := by
        unfold sqrtMaxw; exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hMeq_pos yw.2))
      have hlog_ge : lam / 2 + 1 + ‖yw.2‖ ^ 2 / (4 * temp) ≤ Real.log (f s yw / Meq yw.2) := by
        have h1 : Real.log (sqrtMaxw m0 temp lam yw.2 / Meq yw.2) ≤ Real.log (f s yw / Meq yw.2) :=
          Real.log_le_log (div_pos hGpos (hMeq_pos yw.2)) (div_le_div_of_nonneg_right hgt.le (hMeq_pos yw.2).le)
        have h2 : Real.log (sqrtMaxw m0 temp lam yw.2 / Meq yw.2) =
            lam - (1 / 2 : ℝ) * Real.log Mmax + ‖yw.2‖ ^ 2 / (4 * temp) := by
          rw [Real.log_div hGpos.ne' (hMeq_pos yw.2).ne']
          unfold sqrtMaxw
          rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (hMeq_pos yw.2)).ne',
              Real.log_exp, Real.log_sqrt (hMeq_pos yw.2).le]
          have hlogM : Real.log (Meq yw.2) = Real.log Mmax - ‖yw.2‖ ^ 2 / (2 * temp) := by
            unfold Meq maxwellian Mmax; simp only [sub_zero]
            rw [Real.log_mul hMmax_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
          rw [hlogM]; ring
        have h3 : (1 / 2 : ℝ) * Real.log Mmax ≤ (1 / 2 : ℝ) * |Real.log Mmax| := by
          linarith [le_abs_self (Real.log Mmax)]
        linarith
      have hMeq0 : 0 ≤ Meq yw.2 := (hMeq_pos yw.2).le
      have hfac_nn : 0 ≤ lam / 2 + ‖yw.2‖ ^ 2 / (4 * temp) := by positivity
      calc F yw * (lam / 2 + ‖yw.2‖ ^ 2 / (4 * temp))
          ≤ f s yw * (lam / 2 + ‖yw.2‖ ^ 2 / (4 * temp)) := mul_le_mul_of_nonneg_right hF_le hfac_nn
        _ ≤ f s yw * (Real.log (f s yw / Meq yw.2) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hfpos.le
        _ ≤ rDens yw := by dsimp [rDens]; linarith
    · have hF0 : F yw = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt))
      rw [hF0, zero_mul]
      exact hr_nn yw
  -- Deduce `L¹` and `⟨v⟩`-weighted bounds
  have hF_nn : ∀ yw, 0 ≤ F yw := fun yw => le_max_right _ _
  have hF_int : Integrable F volume := by
    refine (hr_int.const_mul (2 / lam)).mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (hF_nn yw)]
    have h1 := hpt yw
    have h2 : F yw * (lam / 2) ≤ rDens yw := by
      have : 0 ≤ F yw * (‖yw.2‖ ^ 2 / (4 * temp)) := by have := hF_nn yw; positivity
      linarith
    have h3 : (2 / lam) * (F yw * (lam / 2)) ≤ (2 / lam) * rDens yw :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 / lam) * (F yw * (lam / 2)) = F yw := by field_simp
    linarith
  have hF_L1 : (∫ yw : Torus1 × Vec3, F yw) ≤ 2 * (H0 + 1) / lam := by
    have hle : (∫ yw : Torus1 × Vec3, F yw) ≤ ∫ yw : Torus1 × Vec3, (2 / lam) * rDens yw := by
      refine integral_mono hF_int (hr_int.const_mul (2 / lam)) fun yw => ?_
      have h1 := hpt yw
      have h2 : F yw * (lam / 2) ≤ rDens yw := by
        have : 0 ≤ F yw * (‖yw.2‖ ^ 2 / (4 * temp)) := by have := hF_nn yw; positivity
        linarith
      have h3 : (2 / lam) * (F yw * (lam / 2)) ≤ (2 / lam) * rDens yw :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (2 / lam) * (F yw * (lam / 2)) = F yw := by field_simp
      linarith
    rw [integral_const_mul] at hle
    have : (2 / lam) * relEntropy1D (f s) Meq ≤ 2 * (H0 + 1) / lam := by
      rw [show (2 / lam) * relEntropy1D (f s) Meq = 2 * relEntropy1D (f s) Meq / lam by ring]
      exact div_le_div_of_nonneg_right (by linarith) hlam_pos.le
    exact le_trans hle this
  -- `Real.sqrt lam * ang v ≤ (1 + max temp 2) * (lam / 2 + ‖v‖² / (4 * temp))`
  have hang_ineq : ∀ v : Vec3,
      Real.sqrt lam * ang v ≤ (1 + max temp 2) * (lam / 2 + ‖v‖ ^ 2 / (4 * temp)) := by
    intro v
    have hang_le : ang v ≤ 1 + ‖v‖ := by
      unfold ang angR
      have hsq : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
      calc Real.sqrt (1 + ‖v‖ ^ 2) ≤ Real.sqrt ((1 + ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + ‖v‖ := Real.sqrt_sq (by positivity)
    have hrt_le : Real.sqrt lam ≤ lam / 2 := by
      have h1 : Real.sqrt lam ^ 2 ≤ (lam / 2) ^ 2 := by
        rw [Real.sq_sqrt hlam_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg lam]
    have hamgm : Real.sqrt lam * ‖v‖ ≤ (lam / 2) * temp + ‖v‖ ^ 2 / (2 * temp) := by
      have hsq : 0 ≤ (Real.sqrt (lam * temp) - ‖v‖ / Real.sqrt temp) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (lam * temp) * (‖v‖ / Real.sqrt temp) = Real.sqrt lam * ‖v‖ := by
        rw [Real.sqrt_mul hlam_pos.le]
        have hst : Real.sqrt temp ≠ 0 := (Real.sqrt_pos.mpr htemp).ne'
        field_simp
      have hsq1 : Real.sqrt (lam * temp) ^ 2 = lam * temp := Real.sq_sqrt (by positivity)
      have hsq2 : (‖v‖ / Real.sqrt temp) ^ 2 = ‖v‖ ^ 2 / temp := by
        rw [div_pow, Real.sq_sqrt htemp.le]
      have hdiv : ‖v‖ ^ 2 / (2 * temp) = (‖v‖ ^ 2 / temp) / 2 := by ring
      nlinarith
    have hmax1 : temp ≤ max temp 2 := le_max_left _ _
    have hmax2 : 2 ≤ max temp 2 := le_max_right _ _
    have hpart2 : (lam / 2) * temp + ‖v‖ ^ 2 / (2 * temp) ≤
        max temp 2 * (lam / 2 + ‖v‖ ^ 2 / (4 * temp)) := by
      have h1 : (lam / 2) * temp ≤ max temp 2 * (lam / 2) := by nlinarith
      have h2 : ‖v‖ ^ 2 / (2 * temp) = 2 * (‖v‖ ^ 2 / (4 * temp)) := by ring
      have h3 : 2 * (‖v‖ ^ 2 / (4 * temp)) ≤ max temp 2 * (‖v‖ ^ 2 / (4 * temp)) := by
        exact mul_le_mul_of_nonneg_right hmax2 (by positivity)
      linarith
    have hpart1 : Real.sqrt lam ≤ lam / 2 + ‖v‖ ^ 2 / (4 * temp) := by
      have : 0 ≤ ‖v‖ ^ 2 / (4 * temp) := by positivity
      linarith
    calc Real.sqrt lam * ang v
        ≤ Real.sqrt lam * (1 + ‖v‖) := mul_le_mul_of_nonneg_left hang_le (Real.sqrt_nonneg _)
      _ = Real.sqrt lam + Real.sqrt lam * ‖v‖ := by ring
      _ ≤ (lam / 2 + ‖v‖ ^ 2 / (4 * temp)) + max temp 2 * (lam / 2 + ‖v‖ ^ 2 / (4 * temp)) := by
          linarith
      _ = (1 + max temp 2) * (lam / 2 + ‖v‖ ^ 2 / (4 * temp)) := by ring
  set C1 : ℝ := (1 + max temp 2) / Real.sqrt lam
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hangF_pt : ∀ yw : Torus1 × Vec3, ang yw.2 * F yw ≤ C1 * rDens yw := by
    intro yw
    have h1 := mul_le_mul_of_nonneg_right (hang_ineq yw.2) (hF_nn yw)
    have h2 := mul_le_mul_of_nonneg_left (hpt yw) (show 0 ≤ 1 + max temp 2 by positivity)
    have h3 : Real.sqrt lam * (ang yw.2 * F yw) ≤ (1 + max temp 2) * rDens yw := by linarith
    have h4 := div_le_div_of_nonneg_right h3 (Real.sqrt_pos.mpr hlam_pos).le
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hlam_pos).ne'] at h4
    rwa [mul_div_right_comm] at h4
  have hangF_int : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F yw) volume := by
    refine (hr_int.const_mul C1).mono'
      ((by unfold ang angR; fun_prop : Measurable fun yw : Torus1 × Vec3 => ang yw.2).mul hF_meas).aestronglyMeasurable
      (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ang_pos yw.2).le (hF_nn yw))]
    exact hangF_pt yw
  have hangF_bd : (∫ yw : Torus1 × Vec3, ang yw.2 * F yw) ≤ (1 + max temp 2) * (H0 + 1) / Real.sqrt lam := by
    have hle := integral_mono hangF_int (hr_int.const_mul C1) hangF_pt
    rw [integral_const_mul] at hle
    have h2 : C1 * relEntropy1D (f s) Meq ≤ (1 + max temp 2) * (H0 + 1) / Real.sqrt lam := by
      dsimp [C1]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (Real.sqrt_pos.mpr hlam_pos).le
    exact le_trans hle h2
  exact ⟨hF_int, hangF_int, hF_L1, hangF_bd⟩

/-! ### 5. Measurability, Tonelli slice helpers, and energy conservation -/

lemma measurable_curry_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {g : α → β → γ} (hg : Measurable (Function.uncurry g)) (a : α) : Measurable (g a) :=
  hg.comp (measurable_const.prodMk measurable_id)

lemma measurable_slice_vel {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (s : ℝ) (x : Torus1) :
    Measurable (fun w : Vec3 => f s (x, w)) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma measurable_ang : Measurable ang := by
  unfold ang angR; fun_prop

lemma measurable_shift1D : Measurable (fun q : ℝ × (Torus1 × Vec3) => shift1D q.1 q.2) := by
  unfold shift1D
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
  exact (measurable_fst.comp measurable_snd).add
    (QuotientAddGroup.continuous_mk.measurable.comp
      (measurable_fst.mul ((EuclideanSpace.proj 0).continuous.measurable.comp
        (measurable_snd.comp measurable_snd))))

lemma measurable_shift1D_x (xv : Torus1 × Vec3) : Measurable (fun s : ℝ => (shift1D s xv).1) :=
  (measurable_fst.comp measurable_shift1D).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `nu` evaluated along a measurable planar function `g : ℝ → 𝕋 × ℝ³ → ℝ`. -/
lemma measurable_nu_planar {g : ℝ → Torus1 × Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Torus1 × Vec3 => nu (fun w => g q.1 (q.2.1, w)) q.2.2) := by
  unfold nu
  have hm : Measurable (fun p : (ℝ × Torus1 × Vec3) × Vec3 =>
      ‖p.1.2.2 - p.2‖ * g p.1.1 (p.1.2.1, p.2)) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).norm.mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `Qplus` evaluated along two measurable planar functions. -/
lemma measurable_Qplus_planar {g h : ℝ → Torus1 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Torus1 × Vec3 =>
      Qplus (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold Qplus
  let v_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
      ‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p)))) :=
    (hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

/-- Measurability of `QplusENN` evaluated along two measurable planar functions. -/
lemma measurable_QplusENN_planar {g h : ℝ → Torus1 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Torus1 × Vec3 =>
      QplusENN (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold QplusENN
  let v_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal (‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p))))) :=
    ENNReal.measurable_ofReal.comp ((hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost)))))
  exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)

/-- Space-time Tonelli helper: if a measurable predicate `P : ℝ × (Torus1 × Vec3) → Prop` holds
for a.e. `xv` at every `s ∈ Icc a t`, then for a.e. `xv`, `P (s, xv)` holds for a.e. `s ∈ Icc a t`. -/
lemma ae_time_of_forall_ae_space {a t : ℝ} (P : ℝ × (Torus1 × Vec3) → Prop)
    (hmeas : MeasurableSet {p : ℝ × (Torus1 × Vec3) | P p})
    (h : ∀ s ∈ Icc a t, ∀ᵐ xv : Torus1 × Vec3 ∂volume, P (s, xv)) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), P (s, xv) := by
  let μI : Measure ℝ := volume.restrict (Icc a t)
  let S : Set (ℝ × (Torus1 × Vec3)) := {p | ¬ P p}
  have hS : MeasurableSet S := hmeas.compl
  let indS : ℝ × (Torus1 × Vec3) → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_meas : Measurable indS := measurable_const.indicator hS
  have hprod_zero : ∫⁻ p : ℝ × (Torus1 × Vec3), indS p ∂(μI.prod volume) = 0 := by
    rw [MeasureTheory.lintegral_prod indS hind_meas.aemeasurable]
    rw [lintegral_eq_zero_iff (hind_meas.lintegral_prod_right' (ν := volume))]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change ∫⁻ xv : Torus1 × Vec3, indS (s, xv) = 0
    have hm_s : Measurable (fun xv : Torus1 × Vec3 => indS (s, xv)) :=
      hind_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_eq_zero_iff hm_s]
    filter_upwards [h s hs] with xv hxv
    have hnot : (s, xv) ∉ S := fun hbad => hbad hxv
    simp [indS, Set.indicator_of_notMem hnot]
  have hswap : ∫⁻ xv : Torus1 × Vec3, ∫⁻ s : ℝ, indS (s, xv) ∂μI = 0 := by
    rw [← MeasureTheory.lintegral_prod_symm indS hind_meas.aemeasurable]
    exact hprod_zero
  have hm_out : Measurable (fun xv : Torus1 × Vec3 => ∫⁻ s : ℝ, indS (s, xv) ∂μI) :=
    (hind_meas.comp measurable_swap).lintegral_prod_right' (ν := μI)
  have hae_int : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∫⁻ s : ℝ, indS (s, xv) ∂μI = 0 := by
    have h0 := (lintegral_eq_zero_iff hm_out).mp hswap
    filter_upwards [h0] with xv hxv
    exact hxv
  filter_upwards [hae_int] with xv hxv
  rw [ae_iff]
  have hSx : MeasurableSet {s : ℝ | ¬ P (s, xv)} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have hvol : μI {s : ℝ | ¬ P (s, xv)} = ∫⁻ s : ℝ, indS (s, xv) ∂μI := by
    rw [← lintegral_indicator_one hSx]
    refine lintegral_congr fun s => ?_
    by_cases hs : P (s, xv)
    · have h1 : s ∉ {s : ℝ | ¬ P (s, xv)} := fun hb => hb hs
      have h2 : (s, xv) ∉ S := fun hb => hb hs
      simp [indS, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : s ∈ {s : ℝ | ¬ P (s, xv)} := hs
      have h2 : (s, xv) ∈ S := hs
      simp [indS, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  exact hvol.trans hxv

/-- Conservation of `∫ ⟨v⟩² f(s) = m₀ (1 + 3 temp)` along a mild planar solution with `u = 0`. -/
lemma integrable_ang_sq_mul_sol
    (hZ4 : ZhuGainLossZ4)
    {p m0 temp : ℝ} (hp : 6 < p) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun yw : Torus1 × Vec3 => ang yw.2 ^ 2 * f s yw) volume ∧
    (∫ yw : Torus1 × Vec3, ang yw.2 ^ 2 * f s yw) = m0 * (1 + 3 * temp) := by
  obtain ⟨hH_cons, _⟩ := lem_H hZ4 hsol hdat
  obtain ⟨Ms, hMs_nn, hMs⟩ := hsol.bounded_on_Icc s hs
  have hf_ae : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ang yw.2 ^ p * f s yw ≤ Ms := by
    filter_upwards [ae_le_essSup (f := fun yw : Torus1 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f s yw|)) (μ := volume)]
      with yw hyw
    rw [abs_of_nonneg (hsol.nonneg s hs yw)] at hyw
    exact (ENNReal.ofReal_le_ofReal_iff hMs_nn).mp (le_trans hyw (hMs s ⟨hs, le_rfl⟩))
  have hdom : Integrable (fun yw : Torus1 × Vec3 => Ms * ang yw.2 ^ (-(p - 2))) volume := by
    rw [Measure.volume_eq_prod]
    have h1 := (integrable_const (1 : ℝ) : Integrable (fun _ : Torus1 => (1 : ℝ)) volume).mul_prod
      (integrable_ang_rpow_neg (by linarith : 3 < p - 2))
    simpa using h1.const_mul Ms
  have hfs_meas : Measurable (f s) := hsol.meas.comp (measurable_const.prodMk measurable_id)
  have h_int : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 ^ 2 * f s yw) volume := by
    refine hdom.mono' (((measurable_ang.comp measurable_snd).pow_const 2).mul hfs_meas).aestronglyMeasurable ?_
    filter_upwards [hf_ae] with yw hyw
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hsol.nonneg s hs yw))]
    have hf_le : f s yw ≤ Ms * ang yw.2 ^ (-p) := by
      have hpos : 0 < ang yw.2 ^ p := Real.rpow_pos_of_pos (ang_pos yw.2) p
      rw [Real.rpow_neg (ang_pos yw.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hyw
    have hang2 : ang yw.2 ^ 2 * ang yw.2 ^ (-p) = ang yw.2 ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang yw.2) 2, ← Real.rpow_add (ang_pos yw.2)]; ring_nf
    calc ang yw.2 ^ 2 * f s yw ≤ ang yw.2 ^ 2 * (Ms * ang yw.2 ^ (-p)) :=
          mul_le_mul_of_nonneg_left hf_le (sq_nonneg _)
      _ = Ms * (ang yw.2 ^ 2 * ang yw.2 ^ (-p)) := by ring
      _ = Ms * ang yw.2 ^ (-(p - 2)) := by rw [hang2]
  have h_f_int : Integrable (f s) volume :=
    h_int.mono' hfs_meas.aestronglyMeasurable (Eventually.of_forall fun yw => by
      rw [Real.norm_of_nonneg (hsol.nonneg s hs yw)]
      have : 1 ≤ ang yw.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖yw.2‖]
      nlinarith [hsol.nonneg s hs yw])
  have h_e_int : Integrable (fun yw : Torus1 × Vec3 => ‖yw.2‖ ^ 2 * f s yw) volume :=
    h_int.mono' ((measurable_snd.norm.pow_const 2).mul hfs_meas).aestronglyMeasurable
      (Eventually.of_forall fun yw => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hsol.nonneg s hs yw))]
        have : ‖yw.2‖ ^ 2 ≤ ang yw.2 ^ 2 := by rw [ang_sq]; linarith
        nlinarith [hsol.nonneg s hs yw])
  refine ⟨h_int, ?_⟩
  have hsplit : (fun yw : Torus1 × Vec3 => ang yw.2 ^ 2 * f s yw) =
      fun yw => f s yw + ‖yw.2‖ ^ 2 * f s yw := by ext yw; rw [ang_sq]; ring
  rw [hsplit, integral_add h_f_int h_e_int]
  obtain ⟨hm, _, he, _⟩ := hH_cons s hs
  change mass1D (f s) + energy1D (f s) = m0 * (1 + 3 * temp)
  rw [hm, he]; simp; ring

set_option maxHeartbeats 400000 in
/-- Along a.e. characteristic `xv`, for a.e. `s ∈ Icc a t`, the slice `w ↦ f s ((shift1D s xv).1, w)`
has `weightedSupENNVel p ≤ ENNReal.ofReal mbar` and `ang xv.2 ^ p * f s (shift1D s xv) ≤ mbar`. -/
lemma ae_char_slice_mbar {p a t mbar : ℝ} (_hp : 6 < p) (ha : 0 ≤ a) (_hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hbd : ∀ s ∈ Icc a t, weightedSupENN1D p (f s) ≤ ENNReal.ofReal mbar) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      (∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        ang xv.2 ^ p * f s (shift1D s xv) ≤ mbar) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        weightedSupENNVel p (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal mbar) := by
  have h1 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      ang xv.2 ^ p * f s (shift1D s xv) ≤ mbar := by
    refine ae_time_of_forall_ae_space
      (fun q : ℝ × (Torus1 × Vec3) => ang q.2.2 ^ p * f q.1 (shift1D q.1 q.2) ≤ mbar) ?_ ?_
    · have hm : Measurable (fun q : ℝ × (Torus1 × Vec3) =>
          ang q.2.2 ^ p * f q.1 (shift1D q.1 q.2)) :=
        ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const p).mul
          (hsol.meas.comp (measurable_fst.prodMk measurable_shift1D))
      exact measurableSet_le hm measurable_const
    · intro s hs
      have hs0 : 0 ≤ s := le_trans ha hs.1
      have hfs_ae : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ang yw.2 ^ p * f s yw ≤ mbar := by
        filter_upwards [ae_le_essSup (f := fun yw : Torus1 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f s yw|)) (μ := volume)]
          with yw hyw
        rw [abs_of_nonneg (hsol.nonneg s hs0 yw)] at hyw
        exact (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hyw (hbd s hs))
      filter_upwards [(shift1D_measurePreserving s).quasiMeasurePreserving.ae hfs_ae] with xv hxv
      simpa [shift1D] using hxv
  have h2 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal mbar := by
    let Sbad : Set ((ℝ × (Torus1 × Vec3)) × Vec3) :=
      {r | mbar < ang r.2 ^ p * |f r.1.1 ((shift1D r.1.1 r.1.2).1, r.2)|}
    have hS_meas : MeasurableSet Sbad := by
      have hm : Measurable (fun r : (ℝ × (Torus1 × Vec3)) × Vec3 =>
          ang r.2 ^ p * |f r.1.1 ((shift1D r.1.1 r.1.2).1, r.2)|) :=
        ((measurable_ang.comp measurable_snd).pow_const p).mul
          (continuous_abs.measurable.comp (hsol.meas.comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_fst.comp (measurable_shift1D.comp measurable_fst)).prodMk measurable_snd))))
      exact measurableSet_lt measurable_const hm
    let badVol : ℝ × (Torus1 × Vec3) → ℝ≥0∞ := fun q =>
      ∫⁻ w : Vec3, Sbad.indicator (fun _ => (1 : ℝ≥0∞)) (q, w)
    have hbad_meas : Measurable badVol :=
      (measurable_const.indicator hS_meas).lintegral_prod_right' (ν := volume)
    have hiff : ∀ q : ℝ × (Torus1 × Vec3),
        weightedSupENNVel p (fun w => f q.1 ((shift1D q.1 q.2).1, w)) ≤ ENNReal.ofReal mbar ↔
        badVol q = 0 := by
      intro q
      let Sx : Set Vec3 := {w : Vec3 | mbar < ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|}
      have hSx_m : MeasurableSet Sx :=
        measurableSet_lt measurable_const
          ((measurable_ang.pow_const p).mul
            (continuous_abs.measurable.comp (measurable_slice_vel hsol.meas q.1 (shift1D q.1 q.2).1)))
      have hvol_eq : (volume : Measure Vec3) Sx = badVol q := by
        rw [← lintegral_indicator_one hSx_m]
        refine lintegral_congr fun w => ?_
        by_cases hw : mbar < ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|
        · simp only [Set.indicator, Sx, Sbad, Set.mem_ofPred_eq, hw, ite_true]; rfl
        · simp only [Set.indicator, Sx, Sbad, Set.mem_ofPred_eq, hw, ite_false]
      rw [← hvol_eq]
      constructor
      · intro hle
        have hae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)| ≤ mbar := by
          filter_upwards [ae_le_essSup (f := fun w : Vec3 =>
              ENNReal.ofReal (ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|)) (μ := volume)] with w hw
          exact (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hw hle)
        rw [ae_iff] at hae
        have heq : Sx = {w : Vec3 | ¬ ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)| ≤ mbar} := by
          ext w; simp [Sx, not_le]
        rwa [heq]
      · intro hzero
        refine essSup_le_of_ae_le _ ?_
        change ∀ᵐ w : Vec3 ∂volume, ENNReal.ofReal (ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|) ≤
          ENNReal.ofReal mbar
        rw [ae_iff]
        have hsub : {w : Vec3 | ¬ ENNReal.ofReal (ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|) ≤
            ENNReal.ofReal mbar} ⊆ Sx := by
          intro w hw
          simp only [Set.mem_ofPred_eq, not_le] at hw
          change mbar < ang w ^ p * |f q.1 ((shift1D q.1 q.2).1, w)|
          by_contra hle
          exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hle)) hw
        exact measure_mono_null hsub hzero
    have hae_bad : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        badVol (s, xv) = 0 := by
      refine ae_time_of_forall_ae_space (fun q => badVol q = 0)
        (measurableSet_eq_fun hbad_meas measurable_const) ?_
      intro s hs
      have hslice : ∀ᵐ y : Torus1 ∂volume,
          weightedSupENNVel p (fun w => f s (y, w)) ≤ ENNReal.ofReal mbar :=
        ae_slice_weightedSupENNVel_le (hbd s hs)
      have hprod : ∀ᵐ yw : Torus1 × Vec3 ∂volume,
          weightedSupENNVel p (fun w => f s (yw.1, w)) ≤ ENNReal.ofReal mbar := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_fst.ae hslice
      filter_upwards [(shift1D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
      exact (hiff (s, xv)).mp hxv
    filter_upwards [hae_bad] with xv hxv
    filter_upwards [hxv] with s hs
    exact (hiff (s, xv)).mpr hs
  exact h1.and h2

/-- A.e. `Qplus` splitting along characteristics on `Icc a t`. -/
lemma ae_char_Qplus_split {p m0 temp lam a t mbar : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (ha : 0 ≤ a) (_hat : a ≤ t)
    (_hmbar : 0 ≤ mbar) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hbd : ∀ s ∈ Icc a t, weightedSupENN1D p (f s) ≤ ENNReal.ofReal mbar) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      Qplus (fun w => f s ((shift1D s xv).1, w)) (fun w => f s ((shift1D s xv).1, w)) xv.2 ≤
        Qplus (sqrtMaxw m0 temp lam) (sqrtMaxw m0 temp lam) xv.2 +
        2 * (QplusENN (fun w => max (f s ((shift1D s xv).1, w) - sqrtMaxw m0 temp lam w) 0)
              (sqrtMaxw m0 temp lam) xv.2).toReal +
        Qplus (fun w => max (f s ((shift1D s xv).1, w) - sqrtMaxw m0 temp lam w) 0)
              (fun w => max (f s ((shift1D s xv).1, w) - sqrtMaxw m0 temp lam w) 0) xv.2 := by
  let G : Vec3 → ℝ := sqrtMaxw m0 temp lam
  let F : ℝ → Torus1 × Vec3 → ℝ := fun s yw => max (f s yw - G yw.2) 0
  let Gp : ℝ → Torus1 × Vec3 → ℝ := fun _ yw => G yw.2
  have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
  have hG_nn : ∀ v, 0 ≤ G v := fun v => by unfold G sqrtMaxw; positivity
  have hG_bd : weightedSupENNVel p G < ⊤ := (sqrtMaxw_Qplus_and_bound hp hm0 htemp).2.1
  have hF_meas : Measurable (Function.uncurry F) :=
    (hsol.meas.sub (hG_meas.comp (measurable_snd.comp measurable_snd))).max measurable_const
  have hGp_meas : Measurable (Function.uncurry Gp) := hG_meas.comp (measurable_snd.comp measurable_snd)
  let lhs : ℝ × Torus1 × Vec3 → ℝ := fun q =>
    Qplus (fun w => f q.1 (q.2.1, w)) (fun w => f q.1 (q.2.1, w)) q.2.2
  let rhs : ℝ × Torus1 × Vec3 → ℝ := fun q =>
    Qplus (fun w => Gp q.1 (q.2.1, w)) (fun w => Gp q.1 (q.2.1, w)) q.2.2 +
    2 * (QplusENN (fun w => F q.1 (q.2.1, w)) (fun w => Gp q.1 (q.2.1, w)) q.2.2).toReal +
    Qplus (fun w => F q.1 (q.2.1, w)) (fun w => F q.1 (q.2.1, w)) q.2.2
  have hlhs_m : Measurable lhs := measurable_Qplus_planar hsol.meas hsol.meas
  have hrhs_m : Measurable rhs :=
    ((measurable_Qplus_planar hGp_meas hGp_meas).add
      (measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_QplusENN_planar hF_meas hGp_meas)))).add
      (measurable_Qplus_planar hF_meas hF_meas)
  refine ae_time_of_forall_ae_space
    (fun q : ℝ × (Torus1 × Vec3) => lhs (q.1, shift1D q.1 q.2) ≤ rhs (q.1, shift1D q.1 q.2)) ?_ ?_
  · exact measurableSet_le
      (hlhs_m.comp (measurable_fst.prodMk measurable_shift1D))
      (hrhs_m.comp (measurable_fst.prodMk measurable_shift1D))
  · intro s hs
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_meas : Measurable (f s) := hsol.meas.comp (measurable_const.prodMk measurable_id)
    have hFs_meas : Measurable (F s) := hF_meas.comp (measurable_const.prodMk measurable_id)
    let S : Set (Torus1 × Vec3) := {yw | ¬ (lhs (s, yw) ≤ rhs (s, yw))}
    have hS_m : MeasurableSet S :=
      (measurableSet_le (hlhs_m.comp (measurable_const.prodMk measurable_id))
        (hrhs_m.comp (measurable_const.prodMk measurable_id))).compl
    have hprod : ∀ᵐ yw : Torus1 × Vec3 ∂volume, lhs (s, yw) ≤ rhs (s, yw) := by
      rw [ae_iff]
      let indS : Torus1 × Vec3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
      have hind_m : Measurable indS := measurable_const.indicator hS_m
      have hvol : (volume : Measure (Torus1 × Vec3)) S = ∫⁻ yw : Torus1 × Vec3, indS yw :=
        (lintegral_indicator_one hS_m).symm
      change (volume : Measure (Torus1 × Vec3)) S = 0
      rw [hvol, Measure.volume_eq_prod, MeasureTheory.lintegral_prod indS hind_m.aemeasurable,
          lintegral_eq_zero_iff (hind_m.lintegral_prod_right' (ν := volume))]
      filter_upwards [ae_slice_weightedSupENNVel_le (hbd s hs)] with y hy
      have hfy_bd : weightedSupENNVel p (fun w => f s (y, w)) < ⊤ :=
        lt_of_le_of_lt hy ENNReal.ofReal_lt_top
      have hFy_bd : weightedSupENNVel p (fun w => F s (y, w)) < ⊤ := by
        refine lt_of_le_of_lt (essSup_mono_ae (Eventually.of_forall fun w => ?_)) hfy_bd
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hsol.nonneg s hs0 (y, w))]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 (y, w)))
          (Real.rpow_nonneg (ang_pos w).le p)
      have hsplit := Qplus_le_split_ae hp
        (hfs_meas.comp (measurable_const.prodMk measurable_id)) hG_meas
        (hFs_meas.comp (measurable_const.prodMk measurable_id))
        (fun w => hsol.nonneg s hs0 (y, w)) hG_nn (fun w => le_max_right _ _)
        (fun w => by dsimp [F]; linarith [le_max_left (f s (y, w) - G w) (0 : ℝ)])
        hfy_bd hG_bd hFy_bd
      change ∫⁻ v : Vec3, indS (y, v) = 0
      have hm_y : Measurable (fun v : Vec3 => indS (y, v)) :=
        hind_m.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_eq_zero_iff hm_y]
      filter_upwards [hsplit] with v hv
      have hnot : (y, v) ∉ S := fun hb => hb hv
      simp [indS, Set.indicator_of_notMem hnot]
    filter_upwards [(shift1D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
    exact hxv

/-- Measurability of `s ↦ ν_f(s, x + s v₁, v)` along a fixed characteristic `xv`. -/
lemma measurable_nu_along_char {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (xv : Torus1 × Vec3) :
    Measurable (fun s : ℝ => nu (fun w => f s ((shift1D s xv).1, w)) xv.2) := by
  unfold nu
  have hm : Measurable (fun p : ℝ × Vec3 => ‖xv.2 - p.2‖ * f p.1 ((shift1D p.1 xv).1, p.2)) :=
    ((measurable_const (a := xv.2)).sub measurable_snd).norm.mul
      (hf.comp (measurable_fst.prodMk (((measurable_shift1D_x xv).comp measurable_fst).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Helper: `IntervalIntegrable` for `N(s) = ν_f` and `N(s) * y(s)` along a characteristic. -/
lemma char_nu_intervalIntegrable {p a t mbar : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) {xv : Torus1 × Vec3}
    (hy_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), ang xv.2 ^ p * f s (shift1D s xv) ≤ mbar)
    (hslice_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal mbar) :
    IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2) volume a t ∧
    IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift1D s xv))) volume a t := by
  have hm_sh : Measurable (fun s : ℝ => shift1D s xv) :=
    measurable_shift1D.comp (measurable_id.prodMk (measurable_const (a := xv)))
  have hN_meas : Measurable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2) :=
    measurable_nu_along_char hsol.meas xv
  have hy_meas : Measurable (fun s => ang xv.2 ^ p * f s (shift1D s xv)) :=
    measurable_const.mul (hsol.meas.comp (measurable_id.prodMk hm_sh))
  have hdom_w : Integrable (fun w : Vec3 => (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul _
  have hCN_ex : ∃ CN : ℝ, 0 ≤ CN ∧
      ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        0 ≤ nu (fun w => f s ((shift1D s xv).1, w)) xv.2 ∧
        nu (fun w => f s ((shift1D s xv).1, w)) xv.2 ≤ CN := by
    refine ⟨|∫ w : Vec3, (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))|, abs_nonneg _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae] with s hs hsm
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_meas : Measurable (fun w => f s ((shift1D s xv).1, w)) :=
      measurable_slice_vel hsol.meas s (shift1D s xv).1
    have hpt_ae : ∀ᵐ w : Vec3 ∂volume,
        ‖xv.2 - w‖ * f s ((shift1D s xv).1, w) ≤ (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift1D s xv).1, w)|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
      have h1 : ang w ^ p * f s ((shift1D s xv).1, w) ≤ mbar :=
        (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hw hsm)
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      have hfw : f s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
        rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
      calc ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)
          ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
            mul_le_mul (norm_sub_le_two_ang_mul xv.2 w) hfw (hsol.nonneg s hs0 _)
              (by have := ang_pos xv.2; have := ang_pos w; positivity)
        _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
        _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
    have hint_w : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)) volume := by
      refine hdom_w.mono' (((measurable_const (a := xv.2)).sub measurable_id).norm.mul hfs_meas).aestronglyMeasurable ?_
      filter_upwards [hpt_ae] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))]; exact hw
    exact ⟨integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _),
      le_trans (integral_mono_ae hint_w hdom_w hpt_ae) (le_abs_self _)⟩
  obtain ⟨CN, hCN_nn, hN_ae_bd⟩ := hCN_ex
  have hN_int : IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := CN) (hs := measure_Icc_lt_top.ne)).mono'
      hN_meas.aestronglyMeasurable ?_
    filter_upwards [hN_ae_bd] with s ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]; exact hle
  have hNy_int : IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift1D s xv))) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := CN * mbar) (hs := measure_Icc_lt_top.ne)).mono'
      (hN_meas.mul hy_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hN_ae_bd, hy_ae] with s hs ⟨hN0, hNle⟩ hyle
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hy0 : 0 ≤ ang xv.2 ^ p * f s (shift1D s xv) :=
      mul_nonneg (Real.rpow_nonneg (ang_pos xv.2).le p) (hsol.nonneg s hs0 _)
    rw [Real.norm_of_nonneg (mul_nonneg hN0 hy0)]
    exact mul_le_mul hNle hyle hy0 hCN_nn
  exact ⟨hN_int, hNy_int⟩

/-- Shared `IntervalIntegrable` facts along a characteristic `xv` whose slices satisfy
`weightedSupENNVel p ≤ ENNReal.ofReal mbar` for a.e. `s ∈ Icc a t`. -/
lemma char_intervalIntegrable_of_mbar {p a t mbar : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) {xv : Torus1 × Vec3}
    (hmild : ∀ s ≥ 0, IntervalIntegrable (fun τ => Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2) volume 0 s ∧
      f s (shift1D s xv) = f 0 xv + ∫ τ in (0 : ℝ)..s, Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2)
    (hy_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), ang xv.2 ^ p * f s (shift1D s xv) ≤ mbar)
    (hslice_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal mbar) :
    IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2) volume a t ∧
    IntervalIntegrable (fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift1D s xv))) volume a t ∧
    IntervalIntegrable (fun s => ang xv.2 ^ p * Qplus (fun w => f s ((shift1D s xv).1, w))
      (fun w => f s ((shift1D s xv).1, w)) xv.2) volume a t ∧
    (∀ s ∈ Icc a t, ang xv.2 ^ p * f s (shift1D s xv) =
      ang xv.2 ^ p * f a (shift1D a xv) +
      ∫ τ in a..s, (ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
        (fun w => f τ ((shift1D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv)))) := by
  have ht0 : 0 ≤ t := le_trans ha hat
  obtain ⟨hN_int, hNy_int⟩ := char_nu_intervalIntegrable hp ha hat hmbar hsol hy_ae hslice_ae
  have hQ_0t : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2) volume 0 t :=
    (hmild t ht0).1
  have hQ_at : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2) volume a t :=
    hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le hat]; exact Icc_subset_Icc_left ha)
  have hPNy_eq : (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
        (fun w => f τ ((shift1D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv))) =
      fun τ => ang xv.2 ^ p * Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2 := by
    ext τ; unfold Q; dsimp only
    have hsh : ((shift1D τ xv).1, xv.2) = shift1D τ xv := rfl
    rw [hsh]; ring
  have hPNy_int : IntervalIntegrable (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
        (fun w => f τ ((shift1D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv))) volume a t := by
    rw [hPNy_eq]; exact hQ_at.const_mul _
  have hP_int : IntervalIntegrable (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
      (fun w => f τ ((shift1D τ xv).1, w)) xv.2) volume a t := by
    have heq : (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
          (fun w => f τ ((shift1D τ xv).1, w)) xv.2) =
        fun τ => (ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
          (fun w => f τ ((shift1D τ xv).1, w)) xv.2 -
          nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv))) +
          nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv)) := by
      ext τ; ring
    rw [heq]; exact hPNy_int.add hNy_int
  have hy_eq : ∀ s ∈ Icc a t, ang xv.2 ^ p * f s (shift1D s xv) =
      ang xv.2 ^ p * f a (shift1D a xv) +
      ∫ τ in a..s, (ang xv.2 ^ p * Qplus (fun w => f τ ((shift1D τ xv).1, w))
        (fun w => f τ ((shift1D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift1D τ xv))) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hms := (hmild s hs0).2
    have hma := (hmild a ha).2
    have hQ_0a : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2) volume 0 a :=
      hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le ha]; exact Icc_subset_Icc_right hat)
    have hQ_as : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2) volume a s :=
      hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le hs.1]; exact Icc_subset_Icc ha hs.2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hQ_0a hQ_as
    have hdiff : f s (shift1D s xv) = f a (shift1D a xv) +
        ∫ τ in a..s, Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2 := by linarith
    rw [hPNy_eq, intervalIntegral.integral_const_mul, hdiff]; ring
  exact ⟨hN_int, hNy_int, hP_int, hy_eq⟩

/-! ### 6. Space-time `Q` integrability and modular flux bounds -/

/-- Space-time `L¹` bound for `Q(f, f)` on `[0, T']` via `lem_K` and `lem_H`. -/
lemma integrableOn_Q_of_lem_K
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 : ℝ} (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0) :
    ∀ T' ≥ 0, IntegrableOn (fun p : ℝ × Torus1 × Vec3 =>
      Q (fun u => f p.1 (p.2.1, u)) p.2.2) (Icc (0 : ℝ) T' ×ˢ univ) volume := by
  obtain ⟨CK, _, hK⟩ := lem_K hZ2 hZ4 p m0 temp H0 hp hm0 htemp hH0
  obtain ⟨_, hH_dec⟩ := lem_H hZ4 hsol hdat
  intro T' hT'
  let B : ℝ := max T' 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hTB : T' ≤ B := le_max_left _ _
  have hK_B := (hK f hsol hdat hH_init 0 B le_rfl (by linarith)).2
  have hD_B : (∫⁻ s in Icc (0 : ℝ) B, dissipation1D (f s)) ≤ ENNReal.ofReal H0 := by
    have h1 := hH_dec 0 B le_rfl (by linarith)
    exact le_trans (le_trans le_add_self h1) (ENNReal.ofReal_le_ofReal hH_init)
  have hQ_fin : (∫⁻ s in Icc (0 : ℝ) B, ∫⁻ yw : Torus1 × Vec3,
      ENNReal.ofReal |Q (fun u => f s (yw.1, u)) yw.2|) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_abs_Q_le_collisionImbalance hp hsol le_rfl (by linarith)) ?_
    refine lt_of_le_of_lt hK_B ?_
    have hpow : (∫⁻ s in Icc (0 : ℝ) B, dissipation1D (f s)) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal H0) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hD_B (by norm_num)
    have hle : ENNReal.ofReal (CK * Real.sqrt (B - 0)) * (∫⁻ s in Icc (0 : ℝ) B, dissipation1D (f s)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (CK * Real.sqrt (B - 0)) * (ENNReal.ofReal H0) ^ (1 / 2 : ℝ) := by gcongr
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  have hmQ : Measurable (fun p : ℝ × Torus1 × Vec3 => Q (fun u => f p.1 (p.2.1, u)) p.2.2) :=
    measurable_Q_planar hsol.meas
  refine ⟨hmQ.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hnorm : ∀ p : ℝ × Torus1 × Vec3,
      ‖Q (fun u => f p.1 (p.2.1, u)) p.2.2‖ₑ = ENNReal.ofReal |Q (fun u => f p.1 (p.2.1, u)) p.2.2| := fun p => by
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs]
  simp_rw [hnorm]
  rw [MeasureTheory.lintegral_prod
    (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal |Q (fun u => f p.1 (p.2.1, u)) p.2.2|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmQ)).aemeasurable]
  exact lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right hTB)) hQ_fin

/-- Integral of `|q|` over `Icc a t × (𝕋 × ℝ³)` bounded by `CK * √(t - a) * √δ` whenever `|q| ≤ |Q|`. -/
lemma integral_abs_le_CK_sqrt {p : ℝ} (hp : 6 < p) {f : ℝ → Torus1 × Vec3 → ℝ}
    (q : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol p f) (hq_meas : Measurable (Function.uncurry q))
    (hq_le : ∀ s yw, |q s yw| ≤ |Q (fun u => f s (yw.1, u)) yw.2|)
    {a t CK δ : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hCK : 0 < CK) (hδ : 0 < δ)
    (hK : collisionImbalance1D f a t ≤
      ENNReal.ofReal (CK * Real.sqrt (t - a)) * (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ))
    (hD : (∫⁻ s in Icc a t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |q s yw|) ≤ CK * Real.sqrt (t - a) * Real.sqrt δ := by
  have hbound_enn : (∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q s yw|) ≤
      ENNReal.ofReal (CK * Real.sqrt (t - a) * Real.sqrt δ) := by
    have h1 : (∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q s yw|) ≤
        ∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |Q (fun u => f s (yw.1, u)) yw.2| :=
      lintegral_mono fun s => lintegral_mono fun yw => ENNReal.ofReal_le_ofReal (hq_le s yw)
    have h2 := lintegral_abs_Q_le_collisionImbalance hp hsol ha hat
    have h3 : (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt δ) := by
      calc (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal δ) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hD (by norm_num)
        _ = ENNReal.ofReal (δ ^ (1 / 2 : ℝ)) := ENNReal.ofReal_rpow_of_pos hδ
        _ = ENNReal.ofReal (Real.sqrt δ) := by rw [Real.sqrt_eq_rpow]
    calc (∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q s yw|)
        ≤ collisionImbalance1D f a t := le_trans h1 h2
      _ ≤ ENNReal.ofReal (CK * Real.sqrt (t - a)) * ENNReal.ofReal (Real.sqrt δ) :=
          le_trans hK (by gcongr)
      _ = ENNReal.ofReal (CK * Real.sqrt (t - a) * Real.sqrt δ) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hfin : (∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q s yw|) < ⊤ :=
    lt_of_le_of_lt hbound_enn ENNReal.ofReal_lt_top
  have hm_abs : Measurable (fun p : ℝ × Torus1 × Vec3 => |q p.1 p.2|) :=
    continuous_abs.measurable.comp hq_meas
  have hint_joint : Integrable (fun p : ℝ × Torus1 × Vec3 => |q p.1 p.2|)
      ((volume.restrict (Icc a t)).prod volume) := by
    refine ⟨hm_abs.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hn : ∀ p : ℝ × Torus1 × Vec3, ‖|q p.1 p.2|‖ₑ = ENNReal.ofReal |q p.1 p.2| := fun p => by
      rw [Real.eNorm_eq_ofReal (abs_nonneg _)]
    simp_rw [hn]
    rw [MeasureTheory.lintegral_prod
      (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal |q p.1 p.2|)
      (ENNReal.measurable_ofReal.comp hm_abs).aemeasurable]
    exact hfin
  have heq : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |q s yw|) =
      (∫⁻ s in Icc a t, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q s yw|).toReal := by
    rw [← integral_prod _ hint_joint,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
          hm_abs.aestronglyMeasurable]
    congr 1
    exact MeasureTheory.lintegral_prod
      (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal |q p.1 p.2|)
      (ENNReal.measurable_ofReal.comp hm_abs).aemeasurable
  rw [heq]
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoR

set_option maxHeartbeats 400000 in
/-- Flux bound 1 (large velocity `‖v‖ ≥ R₀`): a.e. in `(x, v)`,
`∫_a^t ∫_{⟨w⟩ ≥ η ⟨v⟩} |w₁ - v₁| f(s, x + s v₁, w) dw ds ≤ Blarge`. -/
lemma flux_large_ae
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 η CK T R0 δ a t : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    (hη0 : 0 < η) (hCK : 0 < CK) (hT1 : 1 ≤ T) (hR0 : 1 ≤ R0) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hta : t - a = T)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    (hK_f : collisionImbalance1D f a t ≤
      ENNReal.ofReal (CK * Real.sqrt (t - a)) * (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ))
    (hD : (∫⁻ s in Icc a t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    let E0 := m0 * (1 + 3 * temp)
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, R0 ≤ ‖xv.2‖ →
      (∫ s in Icc a t, ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w},
        |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) ≤
      T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ := by
  intro E0
  have hat : a ≤ t := by linarith
  have hQ_int := integrableOn_Q_of_lem_K hZ2 hZ4 hp hm0 htemp hH0 hsol hdat hH_init
  set Blarge : ℝ := T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
      (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
  have hrew_int : ∀ (xv : Torus1 × Vec3),
      (∫ s in Icc a t, ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w},
        |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) =
      ∫ s in Icc a t, ∫ w : Vec3,
        |w 0 - xv.2 0| * (if η * ang xv.2 ≤ ang w then f s ((shift1D s xv).1, w) else 0) := by
    intro xv
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    have hSm : MeasurableSet {w : Vec3 | η * ang xv.2 ≤ ang w} :=
      measurableSet_le measurable_const measurable_ang
    rw [← integral_indicator hSm]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : η * ang xv.2 ≤ ang w <;> simp [Set.indicator, hw]
  simp_rw [hrew_int]
  refine ae_prod_of_forall_ae_fst ?_ ?_
  · have hproj0 : Measurable (fun v : Vec3 => v 0) := (EuclideanSpace.proj 0).continuous.measurable
    have hv_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hs_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.2) :=
      measurable_snd.comp measurable_fst
    have hcond : MeasurableSet {p : ((Torus1 × Vec3) × ℝ) × Vec3 | η * ang p.1.1.2 ≤ ang p.2} :=
      measurableSet_le (measurable_const.mul (measurable_ang.comp hv_of)) (measurable_ang.comp measurable_snd)
    have h1 : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => |p.2 0 - p.1.1.2 0|) :=
      continuous_abs.measurable.comp ((hproj0.comp measurable_snd).sub (hproj0.comp hv_of))
    have hshift : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => (shift1D p.1.2 p.1.1).1) :=
      measurable_fst.comp (measurable_shift1D.comp (hs_of.prodMk (measurable_fst.comp measurable_fst)))
    have hf_p : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 =>
        f p.1.2 ((shift1D p.1.2 p.1.1).1, p.2)) :=
      hsol.meas.comp (hs_of.prodMk (hshift.prodMk measurable_snd))
    have hm_inner : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 =>
        |p.2 0 - p.1.1.2 0| *
          (if η * ang p.1.1.2 ≤ ang p.2 then f p.1.2 ((shift1D p.1.2 p.1.1).1, p.2) else 0)) :=
      h1.mul (Measurable.ite hcond hf_p measurable_const)
    have hm_flux : Measurable (fun xv : Torus1 × Vec3 =>
        ∫ s in Icc a t, ∫ w : Vec3,
          |w 0 - xv.2 0| * (if η * ang xv.2 ≤ ang w then f s ((shift1D s xv).1, w) else 0)) :=
      hm_inner.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    have hset : {xv : Torus1 × Vec3 | R0 ≤ ‖xv.2‖ →
        (∫ s in Icc a t, ∫ w : Vec3,
          |w 0 - xv.2 0| * (if η * ang xv.2 ≤ ang w then f s ((shift1D s xv).1, w) else 0)) ≤ Blarge} =
        {xv : Torus1 × Vec3 | R0 ≤ ‖xv.2‖}ᶜ ∪
        {xv : Torus1 × Vec3 | (∫ s in Icc a t, ∫ w : Vec3,
          |w 0 - xv.2 0| * (if η * ang xv.2 ≤ ang w then f s ((shift1D s xv).1, w) else 0)) ≤ Blarge} := by
      ext xv; simp [imp_iff_not_or]
    rw [hset]
    exact (measurableSet_le measurable_const measurable_snd.norm).compl.union
      (measurableSet_le hm_flux measurable_const)
  · intro v
    by_cases hv : R0 ≤ ‖v‖
    · let Fv : ℝ → Torus1 × Vec3 → ℝ := fun s yw =>
        if η * ang v ≤ ang yw.2 then f s yw else 0
      let qv : ℝ → Torus1 × Vec3 → ℝ := fun s yw =>
        if η * ang v ≤ ang yw.2 then Q (fun u => f s (yw.1, u)) yw.2 else 0
      have hcond_m : MeasurableSet {p : ℝ × Torus1 × Vec3 | η * ang v ≤ ang p.2.2} :=
        measurableSet_le measurable_const (measurable_ang.comp (measurable_snd.comp measurable_snd))
      have hFv_meas : Measurable (Function.uncurry Fv) := Measurable.ite hcond_m hsol.meas measurable_const
      have hqv_meas : Measurable (Function.uncurry qv) :=
        Measurable.ite hcond_m (measurable_Q_planar hsol.meas) measurable_const
      have hFv_nn : ∀ s ≥ 0, ∀ yw, 0 ≤ Fv s yw := fun s hs yw => by
        dsimp [Fv]; split_ifs; exact hsol.nonneg s hs yw; exact le_rfl
      have hFv_mom : ∃ M : ℝ, ∀ s ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * Fv s yw) ∧
          (∫ yw : Torus1 × Vec3, ang yw.2 * Fv s yw) ≤ M := by
        refine ⟨E0, fun s hs => ?_⟩
        obtain ⟨hint2, heq2⟩ := integrable_ang_sq_mul_sol hZ4 hp hsol hdat hs
        have hF_m_s : Measurable (Fv s) := measurable_curry_left hFv_meas s
        have hpt : ∀ yw : Torus1 × Vec3, ang yw.2 * Fv s yw ≤ ang yw.2 ^ 2 * f s yw := by
          intro yw
          have ha_le : ang yw.2 ≤ ang yw.2 ^ 2 := by nlinarith [one_le_ang yw.2]
          have hf_le : Fv s yw ≤ f s yw := by dsimp [Fv]; split_ifs; exact le_rfl; exact hsol.nonneg s hs yw
          exact mul_le_mul ha_le hf_le (hFv_nn s hs yw) (sq_nonneg _)
        have hint1 : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * Fv s yw) volume :=
          hint2.mono' ((measurable_ang.comp measurable_snd).mul hF_m_s).aestronglyMeasurable
            (Eventually.of_forall fun yw => by
              rw [Real.norm_of_nonneg (mul_nonneg (ang_pos yw.2).le (hFv_nn s hs yw))]; exact hpt yw)
        exact ⟨hint1, by dsimp [E0]; rw [← heq2]; exact integral_mono hint1 hint2 hpt⟩
      have hqv_int : ∀ T' ≥ 0, IntegrableOn (Function.uncurry qv) (Icc (0 : ℝ) T' ×ˢ univ) volume := by
        intro T' hT'
        refine (hQ_int T' hT').norm.mono' hqv_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        dsimp [Function.uncurry, qv]; split_ifs; exact le_rfl; simp
      have hFv_mild : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ∀ s ≥ 0,
          IntervalIntegrable (fun τ => qv τ (shift1D τ yw)) volume 0 s ∧
          Fv s (shift1D s yw) = Fv 0 yw + ∫ τ in (0 : ℝ)..s, qv τ (shift1D τ yw) := by
        filter_upwards [hsol.mild_eq] with yw hyw s hs
        by_cases hc : η * ang v ≤ ang yw.2
        · simpa [Fv, qv, shift1D, hc] using hyw s hs
        · simp [Fv, qv, shift1D, hc]
      have hlf := lem_flux Fv qv hFv_meas hqv_meas hFv_nn hFv_mom hqv_int hFv_mild (v 0)
      filter_upwards [hlf] with x hx _
      have hxt := hx a t ha hat; dsimp only at hxt
      have hflux_eq : (∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| *
          (if η * ang v ≤ ang w then f s ((shift1D s (x, v)).1, w) else 0)) =
          ∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| * Fv s (x + ((v 0 * s : ℝ) : Torus1), w) := by
        refine setIntegral_congr_fun measurableSet_Icc fun s _ =>
          integral_congr_ae (Eventually.of_forall fun w => by simp [Fv, shift1D, mul_comm s (v 0)])
      rw [hflux_eq]
      have havg_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw) ≤
          T * ((1 + η⁻¹) / (η * R0)) * E0 := by
        have hsl : ∀ s ∈ Icc a t, (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw) ≤
            ((1 + η⁻¹) / (η * R0)) * E0 := by
          intro s hs
          have hs0 : 0 ≤ s := le_trans ha hs.1
          obtain ⟨hint2, heq2⟩ := integrable_ang_sq_mul_sol hZ4 hp hsol hdat hs0
          have hF_m_s : Measurable (Fv s) := measurable_curry_left hFv_meas s
          have hpt : ∀ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw ≤
              ((1 + η⁻¹) / (η * R0)) * (ang yw.2 ^ 2 * f s yw) := by
            intro yw; dsimp [Fv]; split_ifs with hc
            · have hv_ang : R0 ≤ ang v := le_trans hv (norm_le_ang v)
              have hηR : η * R0 ≤ ang yw.2 := le_trans (mul_le_mul_of_nonneg_left hv_ang hη0.le) hc
              have hdiff : |yw.2 0 - v 0| ≤ (1 + η⁻¹) * ang yw.2 := by
                have h1 : |yw.2 0| ≤ ang yw.2 := le_trans (PiLp.norm_apply_le yw.2 0) (norm_le_ang yw.2)
                have h2 : |v 0| ≤ ang v := le_trans (PiLp.norm_apply_le v 0) (norm_le_ang v)
                have h3 : ang v ≤ η⁻¹ * ang yw.2 := by
                  rw [inv_mul_eq_div, le_div_iff₀ hη0, mul_comm]; exact hc
                linarith [abs_sub (yw.2 0) (v 0)]
              have hang_div : ang yw.2 ≤ ang yw.2 ^ 2 / (η * R0) := by
                rw [le_div_iff₀ (by positivity)]; nlinarith [ang_pos yw.2]
              have hcomb : |yw.2 0 - v 0| ≤ ((1 + η⁻¹) / (η * R0)) * ang yw.2 ^ 2 := by
                calc |yw.2 0 - v 0| ≤ (1 + η⁻¹) * ang yw.2 := hdiff
                  _ ≤ (1 + η⁻¹) * (ang yw.2 ^ 2 / (η * R0)) :=
                      mul_le_mul_of_nonneg_left hang_div (by positivity)
                  _ = ((1 + η⁻¹) / (η * R0)) * ang yw.2 ^ 2 := by ring
              calc |yw.2 0 - v 0| * f s yw
                  ≤ (((1 + η⁻¹) / (η * R0)) * ang yw.2 ^ 2) * f s yw :=
                    mul_le_mul_of_nonneg_right hcomb (hsol.nonneg s hs0 yw)
                _ = ((1 + η⁻¹) / (η * R0)) * (ang yw.2 ^ 2 * f s yw) := by ring
            · rw [mul_zero]; have := hsol.nonneg s hs0 yw; positivity
          have hint1 : Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - v 0| * Fv s yw) volume :=
            (hint2.const_mul _).mono'
              ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul hF_m_s).aestronglyMeasurable
              (Eventually.of_forall fun yw => by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hFv_nn s hs0 yw))]; exact hpt yw)
          calc (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw)
              ≤ ∫ yw : Torus1 × Vec3, ((1 + η⁻¹) / (η * R0)) * (ang yw.2 ^ 2 * f s yw) :=
                integral_mono hint1 (hint2.const_mul _) hpt
            _ = ((1 + η⁻¹) / (η * R0)) * E0 := by rw [integral_const_mul, heq2]
        have havg_int : IntegrableOn (fun s => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw) (Icc a t) volume := by
          have hm_avg : Measurable (fun s : ℝ => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw) :=
            ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp
              (measurable_snd.comp measurable_snd)).sub measurable_const)).mul hFv_meas).stronglyMeasurable.integral_prod_right.measurable
          refine (integrableOn_const (C := ((1 + η⁻¹) / (η * R0)) * E0) (hs := measure_Icc_lt_top.ne)).mono'
            hm_avg.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_of_nonneg (integral_nonneg fun yw => mul_nonneg (abs_nonneg _) (hFv_nn s (le_trans ha hs.1) yw))]
          exact hsl s hs
        calc (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * Fv s yw)
            ≤ ∫ _ in Icc a t, ((1 + η⁻¹) / (η * R0)) * E0 :=
              setIntegral_mono_on havg_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hsl
          _ = T * ((1 + η⁻¹) / (η * R0)) * E0 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith), hta]; ring
      have hsup_le : sSup ((fun s => ∫ yw : Torus1 × Vec3, Fv s yw) '' Icc a t) ≤ (η ^ 2 * R0)⁻¹ * E0 := by
        refine csSup_le ⟨_, ⟨a, ⟨le_rfl, hat⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        have hs0 : 0 ≤ s := le_trans ha hs.1
        obtain ⟨hint2, heq2⟩ := integrable_ang_sq_mul_sol hZ4 hp hsol hdat hs0
        have hF_m_s : Measurable (Fv s) := measurable_curry_left hFv_meas s
        have hpt : ∀ yw : Torus1 × Vec3, Fv s yw ≤ (η ^ 2 * R0)⁻¹ * (ang yw.2 ^ 2 * f s yw) := by
          intro yw; dsimp [Fv]; split_ifs with hc
          · have hv_ang : R0 ≤ ang v := le_trans hv (norm_le_ang v)
            have hηR : η * R0 ≤ ang yw.2 := le_trans (mul_le_mul_of_nonneg_left hv_ang hη0.le) hc
            have hsq : η ^ 2 * R0 ≤ ang yw.2 ^ 2 := by
              have h1 : (η * R0) ^ 2 ≤ ang yw.2 ^ 2 := pow_le_pow_left₀ (by positivity) hηR 2
              have h2 : η ^ 2 * R0 ≤ (η * R0) ^ 2 := by
                have hR : R0 ≤ R0 ^ 2 := by nlinarith
                calc η ^ 2 * R0 ≤ η ^ 2 * R0 ^ 2 := mul_le_mul_of_nonneg_left hR (sq_nonneg η)
                  _ = (η * R0) ^ 2 := by ring
              linarith
            have h1 : 1 ≤ (η ^ 2 * R0)⁻¹ * ang yw.2 ^ 2 := by
              rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hsq
            calc f s yw = 1 * f s yw := (one_mul _).symm
              _ ≤ ((η ^ 2 * R0)⁻¹ * ang yw.2 ^ 2) * f s yw := mul_le_mul_of_nonneg_right h1 (hsol.nonneg s hs0 yw)
              _ = (η ^ 2 * R0)⁻¹ * (ang yw.2 ^ 2 * f s yw) := by ring
          · have := hsol.nonneg s hs0 yw; positivity
        have hint_F : Integrable (Fv s) volume :=
          (hint2.const_mul _).mono' hF_m_s.aestronglyMeasurable (Eventually.of_forall fun yw => by
            rw [Real.norm_of_nonneg (hFv_nn s hs0 yw)]; exact hpt yw)
        calc (∫ yw : Torus1 × Vec3, Fv s yw)
            ≤ ∫ yw : Torus1 × Vec3, (η ^ 2 * R0)⁻¹ * (ang yw.2 ^ 2 * f s yw) :=
              integral_mono hint_F (hint2.const_mul _) hpt
          _ = (η ^ 2 * R0)⁻¹ * E0 := by rw [integral_const_mul, heq2]
      have hq_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |qv s yw|) ≤ CK * Real.sqrt T * Real.sqrt δ := by
        have h1 := integral_abs_le_CK_sqrt hp qv hsol hqv_meas
          (fun s yw => by dsimp [qv]; split_ifs; exact le_rfl; simp) ha hat hCK hδ hK_f hD
        rwa [hta] at h1
      have hdiff_le := (abs_sub_le_iff.mp hxt).1
      dsimp [Blarge]; linarith
    · exact Eventually.of_forall fun _ h => absurd h hv

/-- Flux bound 2 (for `f` on `‖v‖ ≤ R₀`). -/
lemma flux_f_bdd_ae
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 CK T R0 δ a t : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    (hCK : 0 < CK) (hT1 : 1 ≤ T) (hR0 : 1 ≤ R0) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hta : t - a = T)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    (hK_f : collisionImbalance1D f a t ≤
      ENNReal.ofReal (CK * Real.sqrt (t - a)) * (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ))
    (hD : (∫⁻ s in Icc a t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    let E0 := m0 * (1 + 3 * temp)
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ‖xv.2‖ ≤ R0 →
      (∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) ≤
      T * (1 + R0) * E0 + m0 + (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ := by
  intro E0
  have hat : a ≤ t := by linarith
  obtain ⟨hH_cons, _⟩ := lem_H hZ4 hsol hdat
  have hQ_int := integrableOn_Q_of_lem_K hZ2 hZ4 hp hm0 htemp hH0 hsol hdat hH_init
  set Bf : ℝ := T * (1 + R0) * E0 + m0 + (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
  refine ae_prod_of_forall_ae_fst ?_ ?_
  · have hproj0 : Measurable (fun v : Vec3 => v 0) := (EuclideanSpace.proj 0).continuous.measurable
    have hv_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hs_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.2) :=
      measurable_snd.comp measurable_fst
    have hshift : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => (shift1D p.1.2 p.1.1).1) :=
      measurable_fst.comp (measurable_shift1D.comp (hs_of.prodMk (measurable_fst.comp measurable_fst)))
    have hm_inner : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 =>
        |p.2 0 - p.1.1.2 0| * f p.1.2 ((shift1D p.1.2 p.1.1).1, p.2)) :=
      (continuous_abs.measurable.comp ((hproj0.comp measurable_snd).sub (hproj0.comp hv_of))).mul
        (hsol.meas.comp (hs_of.prodMk (hshift.prodMk measurable_snd)))
    have hm_flux : Measurable (fun xv : Torus1 × Vec3 =>
        ∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) :=
      hm_inner.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    have hset : {xv : Torus1 × Vec3 | ‖xv.2‖ ≤ R0 →
        (∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) ≤ Bf} =
        {xv : Torus1 × Vec3 | ‖xv.2‖ ≤ R0}ᶜ ∪
        {xv : Torus1 × Vec3 | (∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) ≤ Bf} := by
      ext xv; simp [imp_iff_not_or]
    rw [hset]
    exact (measurableSet_le measurable_snd.norm measurable_const).compl.union
      (measurableSet_le hm_flux measurable_const)
  · intro v
    by_cases hv : ‖v‖ ≤ R0
    · have hf_mom : ∃ M : ℝ, ∀ s ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * f s yw) ∧
          (∫ yw : Torus1 × Vec3, ang yw.2 * f s yw) ≤ M := by
        refine ⟨E0, fun s hs => ?_⟩
        obtain ⟨hint2, heq2⟩ := integrable_ang_sq_mul_sol hZ4 hp hsol hdat hs
        have hfs_m : Measurable (f s) := hsol.meas.comp (measurable_const.prodMk measurable_id)
        have hpt : ∀ yw : Torus1 × Vec3, ang yw.2 * f s yw ≤ ang yw.2 ^ 2 * f s yw := fun yw =>
          mul_le_mul_of_nonneg_right (by nlinarith [one_le_ang yw.2]) (hsol.nonneg s hs yw)
        have hint1 : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * f s yw) volume :=
          hint2.mono' ((measurable_ang.comp measurable_snd).mul hfs_m).aestronglyMeasurable
            (Eventually.of_forall fun yw => by
              rw [Real.norm_of_nonneg (mul_nonneg (ang_pos yw.2).le (hsol.nonneg s hs yw))]; exact hpt yw)
        exact ⟨hint1, by dsimp [E0]; rw [← heq2]; exact integral_mono hint1 hint2 hpt⟩
      have hlf := lem_flux f (fun s yw => Q (fun u => f s (yw.1, u)) yw.2)
        hsol.meas (measurable_Q_planar hsol.meas) hsol.nonneg hf_mom hQ_int hsol.mild_eq (v 0)
      filter_upwards [hlf] with x hx _
      have hxt := hx a t ha hat; dsimp only at hxt
      have hflux_eq : (∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| * f s ((shift1D s (x, v)).1, w)) =
          ∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| * f s (x + ((v 0 * s : ℝ) : Torus1), w) := by
        refine setIntegral_congr_fun measurableSet_Icc fun s _ =>
          integral_congr_ae (Eventually.of_forall fun w => by simp [shift1D, mul_comm s (v 0)])
      rw [hflux_eq]
      have havg_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw) ≤ T * (1 + R0) * E0 := by
        have hsl : ∀ s ∈ Icc a t, (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw) ≤ (1 + R0) * E0 := by
          intro s hs
          have hs0 : 0 ≤ s := le_trans ha hs.1
          obtain ⟨hint2, heq2⟩ := integrable_ang_sq_mul_sol hZ4 hp hsol hdat hs0
          have hfs_m : Measurable (f s) := hsol.meas.comp (measurable_const.prodMk measurable_id)
          have hpt : ∀ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw ≤ (1 + R0) * (ang yw.2 ^ 2 * f s yw) := by
            intro yw
            have h1 : |yw.2 0| ≤ ang yw.2 := le_trans (PiLp.norm_apply_le yw.2 0) (norm_le_ang yw.2)
            have h2 : |v 0| ≤ R0 := le_trans (PiLp.norm_apply_le v 0) hv
            have ha1 : ang yw.2 ≤ ang yw.2 ^ 2 := by nlinarith [one_le_ang yw.2]
            have ha2 : 1 ≤ ang yw.2 ^ 2 := by nlinarith [one_le_ang yw.2]
            have h3 : |yw.2 0 - v 0| ≤ (1 + R0) * ang yw.2 ^ 2 := by
              have htri : |yw.2 0 - v 0| ≤ |yw.2 0| + |v 0| := abs_sub _ _
              nlinarith
            calc |yw.2 0 - v 0| * f s yw ≤ ((1 + R0) * ang yw.2 ^ 2) * f s yw :=
                  mul_le_mul_of_nonneg_right h3 (hsol.nonneg s hs0 yw)
              _ = (1 + R0) * (ang yw.2 ^ 2 * f s yw) := by ring
          have hint1 : Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - v 0| * f s yw) volume :=
            (hint2.const_mul _).mono'
              ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul hfs_m).aestronglyMeasurable
              (Eventually.of_forall fun yw => by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 yw))]; exact hpt yw)
          calc (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw)
              ≤ ∫ yw : Torus1 × Vec3, (1 + R0) * (ang yw.2 ^ 2 * f s yw) := integral_mono hint1 (hint2.const_mul _) hpt
            _ = (1 + R0) * E0 := by rw [integral_const_mul, heq2]
        have havg_int : IntegrableOn (fun s => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw) (Icc a t) volume := by
          have hm_avg : Measurable (fun s : ℝ => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw) :=
            ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp
              (measurable_snd.comp measurable_snd)).sub measurable_const)).mul hsol.meas).stronglyMeasurable.integral_prod_right.measurable
          refine (integrableOn_const (C := (1 + R0) * E0) (hs := measure_Icc_lt_top.ne)).mono'
            hm_avg.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_of_nonneg (integral_nonneg fun yw => mul_nonneg (abs_nonneg _) (hsol.nonneg s (le_trans ha hs.1) yw))]
          exact hsl s hs
        calc (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * f s yw)
            ≤ ∫ _ in Icc a t, (1 + R0) * E0 :=
              setIntegral_mono_on havg_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hsl
          _ = T * (1 + R0) * E0 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith), hta]; ring
      have hsup_le : sSup ((fun s => ∫ yw : Torus1 × Vec3, f s yw) '' Icc a t) ≤ m0 := by
        refine csSup_le ⟨_, ⟨a, ⟨le_rfl, hat⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        exact le_of_eq (hH_cons s (le_trans ha hs.1)).1
      have hq_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |Q (fun u => f s (yw.1, u)) yw.2|) ≤
          CK * Real.sqrt T * Real.sqrt δ := by
        have h1 := integral_abs_le_CK_sqrt hp (fun s yw => Q (fun u => f s (yw.1, u)) yw.2)
          hsol (measurable_Q_planar hsol.meas) (fun _ _ => le_rfl) ha hat hCK hδ hK_f hD
        rwa [hta] at h1
      have hdiff_le := (abs_sub_le_iff.mp hxt).1
      dsimp [Bf]; linarith
    · exact Eventually.of_forall fun _ h => absurd h hv

/-- Flux bound 3 (for `F = (f - G)_+` on `‖v‖ ≤ R₀`). -/
lemma flux_F_bdd_ae
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 CK T R0 lam δ a t : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    (hCK : 0 < CK) (hT1 : 1 ≤ T) (hR0 : 1 ≤ R0)
    (hlam : max 4 (2 + |Real.log (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))|) ≤ lam)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hta : t - a = T)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    (hK_f : collisionImbalance1D f a t ≤
      ENNReal.ofReal (CK * Real.sqrt (t - a)) * (∫⁻ s in Icc a t, dissipation1D (f s)) ^ (1 / 2 : ℝ))
    (hD : (∫⁻ s in Icc a t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ‖xv.2‖ ≤ R0 →
      (∫ s in Icc a t, ∫ w : Vec3,
        |w 0 - xv.2 0| * max (f s ((shift1D s xv).1, w) - sqrtMaxw m0 temp lam w) 0) ≤
      (T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ := by
  have hat : a ≤ t := by linarith
  have hlam4 : 4 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := by linarith
  let G : Vec3 → ℝ := sqrtMaxw m0 temp lam
  let F : ℝ → Torus1 × Vec3 → ℝ := fun s yw => max (f s yw - G yw.2) 0
  let qF : ℝ → Torus1 × Vec3 → ℝ := fun s yw =>
    posPartDeriv (G yw.2) (f s yw) * Q (fun u => f s (yw.1, u)) yw.2
  have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
  have hF_meas : Measurable (Function.uncurry F) :=
    (hsol.meas.sub (hG_meas.comp (measurable_snd.comp measurable_snd))).max measurable_const
  have hqF_meas : Measurable (Function.uncurry qF) := by
    have hm_d : Measurable (fun p : ℝ × Torus1 × Vec3 => posPartDeriv (G p.2.2) (f p.1 p.2)) := by
      unfold posPartDeriv
      have h1 : MeasurableSet {p : ℝ × Torus1 × Vec3 | G p.2.2 < f p.1 p.2} :=
        measurableSet_lt (hG_meas.comp (measurable_snd.comp measurable_snd)) hsol.meas
      have h2 : MeasurableSet {p : ℝ × Torus1 × Vec3 | f p.1 p.2 = G p.2.2} :=
        measurableSet_eq_fun hsol.meas (hG_meas.comp (measurable_snd.comp measurable_snd))
      exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)
    exact hm_d.mul (measurable_Q_planar hsol.meas)
  have hF_nn : ∀ s ≥ 0, ∀ yw, 0 ≤ F s yw := fun _ _ _ => le_max_right _ _
  have hQ_int := integrableOn_Q_of_lem_K hZ2 hZ4 hp hm0 htemp hH0 hsol hdat hH_init
  set BF : ℝ := (T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
      (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
  refine ae_prod_of_forall_ae_fst ?_ ?_
  · have hproj0 : Measurable (fun v : Vec3 => v 0) := (EuclideanSpace.proj 0).continuous.measurable
    have hv_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hs_of : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => p.1.2) :=
      measurable_snd.comp measurable_fst
    have hshift : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 => (shift1D p.1.2 p.1.1).1) :=
      measurable_fst.comp (measurable_shift1D.comp (hs_of.prodMk (measurable_fst.comp measurable_fst)))
    have hm_inner : Measurable (fun p : ((Torus1 × Vec3) × ℝ) × Vec3 =>
        |p.2 0 - p.1.1.2 0| * F p.1.2 ((shift1D p.1.2 p.1.1).1, p.2)) :=
      (continuous_abs.measurable.comp ((hproj0.comp measurable_snd).sub (hproj0.comp hv_of))).mul
        (hF_meas.comp (hs_of.prodMk (hshift.prodMk measurable_snd)))
    have hm_flux : Measurable (fun xv : Torus1 × Vec3 =>
        ∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) :=
      hm_inner.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
    have hset : {xv : Torus1 × Vec3 | ‖xv.2‖ ≤ R0 →
        (∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) ≤ BF} =
        {xv : Torus1 × Vec3 | ‖xv.2‖ ≤ R0}ᶜ ∪
        {xv : Torus1 × Vec3 | (∫ s in Icc a t, ∫ w : Vec3, |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) ≤ BF} := by
      ext xv; simp [imp_iff_not_or]
    rw [hset]
    exact (measurableSet_le measurable_snd.norm measurable_const).compl.union
      (measurableSet_le hm_flux measurable_const)
  · intro v
    by_cases hv : ‖v‖ ≤ R0
    · have hF_mom : ∃ M : ℝ, ∀ s ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F s yw) ∧
          (∫ yw : Torus1 × Vec3, ang yw.2 * F s yw) ≤ M := by
        refine ⟨(1 + max temp 2) * (H0 + 1) / Real.sqrt lam, fun s hs => ?_⟩
        have hb := relEntropy_pos_part_bounds hZ4 hp hm0 htemp hH0 hlam hsol hdat hH_init hs
        exact ⟨hb.2.1, hb.2.2.2⟩
      have hqF_int : ∀ T' ≥ 0, IntegrableOn (Function.uncurry qF) (Icc (0 : ℝ) T' ×ˢ univ) volume := by
        intro T' hT'
        refine (hQ_int T' hT').norm.mono' hqF_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        dsimp [Function.uncurry, qF]
        rw [abs_mul]
        calc |posPartDeriv (G p.2.2) (f p.1 p.2)| * |Q (fun u => f p.1 (p.2.1, u)) p.2.2|
            ≤ 1 * |Q (fun u => f p.1 (p.2.1, u)) p.2.2| :=
              mul_le_mul_of_nonneg_right (abs_posPartDeriv_le_one _ _) (abs_nonneg _)
          _ = |Q (fun u => f p.1 (p.2.1, u)) p.2.2| := one_mul _
      have hF_mild : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ∀ s ≥ 0,
          IntervalIntegrable (fun τ => qF τ (shift1D τ yw)) volume 0 s ∧
          F s (shift1D s yw) = F 0 yw + ∫ τ in (0 : ℝ)..s, qF τ (shift1D τ yw) := by
        filter_upwards [hsol.mild_eq] with yw hyw s hs
        have hpp := ac_pos_part_sub_eq_integral (a := 0) (t := s) hs (G yw.2)
          (g := fun τ => f τ (shift1D τ yw))
          (q := fun τ => Q (fun u => f τ ((shift1D τ yw).1, u)) yw.2)
          (hyw s hs).1 (fun τ hτ => by simpa [shift1D_zero] using (hyw τ hτ.1).2)
        refine ⟨by simpa [qF, shift1D] using hpp.1, ?_⟩
        have heq := hpp.2
        simp only [shift1D_zero] at heq
        change max (f s (shift1D s yw) - G yw.2) 0 =
          max (f 0 yw - G yw.2) 0 + ∫ τ in (0 : ℝ)..s, posPartDeriv (G yw.2) (f τ (shift1D τ yw)) *
            Q (fun u => f τ ((shift1D τ yw).1, u)) yw.2
        linarith
      have hlf := lem_flux F qF hF_meas hqF_meas hF_nn hF_mom hqF_int hF_mild (v 0)
      filter_upwards [hlf] with x hx _
      have hxt := hx a t ha hat; dsimp only at hxt
      have hflux_eq : (∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| * F s ((shift1D s (x, v)).1, w)) =
          ∫ s in Icc a t, ∫ w : Vec3, |w 0 - v 0| * F s (x + ((v 0 * s : ℝ) : Torus1), w) := by
        refine setIntegral_congr_fun measurableSet_Icc fun s _ =>
          integral_congr_ae (Eventually.of_forall fun w => by simp [shift1D, mul_comm s (v 0)])
      rw [hflux_eq]
      have havg_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw) ≤
          T * (1 + R0) * (1 + max temp 2) * (H0 + 1) / Real.sqrt lam := by
        have hsl : ∀ s ∈ Icc a t, (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw) ≤
            (1 + R0) * ((1 + max temp 2) * (H0 + 1) / Real.sqrt lam) := by
          intro s hs
          have hs0 : 0 ≤ s := le_trans ha hs.1
          have hb := relEntropy_pos_part_bounds hZ4 hp hm0 htemp hH0 hlam hsol hdat hH_init hs0
          have hFs_m : Measurable (F s) := hF_meas.comp (measurable_const.prodMk measurable_id)
          have hpt : ∀ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw ≤ (1 + R0) * (ang yw.2 * F s yw) := by
            intro yw
            have h1 : |yw.2 0| ≤ ang yw.2 := le_trans (PiLp.norm_apply_le yw.2 0) (norm_le_ang yw.2)
            have h2 : |v 0| ≤ R0 := le_trans (PiLp.norm_apply_le v 0) hv
            have h3 : |yw.2 0 - v 0| ≤ (1 + R0) * ang yw.2 := by
              have htri : |yw.2 0 - v 0| ≤ |yw.2 0| + |v 0| := abs_sub _ _
              have hge1 := one_le_ang yw.2; nlinarith
            calc |yw.2 0 - v 0| * F s yw ≤ ((1 + R0) * ang yw.2) * F s yw :=
                  mul_le_mul_of_nonneg_right h3 (hF_nn s hs0 yw)
              _ = (1 + R0) * (ang yw.2 * F s yw) := by ring
          have hint1 : Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - v 0| * F s yw) volume :=
            (hb.2.1.const_mul _).mono'
              ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul hFs_m).aestronglyMeasurable
              (Eventually.of_forall fun yw => by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nn s hs0 yw))]; exact hpt yw)
          calc (∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw)
              ≤ ∫ yw : Torus1 × Vec3, (1 + R0) * (ang yw.2 * F s yw) := integral_mono hint1 (hb.2.1.const_mul _) hpt
            _ = (1 + R0) * ∫ yw : Torus1 × Vec3, ang yw.2 * F s yw := integral_const_mul _ _
            _ ≤ (1 + R0) * ((1 + max temp 2) * (H0 + 1) / Real.sqrt lam) :=
                mul_le_mul_of_nonneg_left hb.2.2.2 (by linarith)
        have havg_int : IntegrableOn (fun s => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw) (Icc a t) volume := by
          have hm_avg : Measurable (fun s : ℝ => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw) :=
            ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp
              (measurable_snd.comp measurable_snd)).sub measurable_const)).mul hF_meas).stronglyMeasurable.integral_prod_right.measurable
          refine (integrableOn_const (C := (1 + R0) * ((1 + max temp 2) * (H0 + 1) / Real.sqrt lam))
            (hs := measure_Icc_lt_top.ne)).mono' hm_avg.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_of_nonneg (integral_nonneg fun yw => mul_nonneg (abs_nonneg _) (hF_nn s (le_trans ha hs.1) yw))]
          exact hsl s hs
        calc (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F s yw)
            ≤ ∫ _ in Icc a t, (1 + R0) * ((1 + max temp 2) * (H0 + 1) / Real.sqrt lam) :=
              setIntegral_mono_on havg_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hsl
          _ = T * (1 + R0) * (1 + max temp 2) * (H0 + 1) / Real.sqrt lam := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith), hta]; ring
      have hsup_le : sSup ((fun s => ∫ yw : Torus1 × Vec3, F s yw) '' Icc a t) ≤ 2 * (H0 + 1) / Real.sqrt lam := by
        refine csSup_le ⟨_, ⟨a, ⟨le_rfl, hat⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        have hb := relEntropy_pos_part_bounds hZ4 hp hm0 htemp hH0 hlam hsol hdat hH_init (le_trans ha hs.1)
        have hrt_le : Real.sqrt lam ≤ lam := by
          have h1 : Real.sqrt lam ^ 2 ≤ lam ^ 2 := by rw [Real.sq_sqrt hlam_pos.le]; nlinarith
          nlinarith [Real.sqrt_nonneg lam]
        exact le_trans hb.2.2.1 (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlam_pos) hrt_le)
      have hq_le : (∫ s in Icc a t, ∫ yw : Torus1 × Vec3, |qF s yw|) ≤ CK * Real.sqrt T * Real.sqrt δ := by
        have h1 := integral_abs_le_CK_sqrt hp qF hsol hqF_meas
          (fun s yw => by
            dsimp [qF]; rw [abs_mul]
            calc |posPartDeriv (G yw.2) (f s yw)| * |Q (fun u => f s (yw.1, u)) yw.2|
                ≤ 1 * |Q (fun u => f s (yw.1, u)) yw.2| :=
                  mul_le_mul_of_nonneg_right (abs_posPartDeriv_le_one _ _) (abs_nonneg _)
              _ = |Q (fun u => f s (yw.1, u)) yw.2| := one_mul _)
          ha hat hCK hδ hK_f hD
        rwa [hta] at h1
      have hdiff_le := (abs_sub_le_iff.mp hxt).1
      have hsum_eq : T * (1 + R0) * (1 + max temp 2) * (H0 + 1) / Real.sqrt lam +
          2 * (H0 + 1) / Real.sqrt lam =
          (T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam := by ring
      dsimp [BF]; linarith
    · exact Eventually.of_forall fun _ h => absurd h hv

/-! ### 7. Large-velocity and bounded-velocity contraction lemmas + Proposition 3.6 -/

/-- **Large-velocity contraction (`‖v‖ ≥ R₀`)** in Proposition 3.6 (`prop:contr`). -/
lemma prop_contr_large_vel
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 η Cp T0 c0 CK T R0 δ : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hCp : 0 < Cp)
    (hZ4_spec : ∀ (F : Vec3 → ℝ), Measurable F → (∀ v, 0 ≤ F v) → weightedSupENNVel p F < ⊤ →
      ∀ v : Vec3, ang v ^ p * Qplus F F v ≤ weightedNormVel p F *
        ((1 - η) * nu F v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w))
    (hT0 : 1 ≤ T0) (hc0 : 0 < c0) (hCK : 0 < CK)
    (hT_ge : T0 ≤ T) (hT_exp : Real.exp (-c0 * T) ≤ 1 / 8)
    (hR0 : 1 ≤ R0) (hδ : 0 < δ)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    (hloss_f : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ∀ a' T' : ℝ, 0 ≤ a' → T0 ≤ T' →
        c0 * ang xv.2 * T' ≤ ∫ s in Icc a' (a' + T'), nu (fun w => f s ((shift1D s xv).1, w)) xv.2)
    (hK_f : ∀ a' b' : ℝ, 0 ≤ a' → 1 ≤ b' - a' →
      collisionImbalance1D f a' b' ≤
        ENNReal.ofReal (CK * Real.sqrt (b' - a')) * (∫⁻ s in Icc a' b', dissipation1D (f s)) ^ (1 / 2 : ℝ))
    {t : ℝ} (htT : T ≤ t)
    (hD : (∫⁻ s in Icc (t - T) t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    let a := t - T
    let mbar := sSup ((fun s => weightedNorm1D p (f s)) '' Icc a t)
    let E0 := m0 * (1 + 3 * temp)
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, R0 ≤ ‖xv.2‖ →
      ang xv.2 ^ p * f t (shift1D t xv) ≤
        mbar * (1 - (7 / 8 : ℝ) * η +
          Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
            (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ)) := by
  intro a mbar E0
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hT1 : 1 ≤ T := le_trans hT0 hT_ge
  have hat : a ≤ t := by dsimp [a]; linarith
  have hta : t - a = T := by dsimp [a]; ring
  obtain ⟨Mt, hMt_nn, hMt⟩ := hsol.bounded_on_Icc t (by linarith)
  have hbdd : BddAbove ((fun s => weightedNorm1D p (f s)) '' Icc a t) := by
    refine ⟨Mt, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMt s ⟨le_trans ha hs.1, hs.2⟩)
    rwa [ENNReal.toReal_ofReal hMt_nn] at h2
  have hmbar_nn : 0 ≤ mbar := le_trans ENNReal.toReal_nonneg (le_csSup hbdd ⟨a, ⟨le_rfl, hat⟩, rfl⟩)
  have hbd_mbar : ∀ s ∈ Icc a t, weightedSupENN1D p (f s) ≤ ENNReal.ofReal mbar := by
    intro s hs
    have hfin : weightedSupENN1D p (f s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMt s ⟨le_trans ha hs.1, hs.2⟩)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hflux_ae := flux_large_ae hZ2 hZ4 hp hm0 htemp hH0 hη0 hCK hT1 hR0 hδ ha hta
    hsol hdat hH_init (hK_f a t ha (by linarith)) hD
  have hya_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ p * f a (shift1D a xv) ≤ mbar := by
    have hfa_ae : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ang yw.2 ^ p * f a yw ≤ mbar := by
      filter_upwards [ae_le_essSup (f := fun yw : Torus1 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f a yw|)) (μ := volume)]
        with yw hyw
      rw [abs_of_nonneg (hsol.nonneg a ha yw)] at hyw
      exact (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hyw (hbd_mbar a ⟨le_rfl, hat⟩))
    filter_upwards [(shift1D_measurePreserving a).quasiMeasurePreserving.ae hfa_ae] with xv hxv
    simpa [shift1D] using hxv
  filter_upwards [hsol.mild_eq, hloss_f, hya_ae, ae_char_slice_mbar hp ha hat hmbar_nn hsol hbd_mbar, hflux_ae]
    with xv hmild hloss hya ⟨hy_ae, hslice_ae⟩ hflux hv_large
  obtain ⟨hN_int, hNy_int, hP_int, hy_eq⟩ := char_intervalIntegrable_of_mbar hp ha hat hmbar_nn hsol hmild hy_ae hslice_ae
  let N : ℝ → ℝ := fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2
  let y : ℝ → ℝ := fun s => ang xv.2 ^ p * f s (shift1D s xv)
  let P : ℝ → ℝ := fun s => ang xv.2 ^ p * Qplus (fun w => f s ((shift1D s xv).1, w))
      (fun w => f s ((shift1D s xv).1, w)) xv.2
  let h : ℝ → ℝ := fun s => Cp * mbar *
      ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w}, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
  have hh_meas : Measurable h := by
    have hSm : MeasurableSet {w : Vec3 | η * ang xv.2 ≤ ang w} :=
      measurableSet_le measurable_const measurable_ang
    have hrew : h = fun s => Cp * mbar *
        ∫ w : Vec3, {w : Vec3 | η * ang xv.2 ≤ ang w}.indicator
          (fun w => |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) w := by
      ext s; dsimp [h]; rw [integral_indicator hSm]
    rw [hrew]
    have h1 : Measurable (fun p : ℝ × Vec3 => |p.2 0 - xv.2 0| * f p.1 ((shift1D p.1 xv).1, p.2)) :=
      (continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul
        (hsol.meas.comp (measurable_fst.prodMk (((measurable_shift1D_x xv).comp measurable_fst).prodMk measurable_snd)))
    have heq : (fun p : ℝ × Vec3 => {w : Vec3 | η * ang xv.2 ≤ ang w}.indicator
        (fun w => |w 0 - xv.2 0| * f p.1 ((shift1D p.1 xv).1, w)) p.2) =
        (Set.univ ×ˢ {w : Vec3 | η * ang xv.2 ≤ ang w}).indicator
          (fun p : ℝ × Vec3 => |p.2 0 - xv.2 0| * f p.1 ((shift1D p.1 xv).1, p.2)) := by
      ext p; by_cases hp' : p.2 ∈ {w : Vec3 | η * ang xv.2 ≤ ang w} <;> simp [hp']
    exact measurable_const.mul ((by rw [heq]; exact h1.indicator (MeasurableSet.univ.prod hSm)) :
      Measurable (fun p : ℝ × Vec3 => {w : Vec3 | η * ang xv.2 ≤ ang w}.indicator
        (fun w => |w 0 - xv.2 0| * f p.1 ((shift1D p.1 xv).1, w)) p.2)).stronglyMeasurable.integral_prod_right.measurable
  have hdom_w : Integrable (fun w : Vec3 => (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul _
  set CN : ℝ := ∫ w : Vec3, (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))
  have hh_int : IntervalIntegrable h volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := Cp * mbar * |CN|) (hs := measure_Icc_lt_top.ne)).mono'
      hh_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae] with s hs hsm
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hh0 : 0 ≤ h s := mul_nonneg (mul_nonneg hCp.le hmbar_nn)
      (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))
    rw [Real.norm_of_nonneg hh0]
    have hfs_meas : Measurable (fun w => f s ((shift1D s xv).1, w)) :=
      hsol.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hf_ae : ∀ᵐ w : Vec3 ∂volume, f s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift1D s xv).1, w)|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
      have h1 : ang w ^ p * f s ((shift1D s xv).1, w) ≤ mbar :=
        (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hw hsm)
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
    have hint_w : Integrable (fun w : Vec3 => |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) volume := by
      refine hdom_w.mono' ((continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)).mul hfs_meas).aestronglyMeasurable ?_
      filter_upwards [hf_ae] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))]
      have hdiff : |w 0 - xv.2 0| ≤ 2 * ang xv.2 * ang w := by
        have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
        rw [h1]
        exact le_trans (PiLp.norm_apply_le (w - xv.2) 0) (by rw [norm_sub_rev]; exact norm_sub_le_two_ang_mul xv.2 w)
      have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
        rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
      calc |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
          ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
            mul_le_mul hdiff hw (hsol.nonneg s hs0 _) (by have := ang_pos xv.2; have := ang_pos w; positivity)
        _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
        _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
    have hle_dom : (∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w},
        |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) ≤ CN := by
      calc (∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w}, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w))
          ≤ ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w) :=
            setIntegral_le_integral hint_w (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))
        _ ≤ CN := by
            refine integral_mono_ae hint_w hdom_w ?_
            filter_upwards [hf_ae] with w hw
            have hdiff : |w 0 - xv.2 0| ≤ 2 * ang xv.2 * ang w := by
              have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
              rw [h1]
              exact le_trans (PiLp.norm_apply_le (w - xv.2) 0) (by rw [norm_sub_rev]; exact norm_sub_le_two_ang_mul xv.2 w)
            have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
              rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
            calc |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
                ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
                  mul_le_mul hdiff hw (hsol.nonneg s hs0 _) (by have := ang_pos xv.2; have := ang_pos w; positivity)
              _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
              _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
    dsimp [h]
    exact mul_le_mul_of_nonneg_left (le_trans hle_dom (le_abs_self CN)) (mul_nonneg hCp.le hmbar_nn)
  have hP_bd : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), P s ≤ ((1 - η) * mbar) * N s + h s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae] with s hs hsm
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_meas : Measurable (fun w => f s ((shift1D s xv).1, w)) :=
      hsol.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hnm_le : weightedNormVel p (fun w => f s ((shift1D s xv).1, w)) ≤ mbar := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm
      rwa [ENNReal.toReal_ofReal hmbar_nn] at h1
    have hz := hZ4_spec (fun w => f s ((shift1D s xv).1, w)) hfs_meas
      (fun w => hsol.nonneg s hs0 _) (lt_of_le_of_lt hsm ENNReal.ofReal_lt_top) xv.2
    have hN0 : 0 ≤ N s := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _)
    have hflux0 : 0 ≤ ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w},
        |w 0 - xv.2 0| * f s ((shift1D s xv).1, w) :=
      integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _)
    have hstep := mul_le_mul_of_nonneg_right hnm_le (show 0 ≤ (1 - η) * N s +
        Cp * ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w}, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w) by nlinarith)
    dsimp [P, N, h] at hz hstep ⊢; linarith
  have hduh := duhamel_ineq_ac hat (show 0 ≤ (1 - η) * mbar by nlinarith)
    (fun τ hτ => integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans ha hτ.1) _))
    (fun τ hτ => mul_nonneg (mul_nonneg hCp.le hmbar_nn)
      (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg τ (le_trans ha hτ.1) _)))
    hN_int hP_int hNy_int hh_int hy_eq hP_bd
  have hloss_at : c0 * T ≤ ∫ τ in a..t, N τ := by
    have hl := hloss a T ha hT_ge
    rw [show a + T = t by dsimp [a]; ring] at hl
    rw [intervalIntegral.integral_of_le hat, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h1 : c0 * T ≤ c0 * ang xv.2 * T :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc0.le (one_le_ang xv.2)) (by linarith)
    exact le_trans h1 hl
  have hexp_le : Real.exp (-(∫ τ in a..t, N τ)) ≤ 1 / 8 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hT_exp
  have hh_eval : (∫ τ in a..t, h τ) ≤ Cp * mbar *
      (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 + (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) := by
    dsimp [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hat,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact mul_le_mul_of_nonneg_left (hflux hv_large) (mul_nonneg hCp.le hmbar_nn)
  have hya_term : y a * Real.exp (-(∫ τ in a..t, N τ)) +
      (1 - η) * mbar * (1 - Real.exp (-(∫ τ in a..t, N τ))) ≤ mbar * (1 - (7 / 8 : ℝ) * η) := by
    have h1 := mul_le_mul_of_nonneg_right hya (Real.exp_pos (-(∫ τ in a..t, N τ))).le
    have h2 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hη0.le hmbar_nn)
    nlinarith
  change y t ≤ y a * Real.exp (-(∫ τ in a..t, N τ)) +
    (1 - η) * mbar * (1 - Real.exp (-(∫ τ in a..t, N τ))) + ∫ τ in a..t, h τ at hduh
  dsimp [y] at hduh hya_term ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- **Bounded-velocity contraction (`‖v‖ ≤ R₀`)** in Proposition 3.6 (`prop:contr`). -/
lemma prop_contr_bdd_vel
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m0 temp H0 η Cp T0 c0 CK T R0 lam θ δ : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hCp : 0 < Cp)
    (hZ4_spec : ∀ (F : Vec3 → ℝ), Measurable F → (∀ v, 0 ≤ F v) → weightedSupENNVel p F < ⊤ →
      ∀ v : Vec3, ang v ^ p * Qplus F F v ≤ weightedNormVel p F *
        ((1 - η) * nu F v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w))
    (hT0 : 1 ≤ T0) (hc0 : 0 < c0) (hCK : 0 < CK)
    (hT_ge : T0 ≤ T) (hT_exp : Real.exp (-c0 * T) ≤ 1 / 8)
    (hR0 : 1 ≤ R0)
    (hlam : max 4 (2 + |Real.log (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))|) ≤ lam)
    (hθ : 0 < θ) (hδ : 0 < δ)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    (hloss_f : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ∀ a' T' : ℝ, 0 ≤ a' → T0 ≤ T' →
        c0 * ang xv.2 * T' ≤ ∫ s in Icc a' (a' + T'), nu (fun w => f s ((shift1D s xv).1, w)) xv.2)
    (hK_f : ∀ a' b' : ℝ, 0 ≤ a' → 1 ≤ b' - a' →
      collisionImbalance1D f a' b' ≤
        ENNReal.ofReal (CK * Real.sqrt (b' - a')) * (∫⁻ s in Icc a' b', dissipation1D (f s)) ^ (1 / 2 : ℝ))
    {t : ℝ} (htT : T ≤ t)
    (hD : (∫⁻ s in Icc (t - T) t, dissipation1D (f s)) ≤ ENNReal.ofReal δ) :
    let a := t - T
    let mbar := sSup ((fun s => weightedNorm1D p (f s)) '' Icc a t)
    let E0 := m0 * (1 + 3 * temp)
    let CG := 4 * temp * Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
    let CGG := (Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))) *
        ((1 + R0) * ∫ w : Vec3, ang w * sqrtMaxw m0 temp lam w)
    let Bf := T * (1 + R0) * E0 + m0 + (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
    let BF := (T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ‖xv.2‖ ≤ R0 →
      ang xv.2 ^ p * f t (shift1D t xv) ≤
        mbar * (1 - (7 / 8 : ℝ) * η +
          12 * Real.pi * T * angR R0 ^ p * CG * θ + Cp * BF) +
        (T * angR R0 ^ p * CGG + 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) * Bf) := by
  intro a mbar E0 CG CGG Bf BF
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hT1 : 1 ≤ T := le_trans hT0 hT_ge
  have hat : a ≤ t := by dsimp [a]; linarith
  have hta : t - a = T := by dsimp [a]; ring
  have hCG_pos : 0 < CG := by dsimp [CG]; positivity
  let G : Vec3 → ℝ := sqrtMaxw m0 temp lam
  let F : ℝ → Torus1 × Vec3 → ℝ := fun s yw => max (f s yw - G yw.2) 0
  have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
  have hG_nn : ∀ v, 0 ≤ G v := fun v => by unfold G sqrtMaxw; positivity
  have hF_meas : Measurable (Function.uncurry F) :=
    (hsol.meas.sub (hG_meas.comp (measurable_snd.comp measurable_snd))).max measurable_const
  have hF_nn : ∀ s ≥ 0, ∀ yw, 0 ≤ F s yw := fun _ _ _ => le_max_right _ _
  obtain ⟨hG_Q, _, hG_int⟩ := sqrtMaxw_Qplus_and_bound (lam := lam) hp hm0 htemp
  have hCGG_nn : 0 ≤ CGG := by
    dsimp [CGG]
    exact mul_nonneg (by positivity) (mul_nonneg (by linarith)
      (integral_nonneg fun w => mul_nonneg (ang_pos w).le (hG_nn w)))
  obtain ⟨Mt, hMt_nn, hMt⟩ := hsol.bounded_on_Icc t (by linarith)
  have hbdd : BddAbove ((fun s => weightedNorm1D p (f s)) '' Icc a t) := by
    refine ⟨Mt, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMt s ⟨le_trans ha hs.1, hs.2⟩)
    rwa [ENNReal.toReal_ofReal hMt_nn] at h2
  have hmbar_nn : 0 ≤ mbar := le_trans ENNReal.toReal_nonneg (le_csSup hbdd ⟨a, ⟨le_rfl, hat⟩, rfl⟩)
  have hbd_mbar : ∀ s ∈ Icc a t, weightedSupENN1D p (f s) ≤ ENNReal.ofReal mbar := by
    intro s hs
    have hfin : weightedSupENN1D p (f s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMt s ⟨le_trans ha hs.1, hs.2⟩)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hflux_f_ae := flux_f_bdd_ae hZ2 hZ4 hp hm0 htemp hH0 hCK hT1 hR0 hδ ha hta
    hsol hdat hH_init (hK_f a t ha (by linarith)) hD
  have hflux_F_ae := flux_F_bdd_ae hZ2 hZ4 hp hm0 htemp hH0 hCK hT1 hR0 hlam hδ ha hta
    hsol hdat hH_init (hK_f a t ha (by linarith)) hD
  have hya_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ p * f a (shift1D a xv) ≤ mbar := by
    have hfa_ae : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ang yw.2 ^ p * f a yw ≤ mbar := by
      filter_upwards [ae_le_essSup (f := fun yw : Torus1 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f a yw|)) (μ := volume)]
        with yw hyw
      rw [abs_of_nonneg (hsol.nonneg a ha yw)] at hyw
      exact (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hyw (hbd_mbar a ⟨le_rfl, hat⟩))
    filter_upwards [(shift1D_measurePreserving a).quasiMeasurePreserving.ae hfa_ae] with xv hxv
    simpa [shift1D] using hxv
  filter_upwards [hsol.mild_eq, hloss_f, hya_ae,
      ae_char_slice_mbar hp ha hat hmbar_nn hsol hbd_mbar,
      ae_char_Qplus_split (lam := lam) hp hm0 htemp ha hat hmbar_nn hsol hbd_mbar,
      hflux_f_ae, hflux_F_ae]
    with xv hmild hloss hya ⟨hy_ae, hslice_ae⟩ hsplit_ae hflux_f hflux_F hv_bdd
  obtain ⟨hN_int, hNy_int, hP_int, hy_eq⟩ := char_intervalIntegrable_of_mbar hp ha hat hmbar_nn hsol hmild hy_ae hslice_ae
  let N : ℝ → ℝ := fun s => nu (fun w => f s ((shift1D s xv).1, w)) xv.2
  let y : ℝ → ℝ := fun s => ang xv.2 ^ p * f s (shift1D s xv)
  let P : ℝ → ℝ := fun s => ang xv.2 ^ p * Qplus (fun w => f s ((shift1D s xv).1, w))
      (fun w => f s ((shift1D s xv).1, w)) xv.2
  let ff : ℝ → ℝ := fun s => ∫ w : Vec3, |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
  let fF : ℝ → ℝ := fun s => ∫ w : Vec3, |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)
  let h : ℝ → ℝ := fun s =>
    angR R0 ^ p * CGG + (12 * Real.pi * angR R0 ^ p * CG * θ) * mbar +
    (2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ)) * ff s + (Cp * mbar) * fF s
  have hang_v_le : ang xv.2 ^ p ≤ angR R0 ^ p := by
    have h1 : ang xv.2 ≤ angR R0 := by
      unfold ang angR; exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg xv.2])
    exact Real.rpow_le_rpow (ang_pos xv.2).le h1 (by linarith)
  have hff_meas : Measurable ff :=
    ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul
      (hsol.meas.comp (measurable_fst.prodMk (((measurable_shift1D_x xv).comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right.measurable
  have hfF_meas : Measurable fF :=
    ((continuous_abs.measurable.comp (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).sub measurable_const)).mul
      (hF_meas.comp (measurable_fst.prodMk (((measurable_shift1D_x xv).comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right.measurable
  have hdom_w : Integrable (fun w : Vec3 => (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul _
  set CN : ℝ := ∫ w : Vec3, (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))
  have hff_bd : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), 0 ≤ ff s ∧ ff s ≤ CN ∧ 0 ≤ fF s ∧ fF s ≤ ff s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae] with s hs hsm
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_m : Measurable (fun w => f s ((shift1D s xv).1, w)) :=
      hsol.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hFs_m : Measurable (fun w => F s ((shift1D s xv).1, w)) :=
      hF_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hf_ae : ∀ᵐ w : Vec3 ∂volume, f s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift1D s xv).1, w)|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
      have h1 : ang w ^ p * f s ((shift1D s xv).1, w) ≤ mbar :=
        (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hw hsm)
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
    have hint_f : Integrable (fun w : Vec3 => |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) volume := by
      refine hdom_w.mono' ((continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)).mul hfs_m).aestronglyMeasurable ?_
      filter_upwards [hf_ae] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))]
      have hdiff : |w 0 - xv.2 0| ≤ 2 * ang xv.2 * ang w := by
        have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
        rw [h1]
        exact le_trans (PiLp.norm_apply_le (w - xv.2) 0) (by rw [norm_sub_rev]; exact norm_sub_le_two_ang_mul xv.2 w)
      have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
        rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
      calc |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
          ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
            mul_le_mul hdiff hw (hsol.nonneg s hs0 _) (by have := ang_pos xv.2; have := ang_pos w; positivity)
        _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
        _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
    have hFle : ∀ w : Vec3, F s ((shift1D s xv).1, w) ≤ f s ((shift1D s xv).1, w) := fun w =>
      max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _)
    have hint_F : Integrable (fun w : Vec3 => |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) volume :=
      hint_f.mono' ((continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)).mul hFs_m).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nn s hs0 _))]
          exact mul_le_mul_of_nonneg_left (hFle w) (abs_nonneg _))
    refine ⟨integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _), ?_,
            integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF_nn s hs0 _),
            integral_mono hint_F hint_f fun w => mul_le_mul_of_nonneg_left (hFle w) (abs_nonneg _)⟩
    refine integral_mono_ae hint_f hdom_w ?_
    filter_upwards [hf_ae] with w hw
    have hdiff : |w 0 - xv.2 0| ≤ 2 * ang xv.2 * ang w := by
      have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
      rw [h1]
      exact le_trans (PiLp.norm_apply_le (w - xv.2) 0) (by rw [norm_sub_rev]; exact norm_sub_le_two_ang_mul xv.2 w)
    have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
    calc |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
        ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
          mul_le_mul hdiff hw (hsol.nonneg s hs0 _) (by have := ang_pos xv.2; have := ang_pos w; positivity)
      _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
      _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
  have hff_int : IntervalIntegrable ff volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := |CN|) (hs := measure_Icc_lt_top.ne)).mono' hff_meas.aestronglyMeasurable ?_
    filter_upwards [hff_bd] with s ⟨h0, hle, _, _⟩
    rw [Real.norm_of_nonneg h0]; exact le_trans hle (le_abs_self CN)
  have hfF_int : IntervalIntegrable fF volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := |CN|) (hs := measure_Icc_lt_top.ne)).mono' hfF_meas.aestronglyMeasurable ?_
    filter_upwards [hff_bd] with s ⟨_, hle, hF0, hFle⟩
    rw [Real.norm_of_nonneg hF0]; exact le_trans hFle (le_trans hle (le_abs_self CN))
  have hh_int : IntervalIntegrable h volume a t :=
    ((intervalIntegrable_const.add intervalIntegrable_const).add (hff_int.const_mul _)).add (hfF_int.const_mul _)
  have hP_bd : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), P s ≤ ((1 - η) * mbar) * N s + h s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae, hsplit_ae] with s hs hsm hsp
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_m : Measurable (fun w => f s ((shift1D s xv).1, w)) :=
      hsol.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hFs_m : Measurable (fun w => F s ((shift1D s xv).1, w)) :=
      hF_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    -- (i) `Qplus G G xv.2 ≤ CGG`
    have hGG_le : Qplus G G xv.2 ≤ CGG := by
      rw [hG_Q xv.2]
      have hGv : G xv.2 ≤ Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) := by
        rw [show G xv.2 = sqrtMaxw m0 temp lam xv.2 from rfl, sqrtMaxw_eq_const_exp hm0 htemp xv.2]
        have hexp : Real.exp (-‖xv.2‖ ^ 2 / (4 * temp)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hc_nn : 0 ≤ Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) := by positivity
        nlinarith
      have hnu_G : nu G xv.2 ≤ (1 + R0) * ∫ w : Vec3, ang w * G w := by
        rw [← integral_const_mul]
        have hpt : ∀ w : Vec3, ‖xv.2 - w‖ * G w ≤ (1 + R0) * (ang w * G w) := by
          intro w
          have htri : ‖xv.2 - w‖ ≤ ‖xv.2‖ + ‖w‖ := norm_sub_le _ _
          have h1 : ‖w‖ ≤ ang w := norm_le_ang w
          have h2 : 1 ≤ ang w := one_le_ang w
          have h3 : ‖xv.2 - w‖ ≤ (1 + R0) * ang w := by nlinarith
          calc ‖xv.2 - w‖ * G w ≤ ((1 + R0) * ang w) * G w := mul_le_mul_of_nonneg_right h3 (hG_nn w)
            _ = (1 + R0) * (ang w * G w) := by ring
        have hint_nu : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * G w) volume :=
          (hG_int.const_mul _).mono' ((measurable_const.sub measurable_id).norm.mul hG_meas).aestronglyMeasurable
            (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hG_nn w))]; exact hpt w)
        exact integral_mono hint_nu (hG_int.const_mul _) hpt
      exact mul_le_mul hGv hnu_G (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hG_nn w)) (by positivity)
    -- (ii) `(QplusENN (F s x_s) G xv.2).toReal ≤ CG * (6 * π * θ * mbar + θ^(-2) * ff s)`
    have hFG_le : (QplusENN (fun w => F s ((shift1D s xv).1, w)) G xv.2).toReal ≤
        CG * (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s) := by
      have hcarl := carleman_FG_bound (lam := lam) hZ5 hm0 htemp hFs_m (fun w => hF_nn s hs0 _) xv.2
      dsimp only at hcarl
      let S1 : Set Vec3 := {w : Vec3 | |w 0 - xv.2 0| < θ}
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_lt (continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)) measurable_const
      have hf_ae : ∀ᵐ w : Vec3 ∂volume, f s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
        filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift1D s xv).1, w)|)) (μ := volume)]
          with w hw
        rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
        have h1 : ang w ^ p * f s ((shift1D s xv).1, w) ≤ mbar :=
          (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hw hsm)
        have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hS1_bd : (∫⁻ w in S1, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖) ≤
          ENNReal.ofReal (6 * Real.pi * θ * mbar) := by
        have hle1 : (∫⁻ w in S1, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖) ≤
            ∫⁻ w in S1, ENNReal.ofReal mbar * (ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖xv.2 - w‖) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hf_ae] with w hw
          have hFw : F s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) :=
            le_trans (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _)) hw
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← ENNReal.ofReal_mul hmbar_nn]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hFw) zero_le
        calc (∫⁻ w in S1, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖)
            ≤ ENNReal.ofReal mbar * ∫⁻ w in S1, ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖xv.2 - w‖ := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact hle1
          _ ≤ ENNReal.ofReal mbar * ENNReal.ofReal (6 * Real.pi * θ) := by
              gcongr; exact inv_norm_slab_bound hp hθ xv.2
          _ = ENNReal.ofReal (6 * Real.pi * θ * mbar) := by
              rw [← ENNReal.ofReal_mul hmbar_nn]; congr 1; ring
      have hS2_bd : (∫⁻ w in S1ᶜ, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖) ≤
          ENNReal.ofReal (θ ^ (-2 : ℝ) * ff s) := by
        have hint_f : Integrable (fun w : Vec3 => |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) volume := by
          refine hdom_w.mono' ((continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)).mul hfs_m).aestronglyMeasurable ?_
          filter_upwards [hf_ae] with w hw
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))]
          have hdiff : |w 0 - xv.2 0| ≤ 2 * ang xv.2 * ang w := by
            have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
            rw [h1]
            exact le_trans (PiLp.norm_apply_le (w - xv.2) 0) (by rw [norm_sub_rev]; exact norm_sub_le_two_ang_mul xv.2 w)
          have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
            rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
          calc |w 0 - xv.2 0| * f s ((shift1D s xv).1, w)
              ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
                mul_le_mul hdiff hw (hsol.nonneg s hs0 _) (by have := ang_pos xv.2; have := ang_pos w; positivity)
            _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
            _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
        have hle2 : (∫⁻ w in S1ᶜ, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖) ≤
            ∫⁻ w : Vec3, ENNReal.ofReal (θ ^ (-2 : ℝ) * (|w 0 - xv.2 0| * f s ((shift1D s xv).1, w))) := by
          rw [← lintegral_indicator hS1_meas.compl]
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ S1ᶜ
          · rw [Set.indicator_of_mem hw]
            have hθ_le : θ ≤ |w 0 - xv.2 0| := le_of_not_gt hw
            have hnorm_ge : θ ≤ ‖xv.2 - w‖ := by
              have h1 : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
              rw [h1] at hθ_le
              rw [norm_sub_rev]
              exact le_trans hθ_le (PiLp.norm_apply_le (w - xv.2) 0)
            have hnorm_pos : 0 < ‖xv.2 - w‖ := lt_of_lt_of_le hθ hnorm_ge
            have hdiv_le : F s ((shift1D s xv).1, w) / ‖xv.2 - w‖ ≤
                θ ^ (-2 : ℝ) * (|w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) := by
              have hFw : F s ((shift1D s xv).1, w) ≤ f s ((shift1D s xv).1, w) :=
                max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _)
              have hinv : (‖xv.2 - w‖)⁻¹ ≤ θ ^ (-2 : ℝ) * |w 0 - xv.2 0| := by
                have hpow : θ ^ (-2 : ℝ) = (θ ^ 2)⁻¹ := by
                  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, sq]
                rw [hpow, inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hnorm_pos (by positivity)]
                nlinarith
              calc F s ((shift1D s xv).1, w) / ‖xv.2 - w‖
                  = F s ((shift1D s xv).1, w) * (‖xv.2 - w‖)⁻¹ := div_eq_mul_inv _ _
                _ ≤ f s ((shift1D s xv).1, w) * (θ ^ (-2 : ℝ) * |w 0 - xv.2 0|) :=
                    mul_le_mul hFw hinv (inv_nonneg.mpr hnorm_pos.le) (hsol.nonneg s hs0 _)
                _ = θ ^ (-2 : ℝ) * (|w 0 - xv.2 0| * f s ((shift1D s xv).1, w)) := by ring
            rw [← ENNReal.ofReal_div_of_pos hnorm_pos]
            exact ENNReal.ofReal_le_ofReal hdiv_le
          · rw [Set.indicator_of_notMem hw]; exact bot_le
        refine le_trans hle2 ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_f.const_mul _)
          (Eventually.of_forall fun w => mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _))),
            integral_const_mul]
      have hff0 : 0 ≤ ff s := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg s hs0 _)
      have hsplit_int : (∫⁻ w : Vec3, ENNReal.ofReal (F s ((shift1D s xv).1, w)) / ENNReal.ofReal ‖xv.2 - w‖) ≤
          ENNReal.ofReal (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s) := by
        rw [← lintegral_add_compl _ hS1_meas]
        calc _ ≤ ENNReal.ofReal (6 * Real.pi * θ * mbar) + ENNReal.ofReal (θ ^ (-2 : ℝ) * ff s) :=
              add_le_add hS1_bd hS2_bd
          _ = ENNReal.ofReal (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      have htot : QplusENN (fun w => F s ((shift1D s xv).1, w)) G xv.2 ≤
          ENNReal.ofReal (CG * (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s)) := by
        calc QplusENN (fun w => F s ((shift1D s xv).1, w)) G xv.2
            ≤ ENNReal.ofReal CG * ENNReal.ofReal (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s) :=
              le_trans hcarl (by gcongr)
          _ = ENNReal.ofReal (CG * (6 * Real.pi * θ * mbar + θ ^ (-2 : ℝ) * ff s)) :=
              (ENNReal.ofReal_mul hCG_pos.le).symm
      have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rwa [ENNReal.toReal_ofReal (by positivity)] at htoR
    -- (iii) `ang xv.2 ^ p * Qplus (F s x_s) (F s x_s) xv.2 ≤ (1 - η) * mbar * N s + Cp * mbar * fF s`
    have hFF_le : ang xv.2 ^ p * Qplus (fun w => F s ((shift1D s xv).1, w))
        (fun w => F s ((shift1D s xv).1, w)) xv.2 ≤ (1 - η) * mbar * N s + Cp * mbar * fF s := by
      have hF_bd : weightedSupENNVel p (fun w => F s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal mbar := by
        refine le_trans (essSup_mono_ae (Eventually.of_forall fun w => ?_)) hsm
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (hF_nn s hs0 _), abs_of_nonneg (hsol.nonneg s hs0 _)]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _))
          (Real.rpow_nonneg (ang_pos w).le p)
      have hnm_le : weightedNormVel p (fun w => F s ((shift1D s xv).1, w)) ≤ mbar := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_bd
        rwa [ENNReal.toReal_ofReal hmbar_nn] at h1
      have hz := hZ4_spec (fun w => F s ((shift1D s xv).1, w)) hFs_m (fun w => hF_nn s hs0 _)
        (lt_of_le_of_lt hF_bd ENNReal.ofReal_lt_top) xv.2
      have hf_ae : ∀ᵐ w : Vec3 ∂volume, f s ((shift1D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
        filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift1D s xv).1, w)|)) (μ := volume)]
          with w hw
        rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
        have h1 : ang w ^ p * f s ((shift1D s xv).1, w) ≤ mbar :=
          (ENNReal.ofReal_le_ofReal_iff hmbar_nn).mp (le_trans hw hsm)
        have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hint_nu_f : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)) volume := by
        refine hdom_w.mono' ((measurable_const.sub measurable_id).norm.mul hfs_m).aestronglyMeasurable ?_
        filter_upwards [hf_ae] with w hw
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))]
        have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
          rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
        calc ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)
            ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
              mul_le_mul (norm_sub_le_two_ang_mul xv.2 w) hw (hsol.nonneg s hs0 _)
                (by have := ang_pos xv.2; have := ang_pos w; positivity)
          _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
          _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
      have hnu_le : nu (fun w => F s ((shift1D s xv).1, w)) xv.2 ≤ N s := by
        have hint_nu_F : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * F s ((shift1D s xv).1, w)) volume :=
          hint_nu_f.mono' ((measurable_const.sub measurable_id).norm.mul hFs_m).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hF_nn s hs0 _))]
              exact mul_le_mul_of_nonneg_left (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _)) (norm_nonneg _))
        exact integral_mono hint_nu_F hint_nu_f fun w =>
          mul_le_mul_of_nonneg_left (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _)) (norm_nonneg _)
      have hint_fF : Integrable (fun w : Vec3 => |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) volume := by
        refine hint_nu_f.mono' ((continuous_abs.measurable.comp ((EuclideanSpace.proj 0).continuous.measurable.sub measurable_const)).mul hFs_m).aestronglyMeasurable
          (Eventually.of_forall fun w => by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nn s hs0 _))]
            have h1 : |w 0 - xv.2 0| ≤ ‖xv.2 - w‖ := by
              have : |w 0 - xv.2 0| = |(w - xv.2) 0| := rfl
              rw [this, norm_sub_rev]; exact PiLp.norm_apply_le (w - xv.2) 0
            exact mul_le_mul h1 (max_le (by linarith [hG_nn w]) (hsol.nonneg s hs0 _))
              (hF_nn s hs0 _) (norm_nonneg _))
      have hflux_sub : (∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w},
          |w 0 - xv.2 0| * F s ((shift1D s xv).1, w)) ≤ fF s :=
        setIntegral_le_integral hint_fF (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF_nn s hs0 _))
      have hN0 : 0 ≤ N s := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _)
      have hfF0 : 0 ≤ fF s := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF_nn s hs0 _)
      have hbr_le : (1 - η) * nu (fun w => F s ((shift1D s xv).1, w)) xv.2 +
          Cp * ∫ w in {w : Vec3 | η * ang xv.2 ≤ ang w}, |w 0 - xv.2 0| * F s ((shift1D s xv).1, w) ≤
          (1 - η) * N s + Cp * fF s := by nlinarith
      calc ang xv.2 ^ p * Qplus (fun w => F s ((shift1D s xv).1, w))
              (fun w => F s ((shift1D s xv).1, w)) xv.2
          ≤ weightedNormVel p (fun w => F s ((shift1D s xv).1, w)) * ((1 - η) * N s + Cp * fF s) :=
            le_trans hz (mul_le_mul_of_nonneg_left hbr_le ENNReal.toReal_nonneg)
        _ ≤ mbar * ((1 - η) * N s + Cp * fF s) := mul_le_mul_of_nonneg_right hnm_le (by nlinarith)
        _ = (1 - η) * mbar * N s + Cp * mbar * fF s := by ring
    have hang_nn : 0 ≤ ang xv.2 ^ p := Real.rpow_nonneg (ang_pos xv.2).le p
    have hsp' := mul_le_mul_of_nonneg_left hsp hang_nn
    have h1 : ang xv.2 ^ p * Qplus G G xv.2 ≤ angR R0 ^ p * CGG :=
      mul_le_mul hang_v_le hGG_le (by rw [hG_Q]; exact mul_nonneg (hG_nn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hG_nn w)))
        (Real.rpow_nonneg (angR_pos R0).le p)
    have h2 : ang xv.2 ^ p * (2 * (QplusENN (fun w => F s ((shift1D s xv).1, w)) G xv.2).toReal) ≤
        (12 * Real.pi * angR R0 ^ p * CG * θ) * mbar +
        (2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ)) * ff s := by
      have h2a := mul_le_mul hang_v_le (mul_le_mul_of_nonneg_left hFG_le (by norm_num : (0 : ℝ) ≤ 2))
        (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (Real.rpow_nonneg (angR_pos R0).le p)
      linarith
    dsimp [P, h]; linarith
  have hh_nn : ∀ τ ∈ Icc a t, 0 ≤ h τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := le_trans ha hτ.1
    have hff0 : 0 ≤ ff τ := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hsol.nonneg τ hτ0 _)
    have hfF0 : 0 ≤ fF τ := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF_nn τ hτ0 _)
    have hR0p : 0 ≤ angR R0 ^ p := Real.rpow_nonneg (angR_pos R0).le p
    dsimp [h]
    have h1 : 0 ≤ angR R0 ^ p * CGG := mul_nonneg hR0p hCGG_nn
    have h2 : 0 ≤ (12 * Real.pi * angR R0 ^ p * CG * θ) * mbar := by positivity
    have h3 : 0 ≤ (2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ)) * ff τ := by positivity
    have h4 : 0 ≤ (Cp * mbar) * fF τ := by positivity
    linarith
  have hduh := duhamel_ineq_ac hat (show 0 ≤ (1 - η) * mbar by nlinarith)
    (fun τ hτ => integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans ha hτ.1) _))
    hh_nn hN_int hP_int hNy_int hh_int hy_eq hP_bd
  have hloss_at : c0 * T ≤ ∫ τ in a..t, N τ := by
    have hl := hloss a T ha hT_ge
    rw [show a + T = t by dsimp [a]; ring] at hl
    rw [intervalIntegral.integral_of_le hat, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h1 : c0 * T ≤ c0 * ang xv.2 * T :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc0.le (one_le_ang xv.2)) (by linarith)
    exact le_trans h1 hl
  have hexp_le : Real.exp (-(∫ τ in a..t, N τ)) ≤ 1 / 8 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hT_exp
  have hya_term : y a * Real.exp (-(∫ τ in a..t, N τ)) +
      (1 - η) * mbar * (1 - Real.exp (-(∫ τ in a..t, N τ))) ≤ mbar * (1 - (7 / 8 : ℝ) * η) := by
    have h1 := mul_le_mul_of_nonneg_right hya (Real.exp_pos (-(∫ τ in a..t, N τ))).le
    have h2 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hη0.le hmbar_nn)
    nlinarith
  have hh_eval : (∫ τ in a..t, h τ) ≤
      T * angR R0 ^ p * CGG + (12 * Real.pi * T * angR R0 ^ p * CG * θ) * mbar +
      (2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ)) * Bf + (Cp * mbar) * BF := by
    dsimp [h]
    rw [intervalIntegral.integral_add ((intervalIntegrable_const.add intervalIntegrable_const).add (hff_int.const_mul _)) (hfF_int.const_mul _),
        intervalIntegral.integral_add (intervalIntegrable_const.add intervalIntegrable_const) (hff_int.const_mul _),
        intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        smul_eq_mul, smul_eq_mul, hta,
        intervalIntegral.integral_of_le hat, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        intervalIntegral.integral_of_le hat, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hR0p : 0 ≤ angR R0 ^ p := Real.rpow_nonneg (angR_pos R0).le p
    have hm3 := mul_le_mul_of_nonneg_left (hflux_f hv_bdd) (show 0 ≤ 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) by positivity)
    have hm4 := mul_le_mul_of_nonneg_left (hflux_F hv_bdd) (mul_nonneg hCp.le hmbar_nn)
    dsimp [Bf, BF, E0]
    linarith
  change y t ≤ y a * Real.exp (-(∫ τ in a..t, N τ)) +
    (1 - η) * mbar * (1 - Real.exp (-(∫ τ in a..t, N τ))) + ∫ τ in a..t, h τ at hduh
  dsimp [y] at hduh hya_term ⊢
  linarith

/-- **Proposition 3.6 (`prop:contr`, Contraction when little entropy is dissipated):**
For `p > 6`, `m₀ > 0`, `temp > 0`, `H₀ ≥ 0`, there exist `T ≥ 1`, `δ > 0`, `η ∈ (0, 1/2)`,
and `C₂ > 0` depending only on `p, H₀, m₀, temp` such that for every mild planar solution `f`
with mean velocity `0`, moments `(m₀, 0, temp)`, and `H(f₀ | M) ≤ H₀`, and every `t ≥ T`,
if `∫_{t - T}^t 𝔇(s) ds ≤ δ`, then
`‖f(t)‖_p ≤ (1 - η / 2) sup_{s ∈ [t - T, t]} ‖f(s)‖_p + C₂`. -/
theorem prop_contr
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (_hZ6 : ZhuExpGrowthZ6)
    (p m0 temp H0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0) :
    ∃ (T δ η C2 : ℝ), 1 ≤ T ∧ 0 < δ ∧ 0 < η ∧ η < 1 / 2 ∧ 0 < C2 ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 0 temp →
        relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0 →
        ∀ t : ℝ, T ≤ t →
          (∫⁻ s in Icc (t - T) t, dissipation1D (f s)) ≤ ENNReal.ofReal δ →
          weightedNorm1D p (f t) ≤
            (1 - η / 2) * sSup ((fun s => weightedNorm1D p (f s)) '' Icc (t - T) t) + C2 := by
  obtain ⟨η, Cp, hη0, hη1, hCp, hZ4_spec⟩ := hZ4 p hp
  obtain ⟨T0, c0, _, hT0, hc0, _, hloss_all⟩ := lem_loss hZ2 hZ4 p m0 temp H0 hp hm0 htemp hH0
  obtain ⟨CK, hCK, hK_all⟩ := lem_K hZ2 hZ4 p m0 temp H0 hp hm0 htemp hH0
  set T : ℝ := max T0 (Real.log 8 / c0)
  have hT_ge : T0 ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := le_trans hT0 hT_ge
  have hT_exp : Real.exp (-c0 * T) ≤ 1 / 8 := by
    have h2 : -c0 * T ≤ -Real.log 8 := by
      have := (div_le_iff₀ hc0).mp (le_max_right T0 (Real.log 8 / c0)); linarith
    calc Real.exp (-c0 * T) ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr h2
      _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  set E0 : ℝ := m0 * (1 + 3 * temp)
  have hE0_pos : 0 < E0 := by positivity
  set A_large : ℝ := Cp * (T * ((1 + η⁻¹) / η) * E0 + (η ^ 2)⁻¹ * E0)
  have hAl_pos : 0 < A_large := by positivity
  set R0 : ℝ := max 1 (8 * A_large / η)
  have hR0 : 1 ≤ R0 := le_max_left _ _
  have hR0_pos : 0 < R0 := by linarith
  have hR0_bd : Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0) ≤ η / 8 := by
    have heq : Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0) = A_large / R0 := by
      dsimp [A_large]; field_simp
    rw [heq, div_le_iff₀ hR0_pos]
    have h2 := (div_le_iff₀ hη0).mp (le_max_right 1 (8 * A_large / η))
    linarith
  set lam0 : ℝ := max 4 (2 + |Real.log (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))|)
  set A_lam : ℝ := Cp * (T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1)
  have hAlam_pos : 0 < A_lam := by
    have : 0 < 1 + max temp 2 := by linarith [le_max_right temp 2]
    positivity
  set lam : ℝ := max lam0 ((8 * A_lam / η) ^ 2)
  have hlam : lam0 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)) hlam
  have hlam_bd : Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam) ≤ η / 8 := by
    have heq : Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam) =
        A_lam / Real.sqrt lam := by dsimp [A_lam]; ring
    rw [heq, div_le_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
    have h2 : 8 * A_lam / η ≤ Real.sqrt lam := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * A_lam / η)]
      exact Real.sqrt_le_sqrt (le_max_right lam0 _)
    have h3 := (div_le_iff₀ hη0).mp h2
    linarith
  set CG : ℝ := 4 * temp * Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
  have hCG_pos : 0 < CG := by positivity
  set A_theta : ℝ := 12 * Real.pi * T * angR R0 ^ p * CG
  have hAth_pos : 0 < A_theta := by have := Real.rpow_pos_of_pos (angR_pos R0) p; positivity
  set θ : ℝ := η / (8 * A_theta)
  have hθ : 0 < θ := by positivity
  have hθ_bd : 12 * Real.pi * T * angR R0 ^ p * CG * θ ≤ η / 8 := by
    have : A_theta * θ = η / 8 := by dsimp [θ]; field_simp
    linarith
  set δ : ℝ := (η / (4 * Cp * CK * Real.sqrt T)) ^ 2
  have hδ : 0 < δ := by positivity
  have hδ_bd : Cp * ((1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) ≤ η / 8 := by
    have hrt : Real.sqrt δ = η / (4 * Cp * CK * Real.sqrt T) := Real.sqrt_sq (by positivity)
    rw [hrt]
    have hne1 : Cp ≠ 0 := hCp.ne'
    have hne2 : CK ≠ 0 := hCK.ne'
    have hne3 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp; linarith
  set CGG : ℝ := (Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))) *
      ((1 + R0) * ∫ w : Vec3, ang w * sqrtMaxw m0 temp lam w)
  set Bf : ℝ := T * (1 + R0) * E0 + m0 + (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ
  set C2 : ℝ := T * angR R0 ^ p * CGG + 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) * Bf + 1
  have hCGG_nn : 0 ≤ CGG := mul_nonneg (by positivity) (mul_nonneg (by linarith)
    (integral_nonneg fun w => mul_nonneg (ang_pos w).le (by unfold sqrtMaxw; positivity)))
  have hC2_pos : 0 < C2 := by
    have h1 : 0 ≤ T * angR R0 ^ p * CGG := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (angR_pos R0).le p)) hCGG_nn
    have h2 : 0 ≤ 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) * Bf := by
      have := Real.rpow_nonneg (angR_pos R0).le p
      have := Real.rpow_nonneg hθ.le (-2 : ℝ)
      have hBf : 0 ≤ Bf := by positivity
      positivity
    dsimp [C2]; linarith
  refine ⟨T, δ, η, C2, hT1, hδ, hη0, hη1, hC2_pos, fun f hsol hdat hH_init t htT hD => ?_⟩
  set mbar := sSup ((fun s => weightedNorm1D p (f s)) '' Icc (t - T) t)
  obtain ⟨Mt, hMt_nn, hMt⟩ := hsol.bounded_on_Icc t (by linarith)
  have hbdd : BddAbove ((fun s => weightedNorm1D p (f s)) '' Icc (t - T) t) := by
    refine ⟨Mt, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMt s ⟨by linarith [hs.1], hs.2⟩)
    rwa [ENNReal.toReal_ofReal hMt_nn] at h2
  have hmbar_nn : 0 ≤ mbar :=
    le_trans ENNReal.toReal_nonneg (le_csSup hbdd ⟨t - T, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hloss_f : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ∀ a' T' : ℝ, 0 ≤ a' → T0 ≤ T' →
        c0 * ang xv.2 * T' ≤ ∫ s in Icc a' (a' + T'), nu (fun w => f s ((shift1D s xv).1, w)) xv.2 := by
    filter_upwards [hloss_all f hsol hdat hH_init] with xv hxv; exact hxv.1
  have hK_f : ∀ a' b' : ℝ, 0 ≤ a' → 1 ≤ b' - a' →
      collisionImbalance1D f a' b' ≤
        ENNReal.ofReal (CK * Real.sqrt (b' - a')) * (∫⁻ s in Icc a' b', dissipation1D (f s)) ^ (1 / 2 : ℝ) :=
    fun a' b' ha' hab' => (hK_all f hsol hdat hH_init a' b' ha' hab').2
  have hlarge := prop_contr_large_vel hZ2 hZ4 hp hm0 htemp hH0 hη0 hη1 hCp hZ4_spec
    hT0 hc0 hCK hT_ge hT_exp hR0 hδ hsol hdat hH_init hloss_f hK_f htT hD
  have hbddv := prop_contr_bdd_vel hZ2 hZ4 hZ5 hp hm0 htemp hH0 hη0 hη1 hCp hZ4_spec
    hT0 hc0 hCK hT_ge hT_exp hR0 hlam hθ hδ hsol hdat hH_init hloss_f hK_f htT hD
  have hbr_large : 1 - (7 / 8 : ℝ) * η +
      Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) ≤ 1 - η / 2 := by
    have hsum : Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) =
        Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0) +
        Cp * ((1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) := by ring
    linarith
  have hbr_bdd : 1 - (7 / 8 : ℝ) * η + 12 * Real.pi * T * angR R0 ^ p * CG * θ +
      Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) ≤ 1 - η / 2 := by
    have hsum : Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
        (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) =
        Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam) +
        Cp * ((1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ) := by ring
    linarith
  have hadd_le : T * angR R0 ^ p * CGG + 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) * Bf ≤ C2 := by
    dsimp [C2]; linarith
  have hae_shift : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ang xv.2 ^ p * f t (shift1D t xv) ≤ (1 - η / 2) * mbar + C2 := by
    filter_upwards [hlarge, hbddv] with xv hL hB
    rcases le_total R0 ‖xv.2‖ with hv | hv
    · calc ang xv.2 ^ p * f t (shift1D t xv)
          ≤ mbar * (1 - (7 / 8 : ℝ) * η + Cp * (T * ((1 + η⁻¹) / (η * R0)) * E0 + (η ^ 2 * R0)⁻¹ * E0 +
              (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ)) := hL hv
        _ ≤ mbar * (1 - η / 2) := mul_le_mul_of_nonneg_left hbr_large hmbar_nn
        _ ≤ (1 - η / 2) * mbar + C2 := by linarith
    · calc ang xv.2 ^ p * f t (shift1D t xv)
          ≤ mbar * (1 - (7 / 8 : ℝ) * η + 12 * Real.pi * T * angR R0 ^ p * CG * θ +
              Cp * ((T * (1 + R0) * (1 + max temp 2) + 2) * (H0 + 1) / Real.sqrt lam +
                (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt δ)) +
            (T * angR R0 ^ p * CGG + 2 * angR R0 ^ p * CG * θ ^ (-2 : ℝ) * Bf) := hB hv
        _ ≤ mbar * (1 - η / 2) + C2 :=
            add_le_add (mul_le_mul_of_nonneg_left hbr_bdd hmbar_nn) hadd_le
        _ = (1 - η / 2) * mbar + C2 := by ring
  have hRHS_nn : 0 ≤ (1 - η / 2) * mbar + C2 :=
    add_nonneg (mul_nonneg (by linarith) hmbar_nn) hC2_pos.le
  have hft_ae : ∀ᵐ yw : Torus1 × Vec3 ∂volume,
      ENNReal.ofReal (ang yw.2 ^ p * |f t yw|) ≤ ENNReal.ofReal ((1 - η / 2) * mbar + C2) := by
    filter_upwards [(shift1D_measurePreserving (-t)).quasiMeasurePreserving.ae hae_shift] with yw hyw
    have hsh : shift1D t (shift1D (-t) yw) = yw := by
      rw [shift1D_add, neg_add_cancel, shift1D_zero]
    rw [hsh] at hyw
    change ang yw.2 ^ p * f t yw ≤ (1 - η / 2) * mbar + C2 at hyw
    rw [abs_of_nonneg (hsol.nonneg t (by linarith) yw)]
    exact ENNReal.ofReal_le_ofReal hyw
  have hsup_enn : weightedSupENN1D p (f t) ≤ ENNReal.ofReal ((1 - η / 2) * mbar + C2) :=
    essSup_le_of_ae_le _ hft_ae
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_enn
  rwa [ENNReal.toReal_ofReal hRHS_nn] at htoR

/-! ### 8. Time-shift invariance and Theorem 2.1 (`thm:A`) -/

/-- Time-shifting a mild planar solution by `t0 ≥ 0` preserves `IsMildPlanarSol`,
`PlanarDatum` (at `u = 0`), and `relEntropy1D ≤ H0`. -/
lemma timeShift_isMildPlanarSol
    (hZ4 : ZhuGainLossZ4)
    {p m0 temp H0 : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hdat : PlanarDatum p (f 0) m0 0 temp)
    (hH_init : relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0)
    {t0 : ℝ} (ht0 : 0 ≤ t0) :
    let g : ℝ → Torus1 × Vec3 → ℝ := fun s xv => f (t0 + s) xv
    IsMildPlanarSol p g ∧
    PlanarDatum p (g 0) m0 0 temp ∧
    relEntropy1D (g 0) (maxwellian m0 0 temp) ≤ H0 := by
  intro g
  obtain ⟨hH_cons, hH_dec⟩ := lem_H hZ4 hsol hdat
  have hg_sol : IsMildPlanarSol p g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsol.meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
    · intro s hs xv; exact hsol.nonneg (t0 + s) (by linarith) xv
    · intro T hT
      obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc (t0 + T) (by linarith)
      exact ⟨M, hM0, fun s hs => hM (t0 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    · filter_upwards [(shift1D_measurePreserving (-t0)).quasiMeasurePreserving.ae hsol.mild_eq]
        with xv hxv s hs
      have hsh0 : shift1D t0 (shift1D (-t0) xv) = xv := by
        rw [shift1D_add, neg_add_cancel, shift1D_zero]
      have hshs : ∀ τ : ℝ, shift1D (t0 + τ) (shift1D (-t0) xv) = shift1D τ xv := fun τ => by
        rw [shift1D_add, show -t0 + (t0 + τ) = τ by ring]
      have hv_eq : (shift1D (-t0) xv).2 = xv.2 := rfl
      have h0t0 := hxv t0 ht0
      have h0ts := hxv (t0 + s) (by linarith)
      have hint_t0_ts : IntervalIntegrable
          (fun τ => Q (fun u => f τ ((shift1D τ (shift1D (-t0) xv)).1, u)) (shift1D (-t0) xv).2)
          volume t0 (t0 + s) :=
        h0ts.1.mono_set (by rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + s),
            uIcc_of_le (by linarith : t0 ≤ t0 + s)]; exact Icc_subset_Icc_left ht0)
      have hint_0s : IntervalIntegrable
          (fun τ => Q (fun u => g τ ((shift1D τ xv).1, u)) xv.2) volume 0 s := by
        have hcomp := hint_t0_ts.comp_add_left t0
        simpa [g, hshs, hv_eq] using hcomp
      refine ⟨hint_0s, ?_⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h0t0.1 hint_t0_ts
      have hsub : f (t0 + s) (shift1D (t0 + s) (shift1D (-t0) xv)) =
          f t0 (shift1D t0 (shift1D (-t0) xv)) +
          ∫ τ in t0..(t0 + s), Q (fun u => f τ ((shift1D τ (shift1D (-t0) xv)).1, u)) (shift1D (-t0) xv).2 := by
        linarith [h0t0.2, h0ts.2]
      rw [hsh0, hshs s, hv_eq] at hsub
      have hshift_int : (∫ τ in t0..(t0 + s), Q (fun u => f τ ((shift1D τ (shift1D (-t0) xv)).1, u)) xv.2) =
          ∫ τ in (0 : ℝ)..s, Q (fun u => g τ ((shift1D τ xv).1, u)) xv.2 := by
        have h := intervalIntegral.integral_comp_add_left
          (fun τ => Q (fun u => f τ ((shift1D τ (shift1D (-t0) xv)).1, u)) xv.2) t0 (a := 0) (b := s)
        simpa [g, hshs] using h.symm
      rw [hshift_int] at hsub
      simpa [g] using hsub
  obtain ⟨hm, hmom, he, _⟩ := hH_cons t0 ht0
  obtain ⟨Mt0, _, hMt0⟩ := hsol.bounded_on_Icc t0 ht0
  have hg_dat : PlanarDatum p (g 0) m0 0 temp := by
    have hg0 : g 0 = f t0 := by simp [g]
    rw [hg0]
    exact ⟨hdat.hp, hsol.meas.comp (measurable_const.prodMk measurable_id),
      hsol.nonneg t0 ht0, hdat.hm0, hdat.htemp,
      lt_of_le_of_lt (hMt0 t0 ⟨ht0, le_rfl⟩) ENNReal.ofReal_lt_top, hm, hmom, he⟩
  have hg_H : relEntropy1D (g 0) (maxwellian m0 0 temp) ≤ H0 := by
    have hg0 : g 0 = f t0 := by simp [g]
    rw [hg0]
    have h1 := hH_dec 0 t0 le_rfl ht0
    have h2 : ENNReal.ofReal (relEntropy1D (f t0) (maxwellian m0 0 temp)) ≤
        ENNReal.ofReal (relEntropy1D (f 0) (maxwellian m0 0 temp)) := le_trans le_self_add h1
    exact le_trans ((ENNReal.ofReal_le_ofReal_iff (hH_cons 0 le_rfl).2.2.2).mp h2) hH_init
  exact ⟨hg_sol, hg_dat, hg_H⟩

/-- **Theorem 2.1 (`thm:A`), proved via `prop_contr`, `lem_H`, `ZhuExpGrowthZ6`,
`window_induction_bound`, and `galilean_shift_planar`.** -/
theorem thm_A_proved
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (p m0 : ℝ) (u : Vec3) (temp H0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 u temp →
        relEntropy1D (f 0) (maxwellian m0 u temp) ≤ H0 →
        ∀ t ≥ 0, weightedNorm1D p (f t) ≤ C * (1 + weightedNorm1D p (f 0)) := by
  have hzero : ∃ C0 : ℝ, 0 < C0 ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 0 temp →
        relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0 →
        ∀ t ≥ 0, weightedNorm1D p (f t) ≤ C0 * (1 + weightedNorm1D p (f 0)) := by
    obtain ⟨T, δ, η, C2, hT1, hδ, hη0, hη1, hC2, hcontr⟩ :=
      prop_contr hZ2 hZ4 hZ5 hZ6 p m0 temp H0 hp hm0 htemp hH0
    obtain ⟨_, Λ, hΛ1, hΛ_bd⟩ := hZ6 p m0 temp H0 hp hm0 htemp hH0
    let ϑ : ℝ := 1 - η / 2
    have hϑ0 : 0 < ϑ := by dsimp [ϑ]; linarith
    have hϑ1 : ϑ < 1 := by dsimp [ϑ]; linarith
    let Cinf : ℝ := C2 / (1 - ϑ)
    let Nmax : ℕ := Nat.floor (2 * H0 / δ)
    let C0 : ℝ := Λ T ^ (1 + Nmax) * max 1 Cinf
    have hΛT : 1 ≤ Λ T := hΛ1 T (by linarith)
    have hC0_pos : 0 < C0 := mul_pos (pow_pos (by linarith) _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    refine ⟨C0, hC0_pos, fun f hsol hdat hH_init t ht => ?_⟩
    obtain ⟨_, hH_dec⟩ := lem_H hZ4 hsol hdat
    let a : ℕ → ℝ := fun k =>
      sSup ((fun s => weightedNorm1D p (f s)) '' Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T))
    have hbdd_win : ∀ k : ℕ, BddAbove ((fun s => weightedNorm1D p (f s)) '' Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) := by
      intro k
      obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc (((k : ℝ) + 1) * T) (by positivity)
      refine ⟨M, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM s ⟨le_trans (by positivity) hs.1, hs.2⟩)
      rwa [ENNReal.toReal_ofReal hM0] at h2
    let Sbad : Set ℕ := {k : ℕ | 1 ≤ k ∧
      ENNReal.ofReal δ < ∫⁻ s in Icc (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T), dissipation1D (f s)}
    have hfin_card : ∀ B : Finset ℕ, (↑B : Set ℕ) ⊆ Sbad → B.card ≤ Nmax := by
      intro B hB
      let Be := B.filter (fun k => k % 2 = 0)
      let Bo := B.filter (fun k => k % 2 = 1)
      have hB_card : B.card = Be.card + Bo.card := by
        have hdisj : Disjoint Be Bo := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
        have hun : Be ∪ Bo = B := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Be, Bo]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · exact Or.inl ⟨h, h0⟩
            · exact Or.inr ⟨h, h1⟩
        rw [← hun, Finset.card_union_of_disjoint hdisj]
      have hparity : ∀ (C : Finset ℕ), (↑C : Set ℕ) ⊆ Sbad →
          (∀ k1 ∈ C, ∀ k2 ∈ C, k1 ≠ k2 → k1 + 2 ≤ k2 ∨ k2 + 2 ≤ k1) →
          (C.card : ℝ) * δ ≤ H0 := by
        intro C hC hsep
        by_cases hCe : C = ∅
        · simp [hCe, hH0]
        let K : ℕ := C.sup id + 1
        have hdisj_Ioo : Set.PairwiseDisjoint (↑C : Set ℕ)
            (fun k => Ioo (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T)) := by
          intro k1 hk1 k2 hk2 hne
          rw [Function.onFun, Set.disjoint_left]
          intro s hs1 hs2
          rcases hsep k1 hk1 k2 hk2 hne with h12 | h21
          · have h12' : ((k1 : ℝ) + 1) * T ≤ ((k2 : ℝ) - 1) * T := by
              have : (k1 : ℝ) + 2 ≤ (k2 : ℝ) := by exact_mod_cast h12
              nlinarith
            linarith [hs1.2, hs2.1]
          · have h21' : ((k2 : ℝ) + 1) * T ≤ ((k1 : ℝ) - 1) * T := by
              have : (k2 : ℝ) + 2 ≤ (k1 : ℝ) := by exact_mod_cast h21
              nlinarith
            linarith [hs2.2, hs1.1]
        have hsub_K : (⋃ k ∈ C, Ioo (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T)) ⊆
            Icc (0 : ℝ) (((K : ℝ) + 1) * T) := by
          intro s hs
          simp only [Set.mem_iUnion] at hs
          obtain ⟨k, hk, hs1, hs2⟩ := hs
          have hk1 : 1 ≤ k := (hC hk).1
          have hkK : k ≤ K := le_trans (Finset.le_sup (f := id) hk) (Nat.le_succ _)
          have h1 : (0 : ℝ) ≤ ((k : ℝ) - 1) * T := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
          have h2 : ((k : ℝ) + 1) * T ≤ ((K : ℝ) + 1) * T := by
            have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
            nlinarith
          exact ⟨by linarith, by linarith⟩
        have hsum_enn : (C.card : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal H0 := by
          calc (C.card : ℝ≥0∞) * ENNReal.ofReal δ
              = ∑ _k ∈ C, ENNReal.ofReal δ := by simp
            _ ≤ ∑ k ∈ C, ∫⁻ s in Ioo (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T), dissipation1D (f s) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
                exact (hC hk).2.le
            _ = ∫⁻ s in ⋃ k ∈ C, Ioo (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T), dissipation1D (f s) :=
                (lintegral_biUnion_finset hdisj_Ioo (fun _ _ => measurableSet_Ioo) _).symm
            _ ≤ ∫⁻ s in Icc (0 : ℝ) (((K : ℝ) + 1) * T), dissipation1D (f s) :=
                lintegral_mono_set hsub_K
            _ ≤ ENNReal.ofReal (relEntropy1D (f 0) (maxwellian m0 0 temp)) :=
                le_trans le_add_self (hH_dec 0 (((K : ℝ) + 1) * T) le_rfl (by positivity))
            _ ≤ ENNReal.ofReal H0 := ENNReal.ofReal_le_ofReal hH_init
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_enn
        exact (ENNReal.ofReal_le_ofReal_iff hH0).mp hsum_enn
      have he_le : (Be.card : ℝ) * δ ≤ H0 :=
        hparity Be (fun k hk => hB (Finset.mem_filter.mp hk).1)
          (fun k1 hk1 k2 hk2 hne => by
            have h1 := (Finset.mem_filter.mp hk1).2
            have h2 := (Finset.mem_filter.mp hk2).2
            omega)
      have ho_le : (Bo.card : ℝ) * δ ≤ H0 :=
        hparity Bo (fun k hk => hB (Finset.mem_filter.mp hk).1)
          (fun k1 hk1 k2 hk2 hne => by
            have h1 := (Finset.mem_filter.mp hk1).2
            have h2 := (Finset.mem_filter.mp hk2).2
            omega)
      have htot : (B.card : ℝ) ≤ 2 * H0 / δ := by
        rw [le_div_iff₀ hδ, hB_card, Nat.cast_add]; linarith
      exact Nat.le_floor htot
    have hSbad_fin : Sbad.Finite := by
      by_contra hinf
      obtain ⟨B, hB_sub, hB_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Nmax + 1)
      have := hfin_card B hB_sub
      omega
    let bad : Finset ℕ := hSbad_fin.toFinset
    have hbad_card : bad.card ≤ Nmax :=
      hfin_card bad (by intro k hk; exact hSbad_fin.mem_toFinset.mp hk)
    have ha0 : a 0 ≤ Λ T * weightedNorm1D p (f 0) := by
      refine csSup_le ⟨_, ⟨0, ⟨by simp, by simp; linarith⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs' : s ∈ Icc (0 : ℝ) T := by simpa using hs
      exact hΛ_bd f hsol hdat hH_init T (by linarith) s hs'
    have hgood : ∀ k : ℕ, 1 ≤ k → k ∉ bad → a k ≤ ϑ * max (a (k - 1)) (a k) + C2 := by
      intro k hk hnot
      have hD_k : (∫⁻ s in Icc (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T), dissipation1D (f s)) ≤
          ENNReal.ofReal δ := by
        by_contra hgt
        exact hnot (hSbad_fin.mem_toFinset.mpr ⟨hk, lt_of_not_ge hgt⟩)
      refine csSup_le ⟨_, ⟨(k : ℝ) * T, ⟨le_rfl, by linarith⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hsT : T ≤ s := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [hs.1]
      have hsub : Icc (s - T) s ⊆ Icc (((k : ℝ) - 1) * T) (((k : ℝ) + 1) * T) :=
        Icc_subset_Icc (by linarith [hs.1]) hs.2
      have hD_s : (∫⁻ τ in Icc (s - T) s, dissipation1D (f τ)) ≤ ENNReal.ofReal δ :=
        le_trans (lintegral_mono_set hsub) hD_k
      have hcs := hcontr f hsol hdat hH_init s hsT hD_s
      have hsup_le : sSup ((fun τ => weightedNorm1D p (f τ)) '' Icc (s - T) s) ≤
          max (a (k - 1)) (a k) := by
        refine csSup_le ⟨_, ⟨s, ⟨by linarith, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨τ, hτ, rfl⟩
        rcases le_total τ ((k : ℝ) * T) with hle | hge
        · have hkm1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
          have hmem : τ ∈ Icc (((k - 1 : ℕ) : ℝ) * T) ((((k - 1 : ℕ) : ℝ) + 1) * T) := by
            rw [hkm1]; exact ⟨by linarith [hτ.1, hs.1], by linarith⟩
          exact le_trans (le_csSup (hbdd_win (k - 1)) ⟨τ, hmem, rfl⟩) (le_max_left _ _)
        · have hmem : τ ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := ⟨hge, le_trans hτ.2 hs.2⟩
          exact le_trans (le_csSup (hbdd_win k) ⟨τ, hmem, rfl⟩) (le_max_right _ _)
      exact le_trans hcs (by dsimp [ϑ]; nlinarith)
    have hbad : ∀ k : ℕ, 1 ≤ k → k ∈ bad → a k ≤ Λ T * a (k - 1) := by
      intro k hk _
      have ht0 : 0 ≤ (k : ℝ) * T := by positivity
      obtain ⟨hg_sol, hg_dat, hg_H⟩ := timeShift_isMildPlanarSol hZ4 hsol hdat hH_init ht0
      refine csSup_le ⟨_, ⟨(k : ℝ) * T, ⟨le_rfl, by linarith⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : s - (k : ℝ) * T ∈ Icc (0 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hgrow := hΛ_bd (fun τ xv => f ((k : ℝ) * T + τ) xv) hg_sol hg_dat hg_H T (by linarith)
        (s - (k : ℝ) * T) hs0
      have heq1 : (k : ℝ) * T + (s - (k : ℝ) * T) = s := by ring
      have heq2 : (k : ℝ) * T + 0 = (k : ℝ) * T := by ring
      rw [heq1, heq2] at hgrow
      have hkm1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
      have hmem : (k : ℝ) * T ∈ Icc (((k - 1 : ℕ) : ℝ) * T) ((((k - 1 : ℕ) : ℝ) + 1) * T) := by
        rw [hkm1]; exact ⟨by linarith, by linarith⟩
      have hprev : weightedNorm1D p (f ((k : ℝ) * T)) ≤ a (k - 1) :=
        le_csSup (hbdd_win (k - 1)) ⟨(k : ℝ) * T, hmem, rfl⟩
      exact le_trans hgrow (mul_le_mul_of_nonneg_left hprev (by linarith))
    have hind := window_induction_bound a (weightedNorm1D p (f 0)) ϑ C2 (Λ T) bad
      ENNReal.toReal_nonneg hϑ0 hϑ1 hC2.le hΛT ha0 hgood hbad
    let k : ℕ := Nat.floor (t / T)
    have hkt : t ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
      have h1 : (k : ℝ) ≤ t / T := Nat.floor_le (by positivity)
      have h2 : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      exact ⟨(le_div_iff₀ (by linarith)).mp h1, le_of_lt ((div_lt_iff₀ (by linarith)).mp h2)⟩
    have hft_le : weightedNorm1D p (f t) ≤ a k := le_csSup (hbdd_win k) ⟨t, hkt, rfl⟩
    have hpow_le : Λ T ^ (1 + bad.card) ≤ Λ T ^ (1 + Nmax) :=
      pow_le_pow_right₀ hΛT (Nat.add_le_add_left hbad_card 1)
    have hmax_le : max (weightedNorm1D p (f 0)) Cinf ≤ max 1 Cinf * (1 + weightedNorm1D p (f 0)) := by
      have h0 : 0 ≤ weightedNorm1D p (f 0) := ENNReal.toReal_nonneg
      have h1 : 1 ≤ max 1 Cinf := le_max_left _ _
      have h2 : Cinf ≤ max 1 Cinf := le_max_right _ _
      exact max_le (by nlinarith) (by nlinarith)
    calc weightedNorm1D p (f t)
        ≤ a k := hft_le
      _ ≤ Λ T ^ (1 + bad.card) * max (weightedNorm1D p (f 0)) Cinf := hind k
      _ ≤ Λ T ^ (1 + Nmax) * (max 1 Cinf * (1 + weightedNorm1D p (f 0))) :=
          mul_le_mul hpow_le hmax_le (le_trans ENNReal.toReal_nonneg (le_max_left _ _)) (by positivity)
      _ = C0 * (1 + weightedNorm1D p (f 0)) := by dsimp [C0]; ring
  obtain ⟨C0, hC0_pos, hC0⟩ := hzero
  obtain ⟨c1, c2, hc1, hc2, hgal⟩ := galilean_shift_planar p u hp
  refine ⟨c1 * C0 * max 1 c2, by positivity, fun f hsol hdat hH_init t ht => ?_⟩
  obtain ⟨hg_sol, hg_dat, hg_H, hg_norm⟩ := hgal m0 temp f hsol hdat
  have h1 := (hg_norm t ht).1
  have h2 := hC0 (galileanShift1D u f) hg_sol hg_dat (by rwa [hg_H]) t ht
  have h3 := (hg_norm 0 le_rfl).2
  have h0_nn : 0 ≤ weightedNorm1D p (f 0) := ENNReal.toReal_nonneg
  have hm1 : 1 ≤ max 1 c2 := le_max_left _ _
  have hm2 : c2 ≤ max 1 c2 := le_max_right _ _
  have hcomb : 1 + weightedNorm1D p (galileanShift1D u f 0) ≤
      max 1 c2 * (1 + weightedNorm1D p (f 0)) := by nlinarith
  calc weightedNorm1D p (f t)
      ≤ c1 * weightedNorm1D p (galileanShift1D u f t) := h1
    _ ≤ c1 * (C0 * (1 + weightedNorm1D p (galileanShift1D u f 0))) := mul_le_mul_of_nonneg_left h2 hc1.le
    _ ≤ c1 * (C0 * (max 1 c2 * (1 + weightedNorm1D p (f 0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hC0_pos.le) hc1.le
    _ = (c1 * C0 * max 1 c2) * (1 + weightedNorm1D p (f 0)) := by ring

end BoltzmannRelaxation
