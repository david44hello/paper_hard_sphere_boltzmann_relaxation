-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

private lemma planar_moment_integrals {p : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hp : 6 < p) (hmeas : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hg : weightedSupENN1D p g < ⊤) :
    Integrable g volume ∧ Integrable (fun z => g z • z.2) volume ∧
      Integrable (fun z => ‖z.2‖ ^ 2 * g z) volume := by
  have hf0_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ p * |g xv| ≤ M := by
    have hlt := hg
    refine ⟨weightedNorm1D p (g), ENNReal.toReal_nonneg, ?_⟩
    have hle := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))
    filter_upwards [hle] with xv hxv
    have h1 := ENNReal.toReal_mono hlt.ne hxv
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos _)) _) (abs_nonneg _))] at h1
  obtain ⟨M0, hM0, hf0_ae⟩ := hf0_bd
  have hf0_int_pow : ∀ k : ℝ, k ≤ 2 →
      Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ k * g xv) volume := by
    intro k hk
    have hdom_v : Integrable (fun v : Vec3 => M0 * ang v ^ (-(p - k))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul M0
    have hdom : Integrable (fun xv : Torus1 × Vec3 => M0 * ang xv.2 ^ (-(p - k))) volume := by
      have h1 : Integrable (fun _ : Torus1 => (1 : ℝ)) volume := integrable_const 1
      rw [Measure.volume_eq_prod]
      simpa using h1.mul_prod hdom_v
    refine hdom.mono' ((by unfold ang angR; fun_prop : Measurable fun xv : Torus1 × Vec3 =>
        ang xv.2 ^ k).mul hmeas).aestronglyMeasurable ?_
    filter_upwards [hf0_ae] with xv hxv
    have hnn := hn xv
    rw [abs_of_nonneg hnn] at hxv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos _)) _) hnn)]
    have hmul : ang xv.2 ^ k * g xv = ang xv.2 ^ (-(p - k)) * (ang xv.2 ^ p * g xv) := by
      rw [← mul_assoc, ← Real.rpow_add (ang_pos _)]; congr 2; ring
    rw [hmul, mul_comm]
    exact mul_le_mul_of_nonneg_right hxv (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
  have hf0_int : Integrable (g) volume := by
    simpa using hf0_int_pow 0 (by norm_num)
  have hf0_mom_int : Integrable (fun xv : Torus1 × Vec3 => g xv • xv.2) volume := by
    refine (hf0_int_pow 1 (by norm_num)).mono' (hmeas.smul measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun xv => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hn xv), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang xv.2) (hn xv)
  have hf0_en_int : Integrable (fun xv : Torus1 × Vec3 => ‖xv.2‖ ^ 2 * g xv) volume := by
    refine (hf0_int_pow 2 le_rfl).mono'
      (((measurable_snd.norm.pow_const 2).mul hmeas)).aestronglyMeasurable
      (Eventually.of_forall fun xv => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn xv))]
    have hle : ‖xv.2‖ ^ 2 ≤ ang xv.2 ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ang_sq]; linarith
    exact mul_le_mul_of_nonneg_right hle (hn xv)
  exact ⟨hf0_int,hf0_mom_int,hf0_en_int⟩

private lemma planar_variance {m : ℝ} {u : Vec3} {g : Torus1 × Vec3 → ℝ}
    (hf0_int : Integrable g volume)
    (hf0_mom_int : Integrable (fun z => g z • z.2) volume)
    (hf0_en_int : Integrable (fun z => ‖z.2‖ ^ 2 * g z) volume)
    (hm : mass1D g = m) (hu : momentum1D g = m • u) :
    Integrable (fun z => ‖z.2 - u‖ ^ 2 * g z) volume ∧
      (∫ z, ‖z.2 - u‖ ^ 2 * g z) = energy1D g - m * ‖u‖ ^ 2 := by
  have hexp : (fun xv : Torus1 × Vec3 => ‖xv.2 - u‖ ^ 2 * g xv) =
      fun xv => (‖xv.2‖ ^ 2 * g xv - 2 * inner ℝ (g xv • xv.2) u) +
        ‖u‖ ^ 2 * g xv := by
    ext xv
    rw [norm_sub_sq_real, inner_smul_left]
    simp only [RCLike.conj_to_real]; ring
  have h_inner_int0 : Integrable (fun xv : Torus1 × Vec3 => inner ℝ u (g xv • xv.2)) volume :=
    (innerSL ℝ u).integrable_comp hf0_mom_int
  have h_inner_int : Integrable (fun xv : Torus1 × Vec3 => 2 * inner ℝ (g xv • xv.2) u) volume := by
    simpa [real_inner_comm] using h_inner_int0.const_mul 2
  have hsub_int : Integrable (fun xv : Torus1 × Vec3 =>
      ‖xv.2‖ ^ 2 * g xv - 2 * inner ℝ (g xv • xv.2) u) volume :=
    hf0_en_int.sub h_inner_int
  constructor
  · rw [hexp]
    exact hsub_int.add (hf0_int.const_mul _)
  rw [hexp, integral_add hsub_int (hf0_int.const_mul _),
    integral_sub hf0_en_int h_inner_int, integral_const_mul, integral_const_mul]
  have hinner_val : (∫ xv : Torus1 × Vec3, inner ℝ (g xv • xv.2) u) =
      inner ℝ (momentum1D (g)) u := by
    unfold momentum1D
    have hc := (innerSL ℝ u).integral_comp_comm hf0_mom_int
    have hrew2 : (fun xv : Torus1 × Vec3 => inner ℝ (g xv • xv.2) u) =
        fun xv => (innerSL ℝ u) (g xv • xv.2) := by
      ext xv; rw [innerSL_apply_apply, real_inner_comm]
    rw [hrew2, hc, innerSL_apply_apply, real_inner_comm]
  rw [hinner_val]
  change energy1D (g) - 2 * inner ℝ (momentum1D (g)) u + ‖u‖ ^ 2 * mass1D (g) =
    energy1D g - m * ‖u‖ ^ 2
  rw [hu,hm,inner_smul_left,real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  ring

lemma planar_parameters {p : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hp : 6 < p) (hmeas : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hg : weightedSupENN1D p g < ⊤) (hm : 0 < mass1D g) :
    ∃ (m : ℝ) (u : Vec3) (θ : ℝ), PlanarDatum p g m u θ := by
  obtain ⟨hi,hj,hk⟩ := planar_moment_integrals hp hmeas hn hg
  let m := mass1D g
  let u := m⁻¹ • momentum1D g
  have hu : momentum1D g = m • u := (smul_inv_smul₀ hm.ne' _).symm
  obtain ⟨hvi,hvar⟩ := planar_variance hi hj hk rfl hu
  have hpos : 0 < energy1D g - m * ‖u‖ ^ 2 := by
    rw [← hvar]
    have hn' := fun z => mul_nonneg (sq_nonneg ‖z.2 - u‖) (hn z)
    apply lt_of_le_of_ne (integral_nonneg hn')
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg hn' hvi).mp he.symm
    have hne : ∀ᵐ w : Vec3 ∂volume, w ≠ u := by simp [ae_iff]
    have heq : g =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [hz,(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Torus1))).ae
        hne] with z hzy hzy'
      exact (mul_eq_zero.mp hzy).resolve_left
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy')))
    exact hm.ne' ((integral_congr_ae heq).trans (integral_zero _ _))
  have hm' : 0 < m := hm
  refine ⟨m,u,(energy1D g - m * ‖u‖ ^ 2)/(3*m), hp,hmeas,hn,hm,
    div_pos hpos (by positivity),hg,rfl,hu,?_⟩
  field_simp
  ring

end BoltzmannRelaxation.PartII
