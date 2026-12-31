-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.SpatialGain

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

set_option maxHeartbeats 800000 in
/-- Weak convergence at fixed times passes to weak convergence on spacetime. -/
lemma weak_time {g : ℕ → ℝ → Torus3 × Vec3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, Measurable (Function.uncurry (g n)))
    (hb : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ z ∂volume, |g n t z| ≤ B)
    (hw : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n t z * ψ z) atTop (𝓝 0)) :
    ∀ ψ : ℝ × Torus3 × Vec3 → ℝ, Integrable ψ stMeasure →
      Tendsto (fun n => ∫ z, g n z.1 z.2 * ψ z ∂stMeasure) atTop (𝓝 0) := by
  intro ψ hψ
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure (Torus3 × Vec3) := volume
  change Integrable ψ (μ.prod ν) at hψ
  let φ := hψ.aemeasurable.mk ψ
  have hφm : Measurable φ := hψ.aemeasurable.measurable_mk
  have he : ψ =ᵐ[μ.prod ν] φ := hψ.aemeasurable.ae_eq_mk
  have hφ : Integrable φ (μ.prod ν) := hψ.congr he
  have ht : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hs := (integrable_prod_iff hφ.aestronglyMeasurable).mp hφ
  have hmul {a : ℝ} (ha : |a| ≤ B) (b : ℝ) :
      ‖a * b‖ ≤ B * ‖b‖ := by
    rw [norm_mul, Real.norm_eq_abs a]
    exact mul_le_mul ha le_rfl (norm_nonneg b) hB
  have hgb (n : ℕ) :
      ∀ᵐ z ∂μ.prod ν, |g n z.1 z.2| ≤ B := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ht] with t hti
      exact hb n t hti
    · have habs : Measurable (fun z : ℝ × Torus3 × Vec3 => |g n z.1 z.2|) := by
        simp only [← Real.norm_eq_abs]
        exact (hm n).norm
      exact measurableSet_le habs measurable_const
  let F (n : ℕ) (z : ℝ × Torus3 × Vec3) : ℝ :=
    g n z.1 z.2 * φ z
  have hFm (n : ℕ) : Measurable (F n) :=
    (hm n).mul hφm
  have hFi (n : ℕ) : Integrable (F n) (μ.prod ν) := by
    refine (hφ.norm.const_mul B).mono' (hFm n).aestronglyMeasurable ?_
    filter_upwards [hgb n] with z hz
    exact hmul hz (φ z)
  let f (n : ℕ) (t : ℝ) : ℝ := ∫ z, F n (t, z) ∂ν
  let b (t : ℝ) : ℝ := B * ∫ z, ‖φ (t, z)‖ ∂ν
  have hbi : Integrable b μ := hs.2.const_mul B
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (c_integral_meas ν (hFm n)).aestronglyMeasurable
  have hfbd (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ b t := by
    filter_upwards [ht, hs.1] with t hti hi
    change ‖∫ z, F n (t, z) ∂ν‖ ≤ B * ∫ z, ‖φ (t, z)‖ ∂ν
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul B) ?_
    filter_upwards [hb n t hti] with z hz
    exact hmul hz (φ (t, z))
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ht, hs.1] with t hti hi
    exact hw t hti (fun z => φ (t, z)) hi
  have hconv : Tendsto (fun n => ∫ t, f n t ∂μ) atTop
      (𝓝 (∫ _t, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence b hfm hbi hfbd hlim
  rw [integral_zero] at hconv
  refine hconv.congr' (Eventually.of_forall fun n => ?_)
  calc
    (∫ t, f n t ∂μ) = ∫ z, F n z ∂μ.prod ν :=
      (integral_prod (F n) (hFi n)).symm
    _ = ∫ z, g n z.1 z.2 * ψ z ∂stMeasure := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      exact congrArg (fun a => g n z.1 z.2 * a) hz.symm

end BoltzmannRelaxation.PartII
