-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Transport and a fixed measurable damping factor preserve weak convergence of bounded perturbations. -/
lemma weak_shift {g : ℕ → Torus3 × Vec3 → ℝ}
    (hw : ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n z * ψ z) atTop (𝓝 0))
    (t : ℝ) (E : Torus3 × Vec3 → ℝ) (hm : Measurable E)
    (hb : ∀ z, |E z| ≤ 1) (ψ : Torus3 × Vec3 → ℝ) (hi : Integrable ψ) :
    Tendsto (fun n => ∫ z, (E z * g n (shift3D (-t) z)) * ψ z) atTop (𝓝 0) := by
  let e : (Torus3 × Vec3) ≃ᵐ (Torus3 × Vec3) :=
    { toFun := shift3D t
      invFun := shift3D (-t)
      left_inv := by
        intro z
        rw [c_shift_add, add_neg_cancel, c_shift_zero]
      right_inv := by
        intro z
        rw [c_shift_add, neg_add_cancel, c_shift_zero]
      measurable_toFun := (c_shift_mp t).measurable
      measurable_invFun := (c_shift_mp (-t)).measurable }
  have he : MeasurableEmbedding (shift3D t) := e.measurableEmbedding
  have hiE : Integrable (fun z => E z * ψ z) := by
    refine hi.mono (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hb z) (abs_nonneg (ψ z))
  have hiT : Integrable (fun z => E (shift3D t z) * ψ (shift3D t z)) := by
    have hiMap : Integrable (fun z => E z * ψ z)
        (Measure.map (shift3D t) volume) := by
      rw [(c_shift_mp t).map_eq]
      exact hiE
    exact (integrable_map_measure hiMap.aestronglyMeasurable
      (c_shift_mp t).measurable.aemeasurable).mp hiMap
  refine (hw _ hiT).congr' ?_
  filter_upwards with n
  refine Eq.trans ?_ ((c_shift_mp t).integral_comp he
    (fun z => (E z * g n (shift3D (-t) z)) * ψ z))
  apply integral_congr_ae
  filter_upwards with z
  simp only [c_shift_add, add_neg_cancel, c_shift_zero]
  ring

end BoltzmannRelaxation.PartII
