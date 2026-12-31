-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Scaling the unit time parameter back to physical time. -/
lemma stretch_time {T : ℝ} (hT : 0 < T)
    (g : ℝ × Torus3 × Vec3 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂(volume.restrict (Ioo (0:ℝ) T)).prod volume) =
      ENNReal.ofReal T * ∫⁻ z : ℝ × Torus3 × Vec3, g (T*z.1,z.2)
        ∂(volume.restrict (Ioo (0:ℝ) 1)).prod volume := by
  let f : ℝ → ℝ := fun t => T⁻¹ * t
  have hf : Measurable f := measurable_const.mul measurable_id
  have hp : f ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) T := by
    ext t
    change (0 < T⁻¹ * t ∧ T⁻¹ * t < 1) ↔ (0 < t ∧ t < T)
    rw [inv_mul_eq_div, lt_div_iff₀ hT, div_lt_iff₀ hT, zero_mul, one_mul]
  have hvol : Measure.map f volume =
      ENNReal.ofReal T • (volume : Measure ℝ) := by
    unfold f
    rw [Real.map_volume_mul_left] <;>
      simp [hT.ne', abs_of_pos hT, ENNReal.ofReal_inv_of_pos hT]
  have hm : Measure.map f (volume.restrict (Ioo (0 : ℝ) T)) =
      ENNReal.ofReal T • (volume.restrict (Ioo (0 : ℝ) 1)) := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs),
      ← hp, ← Set.preimage_inter,
      ← Measure.map_apply hf (hs.inter measurableSet_Ioo),
      hvol, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hs]
  have hg' : Measurable (fun z : ℝ × Torus3 × Vec3 => g (T * z.1, z.2)) := by
    exact hg.comp (show Measurable
      (fun z : ℝ × Torus3 × Vec3 => (T * z.1, z.2)) from
        (measurable_const.mul measurable_fst).prodMk measurable_snd)
  let G : ℝ → ℝ≥0∞ := fun t => ∫⁻ y : Torus3 × Vec3, g (T * t, y)
  have hG : Measurable G := by
    first
    | exact hg'.lintegral_prod_right'
    | exact hg'.lintegral_prod_right
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hg'.aemeasurable]
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) T, G (f t) := by
      simp only [G, f, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    _ = ∫⁻ t, G t ∂Measure.map f (volume.restrict (Ioo (0 : ℝ) T)) :=
      (lintegral_map hG hf).symm
    _ = ENNReal.ofReal T * ∫⁻ t in Ioo (0 : ℝ) 1, G t := by
      rw [hm, lintegral_smul_measure, smul_eq_mul]

end BoltzmannRelaxation.PartII
