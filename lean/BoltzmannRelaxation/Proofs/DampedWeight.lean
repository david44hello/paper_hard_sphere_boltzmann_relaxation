-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A pointwise error plus a damped initial tail gives a weighted bound via interpolation on the error alone. -/
lemma damped_weight {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (g a : Torus3 × Vec3 → ℝ) (A E : ℝ), 0 ≤ A → 0 ≤ E →
      weightedSupENN3D 14 g ≤ ENNReal.ofReal P →
      weightedSupENN3D 12 a ≤ ENNReal.ofReal A →
      (∀ᵐ z ∂volume, |g z| ≤ E * |a z| + d) →
      weightedSupENN3D 12 g ≤ ENNReal.ofReal (E * A + ε) := by
  obtain ⟨d, hd, hinterp⟩ :=
    c_interpolate (p := 14) (q := 12) (by norm_num) (by norm_num) hP hε
  refine ⟨d, hd, ?_⟩
  intro g a A E hA hE hg ha hga
  let u : Torus3 × Vec3 → ℝ := fun z => min |g z| d
  have hu (z : Torus3 × Vec3) : |u z| = min |g z| d := by
    exact abs_of_nonneg (le_min (abs_nonneg (g z)) hd.le)
  have hu14 : weightedSupENN3D 14 u ≤ ENNReal.ofReal P := by
    apply c_bound_of_ae
    filter_upwards [c_ae_bound hP hg] with z hz
    rw [hu z]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (Real.rpow_nonneg (ang_pos z.2).le (14 : ℝ))).trans hz
  have hu0 : weightedSupENN3D 0 u ≤ ENNReal.ofReal d := by
    apply c_bound_of_ae
    filter_upwards with z
    rw [Real.rpow_zero, one_mul, hu z]
    exact min_le_right _ _
  have hu12 : weightedSupENN3D 12 u ≤ ENNReal.ofReal ε := by
    apply hinterp u hu14
    simpa only [weightedSupENN3D, Real.rpow_zero, one_mul] using hu0
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA ha, c_ae_bound hε.le hu12, hga] with z hza hzu hz
  have hsplit : |g z| ≤ E * |a z| + |u z| := by
    rw [hu z]
    rcases le_total |g z| d with hle | hle
    · rw [min_eq_left hle]
      exact le_add_of_nonneg_left (mul_nonneg hE (abs_nonneg _))
    · rw [min_eq_right hle]
      exact hz
  calc
    ang z.2 ^ (12 : ℝ) * |g z|
        ≤ ang z.2 ^ (12 : ℝ) * (E * |a z| + |u z|) :=
      mul_le_mul_of_nonneg_left hsplit (Real.rpow_nonneg (ang_pos z.2).le _)
    _ = E * (ang z.2 ^ (12 : ℝ) * |a z|) + ang z.2 ^ (12 : ℝ) * |u z| := by
      rw [mul_add, mul_left_comm (ang z.2 ^ (12 : ℝ)) E]
    _ ≤ E * A + ε :=
      add_le_add (mul_le_mul_of_nonneg_left hza hE) hzu

end BoltzmannRelaxation.PartII
