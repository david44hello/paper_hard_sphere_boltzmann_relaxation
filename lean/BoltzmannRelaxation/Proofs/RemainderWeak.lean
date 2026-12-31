-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.WeakDefs

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Vanishing weighted error preserves weak convergence at a fixed time. -/
lemma remainder_weak {p : ℝ} (hp : 6 < p)
    {h k : ℕ → Torus3 × Vec3 → ℝ} {f : Torus3 × Vec3 → ℝ}
    (hm : ∀ n, Measurable (h n)) (hk : ∀ n, Measurable (k n)) (hf : Measurable f)
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ n, weightedSupENN3D p (k n) ≤ ENNReal.ofReal A)
    (hd : weightedSupENN3D p f ≤ ENNReal.ofReal A)
    (he : Tendsto (fun n => ∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |h n z - k n z|) atTop (𝓝 0))
    (hw : WeakTo k f) : WeakTo h f := by
  intro φ hφ hs
  have hcompact : IsCompact (tsupport φ) := hs
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hφ.continuousOn
  have hbound (z : Torus3 × Vec3) : |φ z| ≤ |C| := by
    by_cases hz : φ z = 0
    · rw [hz, abs_zero]
      exact abs_nonneg _
    · have hz' : z ∈ tsupport φ := by
        apply subset_closure
        exact hz
      rw [← Real.norm_eq_abs]
      exact (hC z hz').trans (le_abs_self C)
  have hpoint (g : Torus3 × Vec3 → ℝ) (z : Torus3 × Vec3) :
      ‖g z * φ z‖ ≤ |C| * (ang z.2 ^ 2 * |g z|) := by
    rw [Real.norm_eq_abs, abs_mul]
    have ha : 1 ≤ ang z.2 ^ 2 := by
      rw [ang_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc
      |g z| * |φ z| ≤ |g z| * |C| :=
        mul_le_mul_of_nonneg_left (hbound z) (abs_nonneg _)
      _ = |C| * (1 * |g z|) := by rw [one_mul, mul_comm]
      _ ≤ |C| * (ang z.2 ^ 2 * |g z|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (abs_nonneg _)
  have htest (g : Torus3 × Vec3 → ℝ) (hg : Measurable g)
      (hi : Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g z|) volume) :
      Integrable (fun z => g z * φ z) volume := by
    exact (hi.const_mul |C|).mono' (hg.mul hφ.measurable).aestronglyMeasurable
      (Eventually.of_forall (hpoint g))
  have hhk (n : ℕ) :
      Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |h n z - k n z|) volume := by
    exact c_weight_integrable hp (add_nonneg hA hA) ((hm n).sub (hk n))
      (c_sub_bound hA hA (hb n) (hc n))
  have hkf (n : ℕ) :
      Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |k n z - f z|) volume := by
    exact c_weight_integrable hp (add_nonneg hA hA) ((hk n).sub hf)
      (c_sub_bound hA hA (hc n) hd)
  have hlim : Tendsto
      (fun n => |C| * ∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |h n z - k n z|)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul |C|
  have hdiff : Tendsto
      (fun n => ∫ z : Torus3 × Vec3, (h n z - k n z) * φ z)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hhk n).const_mul |C|)
      (Eventually.of_forall (hpoint (fun z => h n z - k n z)))
  have hsum := hdiff.add (hw φ hφ hs)
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have hi := htest (fun z => h n z - k n z) ((hm n).sub (hk n)) (hhk n)
  have hj := htest (fun z => k n z - f z) ((hk n).sub hf) (hkf n)
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with z
  ring

end BoltzmannRelaxation.PartII
