-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchTests
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1500000

lemma variable_perturbation_weak {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    {h : ℕ → Torus3 × Vec3 → ℝ} (hf : ∀ s : Stretch, @v_IsMild3DSolOn s p T f)
    (hpar : ParallelProfile f) (hp : 6 < p)
    (hm : ∀ n, Measurable (h n)) (hA : 0 ≤ A)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A) (hw : WeakTo h (f 0)) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, @v_perturbation (a n) f (h n) t z * ψ z) atTop (𝓝 0) := by
  intro t ht
  have hAA := add_nonneg hA hA
  have hang (z : Torus3 × Vec3) : 1 ≤ ang z.2 ^ p :=
    Real.one_le_rpow (one_le_ang z.2) (show 0 ≤ p by linarith)
  let u := fun n => @v_perturbation (a n) f (h n) t
  have hfm := (hf b).meas
  have hum (n) : Measurable (u n) := c_slice_meas (v_meas_perturbation (speed := a n) hfm (hm n)) t
  have hub (n) : ∀ᵐ z ∂volume, |u n z - (0:ℝ)| ≤ A + A := by
    filter_upwards [c_ae_bound hAA (v_perturbation_bound (speed := a n) (hf (a n)) ht hA (hb n) hc)] with z hz
    rw [sub_zero]
    exact (le_mul_of_one_le_left (abs_nonneg _) (hang z)).trans hz
  suffices hu : WeakTo u (fun _ => 0) by
    simpa only [sub_zero] using weak_tests hu hAA hum measurable_const hub
  have hdiff : ∀ n, ∀ᵐ z ∂volume, |h n z - f 0 z| ≤ A + A := by
    intro n
    filter_upwards [c_ae_bound hAA (c_sub_bound hA hA (hb n) hc)] with z hz
    exact (le_mul_of_one_le_left (abs_nonneg _) (hang z)).trans hz
  have htest := weak_tests hw hAA hm (c_slice_meas hfm 0) hdiff
  let E := fun z => @v_attenuate b f t (@v_shift3D b t z)
  have hEm : Measurable E :=
    (c_slice_meas (v_meas_attenuate (speed := b) hfm) t).comp (@v_c_shift_mp b t).measurable
  have hEb (z) : |E z| ≤ 1 := v_attenuate_le (hf b) ht _
  let g := fun n z => E z * (h n z - f 0 z)
  have hgm (n) : Measurable (g n) := hEm.mul ((hm n).sub (c_slice_meas hfm 0))
  have hgb (n) : weightedSupENN3D p (g n) ≤ ENNReal.ofReal (A+A) := by
    apply c_bound_of_ae
    filter_upwards [c_ae_bound hAA (c_sub_bound hA hA (hb n) hc)] with z hz
    unfold g
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hEb z))
      (Real.rpow_nonneg (ang_pos _).le _)).trans hz
  have hgw : ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n z * ψ z) atTop (𝓝 0) := by
    intro ψ hi
    have hi' : Integrable (fun z => E z * ψ z) := by
      refine hi.mono (hEm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul, Real.norm_eq_abs (E z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hEb z)
    refine (htest _ hi').congr fun n => ?_
    exact integral_congr_ae (ae_of_all _ fun z => by unfold g; ring)
  intro φ hφ hs
  simp only [sub_zero]
  refine (variable_tests (a := a) hp hAA ha t g hgm hgb hgw hφ hs).congr fun n => ?_
  letI : Stretch := a n
  let e : (Torus3 × Vec3) ≃ᵐ (Torus3 × Vec3) :=
    { toFun := v_shift3D t
      invFun := v_shift3D (-t)
      left_inv := fun z => by rw [v_c_shift_add, add_neg_cancel, v_c_shift_zero]
      right_inv := fun z => by rw [v_c_shift_add, neg_add_cancel, v_c_shift_zero]
      measurable_toFun := (v_c_shift_mp t).measurable
      measurable_invFun := (v_c_shift_mp (-t)).measurable }
  have he : MeasurableEmbedding (v_shift3D t) := e.measurableEmbedding
  refine Eq.trans ?_ ((v_c_shift_mp t).integral_comp he (fun z => u n z * φ z))
  apply integral_congr_ae
  filter_upwards with z
  change g n z * φ (v_shift3D t z) = v_perturbation f (h n) t (v_shift3D t z) * φ (v_shift3D t z)
  unfold v_perturbation
  rw [along_profile hpar (a n) b, v_c_shift_add, add_neg_cancel, v_c_shift_zero]

end BoltzmannRelaxation.PartII
