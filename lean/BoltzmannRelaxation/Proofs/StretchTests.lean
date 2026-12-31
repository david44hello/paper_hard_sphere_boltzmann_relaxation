-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchProfile
public import BoltzmannRelaxation.Proofs.LimitingPeriod
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.PlanarSubseq

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1500000

lemma shift_tendsto {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (t : ℝ) (z : Torus3 × Vec3) :
    Tendsto (fun n => @v_shift3D (a n) t z) atTop (𝓝 (@v_shift3D b t z)) := by
  refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  have hm : Tendsto (fun n => @multiplier (a n) i) atTop (𝓝 (@multiplier b i)) := by
    by_cases h : i = 0
    · simp [multiplier,h]
    · simpa only [multiplier, if_neg h] using ha
  exact tendsto_const_nhds.add (((AddCircle.continuous_mk' (1:ℝ)).tendsto _).comp
    ((hm.mul_const _).const_mul _))

lemma variable_tests {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (t : ℝ) (g : ℕ → Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n))
    (hb : ∀ n, weightedSupENN3D p (g n) ≤ ENNReal.ofReal M)
    (hw : ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n z * ψ z) atTop (𝓝 0))
    {φ : Torus3 × Vec3 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ z, g n z * φ (@v_shift3D (a n) t z)) atTop (𝓝 0) := by
  let ψ := fun (x : Stretch) (z : Torus3 × Vec3) => φ (@v_shift3D x t z)
  have hm (x) : Measurable (ψ x) := hφ.measurable.comp (@v_c_shift_mp x t).measurable
  obtain ⟨C,hC⟩ := ps_test_bound hφ hs
  let E := fun z : Torus3 × Vec3 => M * ang z.2 ^ (-p)
  have hi : Integrable E volume := (envelope_integrable hp).const_mul M
  have hpos (z) : 0 ≤ E z := mul_nonneg hM (Real.rpow_nonneg (ang_pos _).le _)
  let D := fun n z => E z * ‖ψ b z - ψ (a n) z‖
  have hD : Tendsto (fun n => ∫ z, D n z) atTop (𝓝 (∫ _z : Torus3 × Vec3, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => E z * (C+C))
      (fun n => hi.aestronglyMeasurable.mul (((hm b).sub (hm (a n))).norm.aestronglyMeasurable))
      (hi.mul_const _) ?_ ?_
    · intro n
      filter_upwards with z
      unfold D
      rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) (hpos _)
    · filter_upwards with z
      have ht : Tendsto (fun n => ψ (a n) z) atTop (𝓝 (ψ b z)) :=
        (hφ.tendsto _).comp (shift_tendsto (a := a) ha t z)
      simpa only [sub_self,norm_zero,mul_zero] using
        ((tendsto_const_nhds (x := ψ b z)).sub ht).norm.const_mul (E z)
  rw [integral_zero] at hD
  have hi' (n x) : Integrable (fun z => g n z * ψ x z) volume := by
    simpa only [mul_comm] using ps_bdd_mul (hm x) (envelope_int hp hM (hg n) (hb n))
      (C := C) (fun _ => hC _)
  have hdx : Tendsto
      (fun n => (∫ z, g n z * ψ b z) - ∫ z, g n z * ψ (a n) z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hD
    rw [← integral_sub (hi' n b) (hi' n (a n))]
    apply norm_integral_le_integral_norm _ |>.trans
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    · refine (hi.mul_const (C+C)).mono'
        (hi.aestronglyMeasurable.mul (((hm b).sub (hm (a n))).norm.aestronglyMeasurable)) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) (hpos _)
    · filter_upwards [envelope_bound hM (hb n)] with z hz
      change ‖g n z * ψ b z - g n z * ψ (a n) z‖ ≤ D n z
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  have hfix := hw (ψ b) ((@v_c_shift_mp b t).integrable_comp_of_integrable
    (hφ.integrable_of_hasCompactSupport hs))
  have hfin := hfix.sub hdx
  simp only [sub_sub_cancel, sub_zero] at hfin
  exact hfin

def ParallelProfile (f : ℝ → Torus3 × Vec3 → ℝ) : Prop :=
  ∀ t (x y : Torus3) v, x 0 = y 0 → f t (x,v) = f t (y,v)

lemma along_profile {f : ℝ → Torus3 × Vec3 → ℝ} (hf : ParallelProfile f)
    (a b : Stretch) (t : ℝ) (z : Torus3 × Vec3) :
    @v_attenuate a f t (@v_shift3D a t z) = @v_attenuate b f t (@v_shift3D b t z) := by
  unfold v_attenuate
  simp only [v_c_shift_add, add_neg_cancel, v_c_shift_zero, zero_add]
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  unfold nuAt
  apply congrArg (fun g => nu g z.2)
  funext v
  apply hf
  simp [v_shift3D,multiplier]

end BoltzmannRelaxation.PartII
