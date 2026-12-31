-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.SpatialSubsequence
import all BoltzmannRelaxation.Proofs.PlanarSubseq

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma translation_test (y : Torus3) (g φ : Torus3 × Vec3 → ℝ)
    (hperiod : ∀ z, g (z.1+y,z.2) = g z) :
    (∫ z : Torus3 × Vec3, g z * φ (z.1 + y,z.2)) = ∫ z, g z * φ z := by
  let m : (Torus3 × Vec3) ≃ᵐ (Torus3 × Vec3) :=
    (MeasurableEquiv.addRight y).prodCongr (MeasurableEquiv.refl Vec3)
  have hmp : MeasurePreserving m volume volume :=
    (measurePreserving_add_right (volume : Measure Torus3) y).prod
      (MeasurePreserving.id (volume : Measure Vec3))
  refine Eq.trans ?_ (hmp.integral_comp' (fun z => g z * φ z))
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun a => a * φ (z.1+y,z.2)) (hperiod z).symm

/-- The limit of periods need not be a period of any given input. It
still preserves every integral of the limit against a compact test. -/
lemma limiting_period {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    (g : ℕ → Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n))
    (hb : ∀ n, weightedSupENN3D p (g n) ≤ ENNReal.ofReal M)
    {f : Torus3 × Vec3 → ℝ}
    (hw : ∀ φ : Torus3 × Vec3 → ℝ, Measurable φ → ∀ C : ℝ, (∀ z, ‖φ z‖ ≤ C) →
        Tendsto (fun n => ∫ z, g n z * φ z) atTop (𝓝 (∫ z, f z * φ z)))
    {y : Torus3} (d : ℕ → Torus3) (hd : Tendsto d atTop (𝓝 y))
    (hper : ∀ n z, g n (z.1+d n,z.2) = g n z)
    {φ : Torus3 × Vec3 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ z : Torus3 × Vec3, f z * φ (z.1 + y,z.2)) = ∫ z, f z * φ z := by
  let ψ := fun x (z : Torus3 × Vec3) => φ (z.1+x,z.2)
  have hm (x) : Measurable (ψ x) :=
    hφ.measurable.comp ((measurable_fst.add_const x).prodMk measurable_snd)
  obtain ⟨C,hC⟩ := ps_test_bound hφ hs
  let E := fun z : Torus3 × Vec3 => M * ang z.2 ^ (-p)
  have hi : Integrable E volume := (envelope_integrable hp).const_mul M
  have hpos (z) : 0 ≤ E z := mul_nonneg hM (Real.rpow_nonneg (ang_pos _).le _)
  let D := fun n z => E z * ‖ψ y z - ψ (d n) z‖
  have hD : Tendsto (fun n => ∫ z, D n z) atTop (𝓝 (∫ _z : Torus3 × Vec3, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => E z * (C+C))
      (fun n => hi.aestronglyMeasurable.mul (((hm y).sub (hm (d n))).norm.aestronglyMeasurable))
      (hi.mul_const _) ?_ ?_
    · intro n
      filter_upwards with z
      unfold D
      rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) (hpos _)
    · filter_upwards with z
      have ht : Tendsto (fun n => ψ (d n) z) atTop (𝓝 (ψ y z)) :=
        (hφ.tendsto _).comp ((tendsto_const_nhds.add hd).prodMk_nhds tendsto_const_nhds)
      simpa only [sub_self,norm_zero,mul_zero] using
        ((tendsto_const_nhds (x := ψ y z)).sub ht).norm.const_mul (E z)
  rw [integral_zero] at hD
  have hi' (n x) : Integrable (fun z => g n z * ψ x z) volume := by
    simpa only [mul_comm] using ps_bdd_mul (hm x) (envelope_int hp hM (hg n) (hb n))
      (C := C) (fun _ => hC _)
  have hdx : Tendsto
      (fun n => (∫ z, g n z * ψ y z) - ∫ z, g n z * φ z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hD
    rw [← translation_test (d n) (g n) φ (hper n),← integral_sub (hi' n y) (hi' n (d n))]
    apply norm_integral_le_integral_norm _ |>.trans
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    · refine (hi.mul_const (C+C)).mono'
        (hi.aestronglyMeasurable.mul (((hm y).sub (hm (d n))).norm.aestronglyMeasurable)) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) (hpos _)
    · filter_upwards [envelope_bound hM (hb n)] with z hz
      change ‖g n z * ψ y z - g n z * ψ (d n) z‖ ≤ D n z
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hw _ (hm y) C (fun _ => hC _)).sub (hw φ hφ.measurable C hC)) hdx)

end BoltzmannRelaxation.PartII
