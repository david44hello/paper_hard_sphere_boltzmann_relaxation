-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.AverageIdentity
public import BoltzmannRelaxation.Proofs.LimitingPeriod
import all BoltzmannRelaxation.Proofs.PlanarSubseq
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


def side (x : Torus3) : Torus3 := fun i => if i = 0 then 0 else x i

noncomputable def transverseAverage (f : Torus3 × Vec3 → ℝ) (z : Torus1 × Vec3) : ℝ :=
  ∫ y : Torus3, f ((fun i => if i = 0 then z.1 else y i),z.2)

set_option maxHeartbeats 1500000

lemma side_meas : Measurable side := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = 0
  · simp only [side,if_pos hi]
    exact measurable_const
  · simp only [side,if_neg hi]
    exact measurable_pi_apply i

lemma transverse_average_meas {f : Torus3 × Vec3 → ℝ} (hf : Measurable f) :
    Measurable (transverseAverage f) := by
  let Y := fun z : (Torus1 × Vec3) × Torus3 =>
    ((fun i : Fin 3 => if i = 0 then z.1.1 else z.2 i),z.1.2)
  refine c_integral_meas (volume : Measure Torus3) (g := f ∘ Y) (hf.comp ?_)
  unfold Y
  refine Measurable.prodMk ?_ measurable_fst.snd
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact measurable_fst.fst
  · simp only [if_neg hi]
    exact (measurable_pi_apply i).comp measurable_snd

/-- Average a bounded test over transverse translations only. The constant
test gives conservation of the total mass. -/
lemma tube_average {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {f φ : Torus3 × Vec3 → ℝ}
    (hf : Measurable f) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ M * ang z.2 ^ (-p))
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ z, ‖φ z‖ ≤ C) :
    (∫ y : Torus3, ∫ z : Torus3 × Vec3, f z * φ (z.1 + side y,z.2)) =
    ∫ z : Torus3 × Vec3, liftPlanar (transverseAverage f) z * φ z := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  let F := fun w : Torus3 × (Torus3 × Vec3) => f (w.2.1 - side w.1,w.2.2) * φ w.2
  have hFi : Integrable F ((volume : Measure Torus3).prod volume) := by
    have hi := (envelope_integrable hp).const_mul M
    have hdom := (integrable_const (μ := (volume : Measure Torus3)) (1:ℝ)).mul_prod
      (hi.mul_const C)
    have hm : Measurable F := (hf.comp
      ((measurable_snd.fst.sub (side_meas.comp measurable_fst)).prodMk measurable_snd.snd)).mul
        (hφ.comp measurable_snd)
    apply hdom.mono' hm.aestronglyMeasurable
    filter_upwards with z
    change ‖f (z.2.1 - side z.1,z.2.2) * φ z.2‖ ≤ 1 * (M * ang z.2.2 ^ (-p) * C)
    rw [one_mul,norm_mul,Real.norm_of_nonneg (hb _).1]
    exact mul_le_mul (hb _).2 (hC _) (norm_nonneg _)
      (mul_nonneg hM (Real.rpow_nonneg (ang_pos _).le _))
  have hleft (y : Torus3) : (∫ z : Torus3 × Vec3, f z * φ (z.1 + side y,z.2)) =
      ∫ z, F (y,z) := by
    let m : (Torus3 × Vec3) ≃ᵐ (Torus3 × Vec3) :=
      (MeasurableEquiv.addRight (side y)).prodCongr (MeasurableEquiv.refl Vec3)
    have hmp : MeasurePreserving m volume volume :=
      (measurePreserving_add_right (volume : Measure Torus3) (side y)).prod
        (MeasurePreserving.id (volume : Measure Vec3))
    refine Eq.trans ?_ (hmp.integral_comp' (fun z => F (y,z)))
    apply integral_congr_ae
    filter_upwards with z
    change _ = f (z.1 + side y - side y,z.2) * φ (z.1 + side y,z.2)
    rw [add_sub_cancel_right]
  simp_rw [hleft]
  rw [← integral_prod F hFi,integral_prod_symm F hFi]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ y : Torus3, f (z.1 - side y,z.2) * φ z) = _
  rw [integral_mul_const]
  apply congrArg (· * φ z)
  let G := fun y : Torus3 => f ((fun i => if i = 0 then z.1 0 else y i), z.2)
  refine Eq.trans ?_ (integral_sub_left_eq_self G volume z.1)
  apply integral_congr_ae
  filter_upwards with y
  unfold G
  apply congrArg (fun x => f (x,z.2))
  funext i
  by_cases hi : i = 0 <;> simp [hi,side]

end BoltzmannRelaxation.PartII
