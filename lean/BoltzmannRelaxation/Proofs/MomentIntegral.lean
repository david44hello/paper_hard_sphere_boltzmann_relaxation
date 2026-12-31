-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.MomentBounds

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1400000

local instance : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩

lemma moment_integral {M : Vec3 → ℝ} (hM : Continuous M) (hp : ∀ v, 0 < M v)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hb : scaledSize M f ≤ 1) :
    Integrable (fun z : (ℝ × Torus3) × Vec3 =>
      f z.1.1 (z.1.2,z.2) * φ z.2) (txMeasure.prod volume) := by
  let D := fun z : ℝ × Torus3 × Vec3 => f z.1 z.2 ^ 2 / M z.2.2
  have hm : Measurable D := (hf.pow_const (2:ℕ)).div (hM.measurable.comp measurable_snd.snd)
  have hi : Integrable D stMeasure := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    have hn : ∀ᵐ z ∂stMeasure, 0 ≤ D z := Eventually.of_forall fun z =>
      div_nonneg (sq_nonneg _) (hp z.2.2).le
    rw [hasFiniteIntegral_iff_ofReal hn,stMeasure,
      lintegral_prod (fun z => ENNReal.ofReal (D z)) (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    exact hb.trans_lt ENNReal.one_lt_top
  have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0:ℝ) 1))
    (volume : Measure Torus3) (volume : Measure Vec3)
  change MeasurePreserving _ (txMeasure.prod volume) stMeasure at hmp
  have h₁ := hmp.integrable_comp_of_integrable hi
  have h₂ : Integrable (fun v => M v * φ v ^ 2) := by
    apply (show Continuous (fun v => M v * φ v ^ 2) by fun_prop).integrable_of_hasCompactSupport
    simp only [sq]
    exact HasCompactSupport.mul_left (HasCompactSupport.mul_left hcs)
  refine (h₁.add (h₂.comp_snd txMeasure)).mono' ?_ ?_
  · exact (((hf.comp (MeasurableEquiv.prodAssoc).measurable).mul
      (hφ.measurable.comp measurable_snd))).aestronglyMeasurable
  filter_upwards with z
  let x := f z.1.1 (z.1.2,z.2)
  change ‖x * φ z.2‖ ≤ x ^ 2 / M z.2 + M z.2 * φ z.2 ^ 2
  rw [Real.norm_eq_abs,abs_mul,← sub_le_iff_le_add,le_div_iff₀ (hp _)]
  have ht := sq_nonneg (|x| - M z.2 * |φ z.2|)
  nlinarith [sq_abs x,sq_abs (φ z.2),mul_nonneg (abs_nonneg x)
    (mul_nonneg (hp z.2).le (abs_nonneg (φ z.2))),
    show (M z.2 * |φ z.2|)^2 = (M z.2)^2 * φ z.2 ^ 2 by rw [mul_pow,sq_abs]]

end BoltzmannRelaxation.PartII
