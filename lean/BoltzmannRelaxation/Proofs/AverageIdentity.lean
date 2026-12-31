-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PlanarSubseq

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Integrating translates of a test against f replaces f by its spatial average. -/
lemma average_identity {f φ : Torus3 × Vec3 → ℝ}
    (hf : Measurable f) (hi : Integrable f volume)
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ y : Torus3, ∫ z : Torus3 × Vec3, f z * φ (z.1 + y,z.2)) =
    ∫ z : Torus3 × Vec3, (∫ y : Torus3, f (y,z.2)) * φ z := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  obtain ⟨C,hC⟩ := ps_test_bound hφ hs
  let F := fun w : Torus3 × (Torus3 × Vec3) => f w.2 * φ (w.2.1 + w.1,w.2.2)
  have hFi : Integrable F ((volume : Measure Torus3).prod volume) := by
    have hdom := (integrable_const (μ := (volume : Measure Torus3)) (1:ℝ)).mul_prod
      (hi.norm.mul_const C)
    have hm : Measurable F := (hf.comp measurable_snd).mul
      (hφ.measurable.comp ((measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd))
    apply hdom.mono' hm.aestronglyMeasurable
    filter_upwards with z
    change ‖f z.2 * φ (z.2.1+z.1,z.2.2)‖ ≤ 1 * (‖f z.2‖ * C)
    rw [one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hs' : (∫ y : Torus3, ∫ z : Torus3 × Vec3, f z * φ (z.1 + y,z.2)) =
      ∫ z, ∫ y, F (y,z) :=
    (integral_prod F hFi).symm.trans (integral_prod_symm F hFi)
  let A := fun v : Vec3 => ∫ y : Torus3, f (y,v)
  have hAm : Measurable A :=
    c_integral_meas volume (g := fun z : Vec3 × Torus3 => f z.swap) (hf.comp measurable_swap)
  have hAi : Integrable A volume :=
    hi.integral_prod_right (μ := (volume : Measure Torus3)) (ν := (volume : Measure Vec3))
  have hi' : Integrable (fun z : Torus3 × Vec3 => A z.2 * φ z) volume := by
    simpa only [mul_comm] using ps_bdd_mul hφ.measurable
      (ps_snd_integrable (X := Torus3) hAm hAi) hC
  have hleft : Integrable (fun z => ∫ y, F (y,z)) volume := hFi.integral_prod_right
  rw [hs',ps_prod_snd hleft]
  change _ = ∫ z : Torus3 × Vec3, A z.2 * φ z
  rw [ps_prod_snd hi']
  apply integral_congr_ae
  filter_upwards with v
  have he (x : Torus3) : (∫ y, F (y,(x,v))) = f (x,v) * ∫ y : Torus3, φ (y,v) := by
    change (∫ y : Torus3, f (x,v) * φ (x+y,v)) = _
    rw [integral_const_mul,integral_add_left_eq_self (fun y => φ (y,v)) x]
  simp_rw [he]
  rw [integral_mul_const,integral_const_mul]

end BoltzmannRelaxation.PartII
