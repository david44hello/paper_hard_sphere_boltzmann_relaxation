-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- For fixed flux, the quadratic remainder is at most linear in the weighted norm. -/
lemma quad_flux (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ε : ℝ, 0 ≤ B → 0 ≤ ε →
      ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      weightedSupENNVel p g ≤ ENNReal.ofReal B →
      (∫ w : Vec3, ang w * g w) ≤ ε →
      ∀ v, ang v ^ p * g v ≤ B →
        ang v ^ p * (Qplus g g v + g v * nu g v) ≤ K * ang v * B * ε := by
  obtain ⟨η, C, hη, hη', hC, hgain⟩ := c_gain hZ4 hp
  refine ⟨C + 4, by positivity, ?_⟩
  intro B ε hB hε g hm hn hb he v hv
  have hi := c_velocity_integrable hp hB hm hb
  have hfin : weightedSupENNVel p g < ⊤ :=
    hb.trans_lt ENNReal.ofReal_lt_top
  have hnorm : weightedNormVel p g ≤ B := by
    unfold weightedNormVel
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal hB)
  have hnorm0 : 0 ≤ weightedNormVel p g := ENNReal.toReal_nonneg
  have hav : 0 ≤ ang v := (ang_pos v).le
  have hnu0 : 0 ≤ nu g v := by
    unfold nu
    exact integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hn w))
  have hnu : nu g v ≤ 2 * ang v * ε := by
    have hiν := c_frequency_integrable hp hB (F := g) ⟨hm, hn, hb⟩ v
    calc
      nu g v ≤ ∫ w : Vec3, (2 * ang v) * (ang w * g w) := by
        unfold nu
        refine integral_mono hiν (hi.const_mul (2 * ang v)) ?_
        intro w
        change ‖v - w‖ * g w ≤ 2 * ang v * (ang w * g w)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (c_frequency_distance v w) (hn w)
      _ = 2 * ang v * (∫ w : Vec3, ang w * g w) := by
        rw [integral_const_mul]
      _ ≤ 2 * ang v * ε :=
        mul_le_mul_of_nonneg_left he (by positivity)
  have hεv : ε ≤ ang v * ε :=
    le_mul_of_one_le_left hε (one_le_ang v)
  have hcoef :
      (1 - η) * nu g v + C * (∫ w : Vec3, ang w * g w) ≤
        2 * ang v * ε + C * (ang v * ε) := by
    apply add_le_add
    · exact (mul_le_of_le_one_left hnu0 (by linarith : 1 - η ≤ 1)).trans hnu
    · exact mul_le_mul_of_nonneg_left (he.trans hεv) hC.le
  have hplus :
      ang v ^ p * Qplus g g v ≤
        B * (2 * ang v * ε + C * (ang v * ε)) := by
    calc
      ang v ^ p * Qplus g g v ≤
          weightedNormVel p g *
            ((1 - η) * nu g v + C * (∫ w : Vec3, ang w * g w)) :=
        hgain g hm hn hfin hi v
      _ ≤ weightedNormVel p g * (2 * ang v * ε + C * (ang v * ε)) :=
        mul_le_mul_of_nonneg_left hcoef hnorm0
      _ ≤ B * (2 * ang v * ε + C * (ang v * ε)) :=
        mul_le_mul_of_nonneg_right hnorm (by positivity)
  rw [mul_add, ← mul_assoc (ang v ^ p) (g v) (nu g v)]
  calc
    _ ≤ B * (2 * ang v * ε + C * (ang v * ε)) + B * (2 * ang v * ε) :=
      add_le_add hplus (mul_le_mul hv hnu hnu0 hB)
    _ = (C + 4) * ang v * B * ε := by ring

end BoltzmannRelaxation.PartII
