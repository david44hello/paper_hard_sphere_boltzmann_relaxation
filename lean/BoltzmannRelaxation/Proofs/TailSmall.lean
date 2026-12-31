-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A uniform tail and a small absolute bound give smallness at every lighter weight. -/
lemma tail_small {p q B ε : ℝ} (hp : q < p) (hq : 0 < q) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 1 ≤ x → y ≤ δ → y ≤ B * x ^ (-p) →
      y ≤ ε * x ^ (-q) := by
  have hpq : 0 < p - q := sub_pos.mpr hp
  have hdiv : 0 ≤ B / ε := div_nonneg hB hε.le
  let R : ℝ := max 1 ((B / ε) ^ (p - q)⁻¹)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨ε * R ^ (-q), mul_pos hε (Real.rpow_pos_of_pos hRpos _), ?_⟩
  intro x y hx hy htail
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rcases le_total x R with hxr | hrx
  · exact hy.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hxpos hxr (neg_nonpos.mpr hq.le)) hε.le)
  · have hpow : B / ε ≤ x ^ (p - q) := by
      calc
        B / ε = ((B / ε) ^ (p - q)⁻¹) ^ (p - q) := by
          rw [← Real.rpow_mul hdiv, inv_mul_cancel₀ hpq.ne', Real.rpow_one]
        _ ≤ x ^ (p - q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hdiv _)
            ((le_max_right _ _).trans hrx) hpq.le
    have hBx : B ≤ ε * x ^ (p - q) := by
      rw [mul_comm ε]
      exact (div_le_iff₀ hε).mp hpow
    calc
      y ≤ B * x ^ (-p) := htail
      _ ≤ (ε * x ^ (p - q)) * x ^ (-p) :=
        mul_le_mul_of_nonneg_right hBx (Real.rpow_nonneg hxpos.le _)
      _ = ε * x ^ (-q) := by
        rw [mul_assoc, ← Real.rpow_add hxpos, show p - q + -p = -q by ring]

end BoltzmannRelaxation.PartII
