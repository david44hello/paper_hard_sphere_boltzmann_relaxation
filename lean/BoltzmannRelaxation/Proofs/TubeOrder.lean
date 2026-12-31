-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma tube_orders {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hb : ∀ n, ε n ≤ 1)
    (ht : Tendsto ε atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, (∀ n, 0 < k n) ∧ Tendsto k atTop atTop ∧
      (∀ n, (ε n * k n)⁻¹ ∈ Icc (1:ℝ) 2) ∧
      Tendsto (fun n => (ε n * k n)⁻¹) atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun n => Nat.floor (ε n)⁻¹
  have hinv_ge : ∀ n, (1 : ℝ) ≤ (ε n)⁻¹ := fun n => by
    have h1 : ε n * (ε n)⁻¹ ≤ 1 * (ε n)⁻¹ :=
      mul_le_mul_of_nonneg_right (hb n) (inv_pos.mpr (he n)).le
    rw [mul_inv_cancel₀ (he n).ne', one_mul] at h1
    exact h1
  have hk_pos : ∀ n, 0 < k n := fun n => by
    apply Nat.pos_of_ne_zero
    intro h0
    have hlt : (ε n)⁻¹ < (k n : ℝ) + 1 := Nat.lt_floor_add_one (ε n)⁻¹
    rw [h0, Nat.cast_zero, zero_add] at hlt
    exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt (hinv_ge n) hlt)
  have hprod_pos : ∀ n, 0 < ε n * (k n : ℝ) := fun n =>
    mul_pos (he n) (Nat.cast_pos.mpr (hk_pos n))
  have hprod_le : ∀ n, ε n * (k n : ℝ) ≤ 1 := fun n => by
    have h1 : ε n * (k n : ℝ) ≤ ε n * (ε n)⁻¹ :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (inv_pos.mpr (he n)).le) (he n).le
    rw [mul_inv_cancel₀ (he n).ne'] at h1
    exact h1
  have hprod_ge : ∀ n, 1 - ε n ≤ ε n * (k n : ℝ) := fun n => by
    have h1 : ε n * (ε n)⁻¹ ≤ ε n * ((k n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (ε n)⁻¹).le (he n).le
    rw [mul_inv_cancel₀ (he n).ne', mul_add, mul_one] at h1
    exact sub_le_iff_le_add.mpr h1
  have hprod_half : ∀ n, (1 : ℝ) ≤ 2 * (ε n * (k n : ℝ)) := fun n => by
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by
      rw [← Nat.cast_one]
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (hk_pos n))
    have hk_two : (k n : ℝ) + 1 ≤ 2 * (k n : ℝ) := by
      rw [two_mul]
      exact add_le_add (le_refl (k n : ℝ)) hk1
    have h1 : ε n * (ε n)⁻¹ ≤ ε n * (2 * (k n : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans (Nat.lt_floor_add_one (ε n)⁻¹).le hk_two) (he n).le
    rw [mul_inv_cancel₀ (he n).ne', mul_left_comm] at h1
    exact h1
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg b) zero_lt_one
    have hδ : (0 : ℝ) < ((b : ℝ) + 1)⁻¹ := inv_pos.mpr hb1_pos
    have hnhds : ∀ᶠ x : ℝ in 𝓝 0, x < ((b : ℝ) + 1)⁻¹ := Iio_mem_nhds hδ
    cases eventually_atTop.mp (ht.eventually hnhds) with
    | intro N hN =>
      refine ⟨N, fun n hn => ?_⟩
      have hε : ε n < ((b : ℝ) + 1)⁻¹ := hN n hn
      have h2 : ε n * ((b : ℝ) + 1) < ((b : ℝ) + 1)⁻¹ * ((b : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hε hb1_pos
      rw [inv_mul_cancel₀ hb1_pos.ne'] at h2
      have h3 : (ε n)⁻¹ * (ε n * ((b : ℝ) + 1)) < (ε n)⁻¹ * 1 :=
        mul_lt_mul_of_pos_left h2 (inv_pos.mpr (he n))
      rw [← mul_assoc, inv_mul_cancel₀ (he n).ne', one_mul, mul_one] at h3
      have hlt : (b : ℝ) + 1 < (k n : ℝ) + 1 :=
        lt_trans h3 (Nat.lt_floor_add_one (ε n)⁻¹)
      exact le_of_lt (Nat.cast_lt.mp (lt_of_add_lt_add_right hlt))
  have hmem : ∀ n, (ε n * (k n : ℝ))⁻¹ ∈ Icc (1 : ℝ) 2 := fun n => by
    refine ⟨?_, ?_⟩
    · have h1 : (ε n * (k n : ℝ)) * (ε n * (k n : ℝ))⁻¹ ≤ 1 * (ε n * (k n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hprod_le n) (inv_pos.mpr (hprod_pos n)).le
      rw [mul_inv_cancel₀ (hprod_pos n).ne', one_mul] at h1
      exact h1
    · have h1 : 1 * (ε n * (k n : ℝ))⁻¹ ≤ (2 * (ε n * (k n : ℝ))) * (ε n * (k n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hprod_half n) (inv_pos.mpr (hprod_pos n)).le
      rw [one_mul, mul_assoc, mul_inv_cancel₀ (hprod_pos n).ne', mul_one] at h1
      exact h1
  have hprod_tendsto : Tendsto (fun n => ε n * (k n : ℝ)) atTop (𝓝 1) := by
    have h1sub : Tendsto (fun n => (1 : ℝ) - ε n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ht
    rw [sub_zero] at h1sub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1sub tendsto_const_nhds hprod_ge hprod_le
  have hinv_tendsto : Tendsto (fun n => (ε n * (k n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h1 := hprod_tendsto.inv₀ one_ne_zero
    rw [inv_one] at h1
    exact h1
  exact ⟨k, hk_pos, hk_top, hmem, hinv_tendsto⟩

end BoltzmannRelaxation.PartII
