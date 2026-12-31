-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Every translation is approximated by deck transformations of the
multiplication-by-k cover. -/
lemma cover_periods {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) (ht : Tendsto k atTop atTop)
    (y : Torus3) :
    ∃ d : ℕ → Torus3, (∀ n, k n • d n = 0) ∧ Tendsto d atTop (𝓝 y) := by
  have hrep : ∀ i, ∃ x : ℝ, (x : Torus1) = y i := by
    intro i
    exact QuotientAddGroup.mk_surjective (y i)
  choose x hx using hrep
  let q := fun (n : ℕ) (i : Fin 3) => (⌊(k n:ℝ) * x i⌋ : ℝ) / (k n:ℝ)
  have hk' (n) : 0 < (k n:ℝ) := by exact_mod_cast hk n
  refine ⟨fun n i => ((q n i : ℝ) : Torus1),?_,?_⟩
  · intro n
    funext i
    change k n • ((q n i : ℝ) : Torus1) = 0
    unfold q
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (hk' n).ne']
    have hz (m : ℤ) : ((m : ℝ) : Torus1) = 0 := by
      have he := AddCircle.coe_zsmul (1:ℝ) (n := m) (x := 1)
      simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using he
    exact hz _
  apply tendsto_pi_nhds.mpr
  intro i
  have hlim : Tendsto (fun n => (k n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hq : Tendsto (fun n => q n i) atTop (𝓝 (x i)) := by
    have hl := (tendsto_const_nhds (x := x i)).sub hlim
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
    · intro n
      unfold q
      apply (le_div_iff₀ (hk' n)).mpr
      rw [sub_mul,inv_mul_cancel₀ (hk' n).ne',mul_comm]
      exact (Int.sub_one_lt_floor _).le
    · intro n
      exact (div_le_iff₀' (hk' n)).mpr (Int.floor_le _)
  rw [← hx i]
  exact ((AddCircle.continuous_mk' (1:ℝ)).tendsto _).comp hq

end BoltzmannRelaxation.PartII
