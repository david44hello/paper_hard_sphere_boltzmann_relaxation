-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

set_option maxHeartbeats 800000 in
/-- An estimate on every subinterval forces uniform smallness at one fixed time. -/
lemma finite_contraction {c η ε : ℝ} (hc : 0 < c) (hη : 0 < η) (hη' : η < 1)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 ≤ A → ∃ T : ℝ, 0 < T ∧ ∀ (a : ℝ) (F : ℝ → ℝ),
      F a ≤ A → (∀ t ∈ Icc a (a + T), 0 ≤ F t) →
      (∃ P : ℝ, ∀ t ∈ Icc a (a + T), F t ≤ P) →
      (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ a + T →
        ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Icc s t, F r ≤ B) →
        F t ≤ Real.exp (-(c * (t-s))) * F s + (1-η) * B + δ) →
      F (a + T) ≤ ε := by
  let δ := η * ε / 4
  have hδ : 0 < δ := by
    unfold δ
    positivity
  refine ⟨δ,hδ,?_⟩
  intro A hA
  let M := (A + δ) / η
  let q := 1 - η / 2
  have hq0 : 0 ≤ q := by
    unfold q
    linarith
  have hq1 : q < 1 := by
    unfold q
    linarith
  obtain ⟨τ, hτ, hτall⟩ :=
    c_exp_small (C := 1) zero_le_one hc (half_pos hη)
  have hdec : Real.exp (-(c * τ)) ≤ η / 2 := by
    simpa only [one_mul, neg_mul] using (hτall τ le_rfl).le
  have hlim : Tendsto (fun n : ℕ => q ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M
  have hsmall : ∀ᶠ n : ℕ in atTop, q ^ n * M < ε / 2 :=
    hlim.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨n, hn, hnsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and hsmall).exists
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let T := (n : ℝ) * τ
  have hT : 0 < T := mul_pos hnR hτ
  refine ⟨T, hT, ?_⟩
  intro a F hFa hnon hb hsub
  obtain ⟨P, hP⟩ := hb
  have ha : a ∈ Icc a (a + T) :=
    ⟨le_rfl, le_add_of_nonneg_right hT.le⟩
  let S : Set ℝ := F '' Icc a (a + T)
  have hne : S.Nonempty := ⟨F a, a, ha, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨P, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hP t ht
  have hsup : ∀ t ∈ Icc a (a + T), F t ≤ sSup S := by
    intro t ht
    exact le_csSup hbd (show F t ∈ S from ⟨t, ht, rfl⟩)
  have hS0 : 0 ≤ sSup S := (hnon a ha).trans (hsup a ha)
  have hS : sSup S ≤ A + (1 - η) * sSup S + δ := by
    refine csSup_le hne ?_
    rintro y ⟨t, ht, rfl⟩
    have hstep := hsub a t le_rfl ht.1 ht.2 (sSup S) hS0
      (fun r hr => hsup r ⟨hr.1, hr.2.trans ht.2⟩)
    have hexp : Real.exp (-(c * (t - a))) ≤ 1 := by
      calc
        Real.exp (-(c * (t - a))) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr
            (neg_nonpos.mpr (mul_nonneg hc.le (sub_nonneg.mpr ht.1)))
        _ = 1 := Real.exp_zero
    have hfirst : Real.exp (-(c * (t - a))) * F a ≤ A := by
      calc
        Real.exp (-(c * (t - a))) * F a ≤ 1 * F a :=
          mul_le_mul_of_nonneg_right hexp (hnon a ha)
        _ = F a := one_mul _
        _ ≤ A := hFa
    linarith only [hstep, hfirst]
  have hSM : sSup S ≤ M := by
    unfold M
    apply (le_div_iff₀ hη).2
    linarith only [hS]
  have hiter : ∀ j : ℕ, ∀ t : ℝ,
      a + (j : ℝ) * τ ≤ t → t ≤ a + T →
      F t ≤ q ^ j * M + ε / 2 := by
    intro j
    induction j with
    | zero =>
      intro t ht ht'
      have hat : a ≤ t := by simpa using ht
      rw [pow_zero, one_mul]
      exact ((hsup t ⟨hat, ht'⟩).trans hSM).trans
        (le_add_of_nonneg_right (half_pos hε).le)
    | succ j ih =>
      intro t ht ht'
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      have hstart : a + (j : ℝ) * τ ≤ t - τ := by
        linarith only [ht]
      have has : a ≤ t - τ :=
        (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg j) hτ.le)).trans hstart
      have hst : t - τ ≤ t := sub_le_self _ hτ.le
      let B := q ^ j * M + ε / 2
      have hB : ∀ r ∈ Icc (t - τ) t, F r ≤ B := by
        intro r hr
        exact ih r (hstart.trans hr.1) (hr.2.trans ht')
      have hs : 0 ≤ F (t - τ) :=
        hnon (t - τ) ⟨has, hst.trans ht'⟩
      have hsB : F (t - τ) ≤ B := hB _ ⟨le_rfl, hst⟩
      have hstep := hsub (t - τ) t has hst ht' B (hs.trans hsB) hB
      rw [show t - (t - τ) = τ by ring] at hstep
      have hfirst : Real.exp (-(c * τ)) * F (t - τ) ≤ η / 2 * B :=
        mul_le_mul hdec hsB hs (half_pos hη).le
      calc
        F t ≤ η / 2 * B + (1 - η) * B + δ := by
          linarith only [hstep, hfirst]
        _ = q ^ (j + 1) * M + ε / 2 := by
          rw [pow_succ]
          dsimp only [B, q, δ]
          ring
  have hend := hiter n (a + T) le_rfl le_rfl
  linarith only [hend, hnsmall]

end BoltzmannRelaxation.PartII
