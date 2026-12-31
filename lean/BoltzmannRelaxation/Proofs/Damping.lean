-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartG

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A common lower bound on the loss after time T gives a common bound on the integrated attenuation. -/
lemma damping_tail {N : ℝ → ℝ} {T c : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (hN : ∀ t ≥ 0, 0 ≤ N t)
    (hI : ∀ t ≥ 0, IntervalIntegrable N volume 0 t)
    (hl : ∀ t ≥ T, ∀ᵐ s ∂volume.restrict (Icc T t), c ≤ N s) :
    ∀ t ≥ 0, (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, N τ))) ≤ T + 1 / c := by
  intro t ht
  let E : ℝ → ℝ := fun s => Real.exp (-(∫ τ in Icc s t, N τ))
  let A : ℝ → ℝ := (Icc (0 : ℝ) T).indicator (fun _ => (1 : ℝ))
  have hNi : Integrable N (volume.restrict (Icc (0 : ℝ) t)) := by
    change IntegrableOn N (Icc (0 : ℝ) t) volume
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hI t ht).1
  have hE0 : ∀ s, 0 ≤ E s := fun s => (Real.exp_pos _).le
  have hE1 : ∀ s ≥ 0, E s ≤ 1 := by
    intro s hs
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hN τ (hs.trans hτ.1)
  have hEm : AEStronglyMeasurable E (volume.restrict (Icc (0 : ℝ) t)) := by
    obtain ⟨M, hM, heq⟩ := hNi.aestronglyMeasurable.aemeasurable
    have htail : Measurable (fun s : ℝ => ∫ τ in Icc s t, M τ) :=
      measurable_setIntegral_Icc
        (F := fun p : ℝ × ℝ => M p.2)
        measurable_id measurable_const (hM.comp measurable_snd)
    have hm : Measurable (fun s : ℝ => Real.exp (-(∫ τ in Icc s t, M τ))) :=
      Real.continuous_exp.measurable.comp htail.neg
    refine hm.aestronglyMeasurable.congr ?_
    have heq₀ : ∀ᵐ τ : ℝ ∂volume, τ ∈ Icc (0 : ℝ) t → N τ = M τ :=
      (ae_restrict_iff' measurableSet_Icc).mp heq
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have heq' : N =ᵐ[volume.restrict (Icc s t)] M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae heq₀]
        with τ hτ h
      exact h ⟨hs.1.trans hτ.1, hτ.2⟩
    change Real.exp (-(∫ τ in Icc s t, M τ)) =
      Real.exp (-(∫ τ in Icc s t, N τ))
    rw [integral_congr_ae heq']
  have hone : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Icc (0 : ℝ) t)) :=
    integrable_const _
  have hEi : Integrable E (volume.restrict (Icc (0 : ℝ) t)) := by
    refine hone.mono' hEm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change ‖E s‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hE0 s)]
    exact hE1 s hs.1
  have hENi : Integrable (fun s => E s * N s)
      (volume.restrict (Icc (0 : ℝ) t)) := by
    refine hNi.mono' (hEm.mul hNi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change ‖E s * N s‖ ≤ N s
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hE0 s) (hN s hs.1))]
    exact mul_le_of_le_one_left (hN s hs.1) (hE1 s hs.1)
  have hAi : Integrable A (volume.restrict (Icc (0 : ℝ) t)) :=
    hone.indicator measurableSet_Icc
  have hAint : (∫ s in Icc (0 : ℝ) t, A s) ≤ T := by
    unfold A
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    change ((volume.restrict (Icc (0 : ℝ) t)) (Icc (0 : ℝ) T)).toReal ≤ T
    rw [Measure.restrict_apply measurableSet_Icc]
    calc
      _ ≤ (volume (Icc (0 : ℝ) T)).toReal := by
        apply ENNReal.toReal_mono
        · rw [Real.volume_Icc]
          exact ENNReal.ofReal_ne_top
        · exact measure_mono inter_subset_left
      _ = T := by
        rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]
  have hENint : (∫ s in Icc (0 : ℝ) t, E s * N s) ≤ 1 := by
    unfold E
    rw [integral_exp_neg_tail_mul (N := N) ht (fun τ hτ => hN τ hτ.1) (hI t ht)]
    exact sub_le_self _ (Real.exp_pos _).le
  have htail : ∀ᵐ s : ℝ ∂volume, s ∈ Icc T t → c ≤ N s := by
    rcases le_or_gt T t with hTt | hTt
    · exact (ae_restrict_iff' measurableSet_Icc).mp (hl t hTt)
    · exact Eventually.of_forall fun s hs => (hTt.not_ge (hs.1.trans hs.2)).elim
  change (∫ s in Icc (0 : ℝ) t, E s) ≤ T + 1 / c
  calc
    _ ≤ ∫ s in Icc (0 : ℝ) t, A s + (E s * N s) * c⁻¹ := by
      apply integral_mono_ae hEi (hAi.add (hENi.mul_const c⁻¹))
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae htail]
        with s hs hNs
      change E s ≤ A s + (E s * N s) * c⁻¹
      by_cases hsT : s ≤ T
      · have ha : A s = 1 := by
          simp [A, Set.indicator, hs.1, hsT]
        rw [ha]
        exact (hE1 s hs.1).trans
          (le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (hE0 s) (hN s hs.1)) (inv_nonneg.mpr hc.le)))
      · have ha : A s = 0 := by
          simp [A, Set.indicator, hsT]
        rw [ha, zero_add, ← div_eq_mul_inv]
        apply (le_div_iff₀ hc).mpr
        exact mul_le_mul_of_nonneg_left
          (hNs ⟨(lt_of_not_ge hsT).le, hs.2⟩) (hE0 s)
    _ = (∫ s in Icc (0 : ℝ) t, A s) +
        (∫ s in Icc (0 : ℝ) t, E s * N s) * c⁻¹ := by
      rw [integral_add hAi (hENi.mul_const c⁻¹), integral_mul_const]
    _ ≤ T + 1 / c := by
      apply add_le_add hAint
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hENint (inv_nonneg.mpr hc.le)

end BoltzmannRelaxation.PartII
