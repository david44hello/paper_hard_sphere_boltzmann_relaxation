-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartG

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma line_integral_const {a d : ℝ} (had : a ≤ d) (r : ℝ) :
    (∫ _s in Icc a d, r) = r * (d - a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le had,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma line_ae_measurable {y Q : ℝ → ℝ} {t : ℝ}
    (hq : IntegrableOn Q (Icc (0 : ℝ) t) volume)
    (he : ∀ s ∈ Icc (0 : ℝ) t, y s = y 0 + ∫ a in (0 : ℝ)..s, Q a) :
    AEStronglyMeasurable y (volume.restrict (Icc (0 : ℝ) t)) := by
  have hqm : AEStronglyMeasurable Q (volume.restrict (Icc (0 : ℝ) t)) :=
    hq.aestronglyMeasurable
  let q := hqm.mk Q
  have hqmeas : Measurable q := hqm.stronglyMeasurable_mk.measurable
  have hm : Measurable (fun s : ℝ => y 0 + ∫ a in Icc (0 : ℝ) s, q a) := by
    exact measurable_const.add
      (measurable_setIntegral_Icc
        (a := fun _ : ℝ => (0 : ℝ)) (b := fun s : ℝ => s)
        (F := fun p : ℝ × ℝ => q p.2)
        measurable_const measurable_id (hqmeas.comp measurable_snd))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change y 0 + (∫ a in Icc (0 : ℝ) s, q a) = y s
  rw [he s hs, intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
  apply congrArg (y 0 + ·)
  apply integral_congr_ae
  have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) t :=
    fun _ ha => ⟨ha.1, ha.2.trans hs.2⟩
  have heq : q =ᵐ[volume.restrict (Icc (0 : ℝ) t)] Q := hqm.ae_eq_mk.symm
  exact ae_mono (Measure.restrict_mono hsub le_rfl) heq

private lemma line_loss_lower {N : ℝ → ℝ} {t T c : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (hn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ N s)
    (hi : IntegrableOn N (Icc (0 : ℝ) t) volume)
    (hl : T ≤ t → ∀ᵐ s ∂volume.restrict (Icc T t), c ≤ N s) :
    c * (t - T) ≤ ∫ s in Icc (0 : ℝ) t, N s := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) t)] N := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hn s hs
  by_cases hTt : T ≤ t
  · have hsub : Icc T t ⊆ Icc (0 : ℝ) t :=
      fun _ hs => ⟨hT.trans hs.1, hs.2⟩
    calc
      c * (t - T) = ∫ _s in Icc T t, c := (line_integral_const hTt c).symm
      _ ≤ ∫ s in Icc T t, N s :=
        integral_mono_ae (integrable_const c) (hi.mono_set hsub) (hl hTt)
      _ ≤ ∫ s in Icc (0 : ℝ) t, N s :=
        setIntegral_mono_set hi hnn (Eventually.of_forall fun _ hs => hsub hs)
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr (not_le.mp hTt).le)).trans (integral_nonneg_of_ae hnn)

/-- Integrating the difference equation against the damping of the reference solution. -/
lemma line_decay {N y Q : ℝ → ℝ} {t T c b : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hc : 0 < c) (hb : 0 ≤ b) (hn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ N s)
    (hi : IntervalIntegrable N volume 0 t)
    (hl : T ≤ t → ∀ᵐ s ∂volume.restrict (Icc T t), c ≤ N s)
    (hq : IntervalIntegrable Q volume 0 t)
    (he : ∀ s ∈ Icc (0 : ℝ) t, y s = y 0 + ∫ a in (0 : ℝ)..s, Q a)
    (hsrc : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |Q s + N s * y s| ≤ b) :
    |y t| ≤ Real.exp (-c * (t - T)) * |y 0| + b * t := by
  let P : ℝ → ℝ := fun s => Q s + N s * y s
  have hNi : IntegrableOn N (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi
  have hQi : IntegrableOn Q (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hq
  have hym := line_ae_measurable hQi he
  have hPm : AEStronglyMeasurable P (volume.restrict (Icc (0 : ℝ) t)) :=
    hQi.aestronglyMeasurable.add (hNi.aestronglyMeasurable.mul hym)
  have hPi : IntervalIntegrable P volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hconst : Integrable (fun _ : ℝ => b) (volume.restrict (Icc (0 : ℝ) t)) :=
      integrable_const b
    refine hconst.mono' hPm ?_
    filter_upwards [hsrc] with s hs
    simpa only [Real.norm_eq_abs, P] using hs
  have hNy : IntervalIntegrable (fun s => N s * y s) volume 0 t := by
    have hsub : (fun s => P s - Q s) = (fun s => N s * y s) := by
      funext s
      dsimp [P]
      ring
    rw [← hsub]
    exact hPi.sub hq
  have hy : ∀ s ∈ Icc (0 : ℝ) t,
      y s = y 0 + ∫ a in (0 : ℝ)..s, (P a - N a * y a) := by
    simpa only [P, add_sub_cancel_right] using he
  have hd := duhamel_eq_ac (y := y) (P := P) ht hn hi hPi hNy hy
  have hmass := line_loss_lower hT hc hn hNi hl
  rw [hd]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |y 0|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    exact neg_le_neg hmass
  · rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ _s in Icc (0 : ℝ) t, b := by
        refine norm_integral_le_of_norm_le (integrable_const b) ?_
        filter_upwards [hsrc, ae_restrict_mem measurableSet_Icc] with s h hs
        have htail : 0 ≤ ∫ τ in Icc s t, N τ := by
          apply integral_nonneg_of_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact hn τ ⟨hs.1.trans hτ.1, hτ.2⟩
        have hexp : Real.exp (-(∫ τ in Icc s t, N τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr htail)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (-(∫ τ in Icc s t, N τ)) * b :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ ≤ b := mul_le_of_le_one_left hb hexp
      _ = b * t := by rw [line_integral_const ht, sub_zero]

end BoltzmannRelaxation.PartII
