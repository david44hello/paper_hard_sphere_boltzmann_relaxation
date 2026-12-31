-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma weighted_error_of_dom {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w b : α → ℝ)
    (hw : Measurable w) (hb : Integrable b μ) (hbn : ∀ z, 0 ≤ b z)
    (e : ℕ → α → ℝ) (he : ∀ n, Measurable (e n))
    (hdom : ∀ n, ∀ᵐ z ∂μ, w z * |e n z| ≤ b z)
    (hl : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |e n z| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (w z * |e n z|) ∂μ)
      atTop (𝓝 0) := by
  let S : ℕ → Set α := fun k => {z | (k : ℝ) < w z}
  let tail : ℕ → α → ℝ := fun k => (S k).indicator b
  have hS (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_lt measurable_const hw
  have hti (k : ℕ) : Integrable (tail k) μ :=
    hb.indicator (hS k)
  have htb (k : ℕ) (z : α) : 0 ≤ tail k z ∧ tail k z ≤ b z := by
    by_cases hz : z ∈ S k
    · simp [tail, hz, hbn z]
    · simp [tail, hz, hbn z]
  have hreal : Tendsto (fun k => ∫ z, tail k z ∂μ) atTop
      (𝓝 (∫ _z : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b
      (fun k => (hti k).aestronglyMeasurable) hb ?_ ?_
    · intro k
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (htb k z).1]
      exact (htb k z).2
    · refine Eventually.of_forall fun z => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (w z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hz : z ∉ S k := by
        change ¬ (k : ℝ) < w z
        exact not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hk))
      simp [tail, hz]
  rw [integral_zero] at hreal
  let V : ℕ → ℝ≥0∞ := fun k => ∫⁻ z, ENNReal.ofReal (tail k z) ∂μ
  have hV : Tendsto V atTop (𝓝 0) := by
    have h : Tendsto (fun k => ENNReal.ofReal (∫ z, tail k z ∂μ))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hreal
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hti k)
      (Eventually.of_forall fun z => (htb k z).1)
  let U : ℕ → ℝ≥0∞ := fun n => ∫⁻ z, ENNReal.ofReal |e n z| ∂μ
  change Tendsto U atTop (𝓝 0) at hl
  have hscale (k : ℕ) :
      Tendsto (fun n => (k : ℝ≥0∞) * U n) atTop (𝓝 0) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
    | succ k ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, zero_add] using ih.add hl
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (not_lt_of_ge bot_le ha).elim
  · intro a ha
    obtain ⟨k, hk⟩ : ∃ k, V k < a :=
      (hV.eventually (gt_mem_nhds ha)).exists
    have hconst : Tendsto (fun _ : ℕ => V k) atTop (𝓝 (V k)) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun n => (k : ℝ≥0∞) * U n + V k)
        atTop (𝓝 (V k)) := by
      simpa only [zero_add] using (hscale k).add hconst
    filter_upwards [hlim.eventually (gt_mem_nhds hk)] with n hn
    have hn' : (k : ℝ≥0∞) * U n + V k < a := hn
    refine lt_of_le_of_lt ?_ hn'
    have habs : Measurable (fun z => |e n z|) := by
      simpa only [Real.norm_eq_abs] using (he n).norm
    have hm : Measurable (fun z => ENNReal.ofReal |e n z|) :=
      ENNReal.continuous_ofReal.measurable.comp habs
    have hkm : Measurable
        (fun z => (k : ℝ≥0∞) * ENNReal.ofReal |e n z|) :=
      measurable_const.mul hm
    change (∫⁻ z, ENNReal.ofReal (w z * |e n z|) ∂μ) ≤
      (k : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal |e n z| ∂μ) +
        (∫⁻ z, ENNReal.ofReal (tail k z) ∂μ)
    rw [← lintegral_const_mul _ hm, ← lintegral_add_left hkm]
    apply lintegral_mono_ae
    filter_upwards [hdom n] with z hz
    by_cases hsmall : w z ≤ (k : ℝ)
    · have hle : ENNReal.ofReal (w z * |e n z|) ≤
          (k : ℝ≥0∞) * ENNReal.ofReal |e n z| := by
        have h := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hsmall (abs_nonneg (e n z)))
        simpa [ENNReal.ofReal_mul (Nat.cast_nonneg k)] using h
      exact hle.trans (le_add_of_nonneg_right bot_le)
    · have hmem : z ∈ S k := lt_of_not_ge hsmall
      have hle : ENNReal.ofReal (w z * |e n z|) ≤
          ENNReal.ofReal (tail k z) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [tail, hmem] using hz
      exact hle.trans (le_add_of_nonneg_left bot_le)

/-- Uniform polynomial tails upgrade integral convergence of the source to weight two. -/
lemma weighted_error {p C : ℝ} (hp : 6 < p) (hC : 0 ≤ C)
    {T : ℝ} (e : ℕ → ℝ × Torus3 × Vec3 → ℝ)
    (he : ∀ n, Measurable (e n))
    (hb : ∀ n, ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) T)).prod volume,
      |e n z| ≤ C * ang z.2.2 ^ (1-p))
    (hl : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |e n z|
      ∂(volume.restrict (Ioo (0:ℝ) T)).prod volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (ang z.2.2 ^ 2 * |e n z|)
      ∂(volume.restrict (Ioo (0:ℝ) T)).prod volume) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let ν : Measure (Torus3 × Vec3) := volume
  letI : IsFiniteMeasure μ := ⟨by
    simp [μ, Real.volume_Ioo]⟩
  let w : ℝ × Torus3 × Vec3 → ℝ := fun z => ang z.2.2 ^ 2
  let b : ℝ × Torus3 × Vec3 → ℝ :=
    fun z => C * ang z.2.2 ^ ((3 : ℝ) - p)
  have ham : Measurable (fun z : ℝ × Torus3 × Vec3 => ang z.2.2) :=
    c_ang_meas.comp measurable_snd.snd
  have hw : Measurable w := ham.pow_const 2
  have hbm : Measurable b :=
    measurable_const.mul (ham.pow_const ((3 : ℝ) - p))
  have hbn (z : ℝ × Torus3 × Vec3) : 0 ≤ b z :=
    mul_nonneg hC (Real.rpow_nonneg (ang_pos z.2.2).le _)
  have hphase : Integrable
      (fun z : Torus3 × Vec3 => C * ang z.2 ^ ((3 : ℝ) - p)) ν := by
    have hk := (c_kernel_aux (p := p - 1) (by linarith)).2
    rw [show (2 : ℝ) - (p - 1) = 3 - p by ring] at hk
    exact hk.const_mul C
  have hbi : Integrable b (μ.prod ν) := by
    have hm : AEStronglyMeasurable b (μ.prod ν) :=
      hbm.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun _ => hphase
    · exact integrable_const
        (∫ z : Torus3 × Vec3, ‖C * ang z.2 ^ ((3 : ℝ) - p)‖ ∂ν)
  refine weighted_error_of_dom (μ.prod ν) w b hw hbi hbn e he ?_ hl
  intro n
  filter_upwards [hb n] with z hz
  calc
    w z * |e n z| ≤ w z * (C * ang z.2.2 ^ (1 - p)) :=
      mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ = b z := by
      dsimp [w, b]
      rw [mul_left_comm, show (3 : ℝ) - p = 2 + (1 - p) by ring,
        Real.rpow_add (ang_pos _), Real.rpow_two]

end BoltzmannRelaxation.PartII
