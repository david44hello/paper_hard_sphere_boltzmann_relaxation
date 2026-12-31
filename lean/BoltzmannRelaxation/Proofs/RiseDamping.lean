-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma rise_comparison_on_interval
    {g G H : ℝ → ℝ} {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hstart : g a ≤ 0)
    (he : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable G volume 0 r ∧
      g r = g 0 + ∫ s in (0 : ℝ)..r, G s)
    (hi : IntegrableOn H (Icc (0 : ℝ) t) volume)
    (hn : ∀ s, 0 ≤ H s)
    (hr : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ g s → G s ≤ H s) :
    g t ≤ ∫ s in Icc (0 : ℝ) t, H s := by
  have ht := ha.trans hat
  have hit := (he t ⟨ht, le_rfl⟩).1
  have hiG : IntegrableOn G (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hit
  let q := fun r : ℝ => max 0 (min r t)
  have hq : ∀ r, q r ∈ Icc (0 : ℝ) t :=
    fun r => ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hqe : ∀ r ∈ Icc (0 : ℝ) t, q r = r := by
    intro r hr'
    unfold q
    rw [min_eq_left hr'.2, max_eq_right hr'.1]
  have hqc : Continuous q := by unfold q; fun_prop
  have hprim : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, G s) (Icc 0 t) := by
    have hi' : IntegrableOn G (uIcc (0 : ℝ) t) volume := by
      rw [uIcc_of_le ht]
      exact hiG
    rw [← uIcc_of_le ht]
    first
    | exact continuousOn_primitive_interval hi'
    | exact intervalIntegral.continuousOn_primitive_interval hi'
  let y := fun r => g 0 + ∫ s in (0 : ℝ)..q r, G s
  have hy : Continuous y :=
    continuous_const.add (hprim.comp_continuous hqc hq)
  have hye : ∀ r ∈ Icc (0 : ℝ) t, y r = g r := by
    intro r hr'
    unfold y
    rw [hqe r hr']
    exact (he r hr').2.symm
  let E := ∫ s in Icc (0 : ℝ) t, H s
  have hE : 0 ≤ E := integral_nonneg hn
  rw [ae_restrict_iff' measurableSet_Icc] at hr
  have hstep : ∀ r ∈ Icc a t, (∀ s ∈ Icc r t, 0 ≤ y s) →
      y t - y r ≤ E := by
    intro r hrt hhigh
    have hr0 : r ∈ Icc (0 : ℝ) t := ⟨ha.trans hrt.1, hrt.2⟩
    have hi₁ := (he r hr0).1
    have hi₂ := hi₁.symm.trans hit
    have hi₃ : IntegrableOn G (Icc r t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hrt.2).mp hi₂
    have hsub : Icc r t ⊆ Icc (0 : ℝ) t :=
      Icc_subset_Icc hr0.1 le_rfl
    calc
      y t - y r = ∫ s in Icc r t, G s := by
        unfold y
        rw [hqe t ⟨ht, le_rfl⟩, hqe r hr0,
          ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
          intervalIntegral.integral_of_le hrt.2, integral_Icc_eq_integral_Ioc]
        ring
      _ ≤ ∫ s in Icc r t, H s := by
        apply integral_mono_ae hi₃ (hi.mono_set hsub)
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae hr] with s hs hrs
        apply hrs ⟨hrt.1.trans hs.1, hs.2⟩
        rw [← hye s (hsub hs)]
        exact hhigh s hs
      _ ≤ E :=
        setIntegral_mono_set hi (ae_of_all _ hn)
          (ae_of_all _ fun _ hs => hsub hs)
  have h := c_primitive_comparison (L := 0) hat hy hE hstep
  rw [hye t ⟨ht, le_rfl⟩, hye a ⟨ha, hat⟩,
    max_eq_right hstart, zero_add] at h
  exact h

private lemma rise_exponential_primitive (c a A : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let y := fun s : ℝ => Real.exp (-(c * (s - a))) * A
    y r = y 0 + ∫ s in (0 : ℝ)..r, -(c * y s) := by
  intro y
  have hpath : ∀ s : ℝ, cdPath c (y 0) (fun _ => 0) s = y s := by
    intro s
    simp only [cdPath, mul_zero, integral_zero, add_zero]
    unfold y
    rw [← mul_assoc, ← Real.exp_add]
    rw [show -c * s + -(c * (0 - a)) = -(c * (s - a)) by ring]
  have hz : IntegrableOn (fun s : ℝ => Real.exp (c * s) * (0 : ℝ))
      (Icc (0 : ℝ) r) volume := by
    simp
  have h := cd_path_eq (r := c) (a := y 0) (F := fun _ => 0) hr hz
  rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc]
  simpa only [hpath, zero_sub] using h

/-- Damping absorbs a uniform error and leaves only the accumulated varying forcing. -/
lemma rise_damping {d F f : ℝ → ℝ} {a t c A b ε C : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : Measurable d)
    (hstart : d a ≤ A)
    (he : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable F volume 0 r ∧
      d r = d 0 + ∫ s in (0 : ℝ)..r, F s)
    (hi : IntegrableOn f (Icc (0 : ℝ) t) volume) (hn : ∀ s, 0 ≤ f s)
    (hr : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ d s →
      F s + c * d s ≤ c * b + (ε + C * f s)) :
    d t ≤ Real.exp (-(c * (t-a))) * A + b +
      (ε * t + C * ∫ s in Icc (0 : ℝ) t, f s) := by
  let y := fun s : ℝ => Real.exp (-(c * (s - a))) * A
  have hya : y a = A := by simp [y]
  have hy : ∀ s, 0 ≤ y s :=
    fun s => mul_nonneg (Real.exp_pos _).le hA
  have hzero : d a - y a - b ≤ 0 := by
    rw [hya]
    linarith
  have hneg : Continuous (fun s : ℝ => -(c * y s)) := by
    unfold y
    fun_prop
  have hprim : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => F s - -(c * y s)) volume 0 r ∧
      d r - y r - b = d 0 - y 0 - b +
        ∫ s in (0 : ℝ)..r, (F s - -(c * y s)) := by
    intro r hrt
    obtain ⟨hFr, hde⟩ := he r hrt
    have hni : IntervalIntegrable (fun s => -(c * y s)) volume 0 r :=
      hneg.intervalIntegrable _ _
    have hyp : y r = y 0 + ∫ s in (0 : ℝ)..r, -(c * y s) :=
      rise_exponential_primitive c a A hrt.1
    refine ⟨hFr.sub hni, ?_⟩
    rw [intervalIntegral.integral_sub hFr hni, hde, hyp]
    ring
  have hforce : ∀ᵐ s ∂volume.restrict (Icc a t),
      0 ≤ d s - y s - b → F s - -(c * y s) ≤ ε + C * f s := by
    filter_upwards [hr] with s hs
    intro hhigh
    have hds : 0 ≤ d s := by linarith [hy s]
    have hcy : c * (y s + b) ≤ c * d s :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith [hs hds]
  have hconst : Integrable (fun _ : ℝ => ε)
      (volume.restrict (Icc (0 : ℝ) t)) :=
    (continuous_const : Continuous (fun _ : ℝ => ε)).integrableOn_Icc
  have hfi : Integrable f (volume.restrict (Icc (0 : ℝ) t)) := hi
  have hmul : Integrable (fun s => C * f s)
      (volume.restrict (Icc (0 : ℝ) t)) :=
    hfi.const_mul C
  have h := rise_comparison_on_interval
    (g := fun s => d s - y s - b)
    (G := fun s => F s - -(c * y s))
    (H := fun s => ε + C * f s)
    ha hat hzero hprim (hconst.add hmul)
    (fun s => add_nonneg hε (mul_nonneg hC (hn s))) hforce
  have hεint : (∫ _s in Icc (0 : ℝ) t, ε) = ε * t := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (ha.trans hat),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [integral_add hconst hmul, hεint, integral_const_mul] at h
  change d t ≤ y t + b + (ε * t + C * ∫ s in Icc (0 : ℝ) t, f s)
  linarith

end BoltzmannRelaxation.PartII
