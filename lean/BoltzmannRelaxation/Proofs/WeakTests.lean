-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.WeakDefs
import all BoltzmannRelaxation.Proofs.PartC
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma weak_test_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d ψ : α → ℝ} {B : ℝ}
    (hd : Measurable d) (hbd : ∀ᵐ z ∂μ, |d z| ≤ B)
    (hψ : Integrable ψ μ) :
    Integrable (fun z => d z * ψ z) μ ∧
      ‖∫ z, d z * ψ z ∂μ‖ ≤ B * ∫ z, ‖ψ z‖ ∂μ := by
  have hmaj : Integrable (fun z => B * ‖ψ z‖) μ :=
    hψ.norm.const_mul B
  have hle : ∀ᵐ z ∂μ, ‖d z * ψ z‖ ≤ B * ‖ψ z‖ := by
    filter_upwards [hbd] with z hz
    rw [norm_mul, Real.norm_eq_abs (d z)]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hi : Integrable (fun z => d z * ψ z) μ :=
    hmaj.mono' (hd.aestronglyMeasurable.mul hψ.aestronglyMeasurable) hle
  refine ⟨hi, ?_⟩
  calc
    ‖∫ z, d z * ψ z ∂μ‖ ≤ ∫ z, ‖d z * ψ z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, B * ‖ψ z‖ ∂μ := integral_mono_ae hi.norm hmaj hle
    _ = B * ∫ z, ‖ψ z‖ ∂μ := by rw [integral_const_mul]

set_option maxHeartbeats 1200000 in
private lemma weak_test_approx {ψ : Torus3 × Vec3 → ℝ}
    (hψ : Integrable ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Torus3 × Vec3 → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
      Integrable φ ∧ (∫ z, ‖ψ z - φ z‖) ≤ δ := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  letI : Measure.Regular (volume : Measure (Torus3 × Vec3)) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hm := hψ.aestronglyMeasurable.aemeasurable
  let u := hm.mk ψ
  have he : ψ =ᵐ[volume] u := hm.ae_eq_mk
  have hu : Integrable u := hψ.congr he
  have hum : Measurable u := hm.measurable_mk
  first
  | obtain ⟨φ, h₁, h₂, h₃⟩ :=
      hu.exists_hasCompactSupport_integral_sub_le hδ
  | obtain ⟨φ, h₁, h₂, h₃⟩ :=
      hu.exists_hasCompactSupport_integral_sub_le hum hδ
  | obtain ⟨φ, h₁, h₂, h₃⟩ :=
      hu.exists_hasCompactSupport_integral_sub_le hδ hum
  | obtain ⟨φ, h₁, h₂, h₃⟩ :=
      hu.exists_hasCompactSupport_integral_sub_le δ hδ
  refine ⟨φ, h₃.1, h₁, h₃.2, ?_⟩
  have heq : (∫ z, ‖ψ z - φ z‖) = ∫ z, ‖u z - φ z‖ := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  rw [heq]
  exact h₂

/-- On a bounded ball, convergence against compact continuous tests extends to all L¹ tests. -/
lemma weak_tests {g : ℕ → Torus3 × Vec3 → ℝ} {f : Torus3 × Vec3 → ℝ}
    (hw : WeakTo g f) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ n, Measurable (g n)) (hf : Measurable f)
    (hbd : ∀ n, ∀ᵐ z ∂volume, |g n z - f z| ≤ B) :
    ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, (g n z - f z) * ψ z) atTop (𝓝 0) := by
  intro ψ hψ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hB : 0 < B + 1 := add_pos_of_nonneg_of_pos hb zero_lt_one
  let δ := (ε / 2) / (B + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hB
  have hδB : B * δ ≤ ε / 2 := by
    calc
      B * δ = δ * B := mul_comm _ _
      _ ≤ δ * (B + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ hB.ne'
  obtain ⟨φ, hc, hs, hiφ, hclose⟩ := weak_test_approx hψ hδ
  filter_upwards [Metric.tendsto_nhds.mp (hw φ hc hs) (ε / 2) (half_pos hε)]
    with n hn
  let d : Torus3 × Vec3 → ℝ := fun z => g n z - f z
  have hd : Measurable d := (hg n).sub hf
  have hdn : ∀ᵐ z ∂volume, |d z| ≤ B := hbd n
  have hi := (weak_test_mul hd hdn hψ).1
  have hj := (weak_test_mul hd hdn hiφ).1
  have herr : dist (∫ z, d z * ψ z) (∫ z, d z * φ z) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub hi hj]
    simp only [← mul_sub]
    exact (weak_test_mul hd hdn (hψ.sub hiφ)).2.trans
      ((mul_le_mul_of_nonneg_left hclose hb).trans hδB)
  change dist (∫ z, d z * φ z) 0 < ε / 2 at hn
  change dist (∫ z, d z * ψ z) 0 < ε
  calc
    dist (∫ z, d z * ψ z) 0 ≤
        dist (∫ z, d z * ψ z) (∫ z, d z * φ z) +
          dist (∫ z, d z * φ z) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt herr hn
    _ = ε := add_halves ε

end BoltzmannRelaxation.PartII
