-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.WeakDefs
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

private abbrev TDPhase := Torus3 × Vec3

private noncomputable abbrev TDL1 := Lp ℝ 1 (volume : Measure TDPhase)

private lemma td_to_l1 {ψ : TDPhase → ℝ}
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∃ u : TDL1, ⇑u =ᵐ[volume] ψ := by
  have hi : Integrable ψ volume := hc.integrable_of_hasCompactSupport hs
  have hp : MemLp ψ 1 volume := memLp_one_iff_integrable.mpr hi
  exact ⟨hp.toLp ψ, hp.coeFn_toLp⟩

private lemma td_norm_sub {u v : TDL1} {ψ χ : TDPhase → ℝ}
    (hu : ⇑u =ᵐ[volume] ψ) (hv : ⇑v =ᵐ[volume] χ) :
    (∫ z, ‖ψ z - χ z‖) = ‖u - v‖ := by
  calc
    (∫ z, ‖ψ z - χ z‖) = ∫ z, ‖(u - v) z‖ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v, hu, hv] with z hz hz₁ hz₂
      change (u - v) z = u z - v z at hz
      change ‖ψ z - χ z‖ = ‖(u - v) z‖
      rw [hz, hz₁, hz₂]
    _ = ‖u - v‖ := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
      · rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun z => norm_nonneg ((u - v) z))
          (Lp.aestronglyMeasurable (u - v)).norm]
        refine congrArg ENNReal.toReal (lintegral_congr fun z => ?_)
        change ENNReal.ofReal (‖(u - v) z‖₊ : ℝ) =
          (‖(u - v) z‖₊ : ℝ≥0∞)
        exact ENNReal.ofReal_eq_coe_nnreal (‖(u - v) z‖₊).property
      · exact Lp.aestronglyMeasurable (u - v)

private lemma td_countably_generated :
    MeasurableSpace.CountablyGenerated TDPhase := by
  first
  | infer_instance
  | rw [BorelSpace.measurable_eq (α := TDPhase)]
    infer_instance

set_option maxHeartbeats 1000000 in
private lemma td_second_countable :
    SecondCountableTopology TDL1 := by
  letI : MeasurableSpace.CountablyGenerated TDPhase := td_countably_generated
  letI : SigmaFinite (volume : Measure TDPhase) := by infer_instance
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  change SecondCountableTopology (Lp ℝ 1 (volume : Measure TDPhase))
  infer_instance

set_option maxHeartbeats 1000000 in
private lemma td_countable_family :
    ∃ φ : ℕ → TDPhase → ℝ,
      (∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) ∧
      ∀ ψ : TDPhase → ℝ, Continuous ψ → HasCompactSupport ψ →
        ∀ δ : ℝ, 0 < δ → ∃ j, (∫ z, ‖ψ z - φ j z‖) < δ := by
  classical
  letI : SecondCountableTopology TDL1 := td_second_countable
  let S : Set TDL1 := {u | ∃ ψ : TDPhase → ℝ,
    Continuous ψ ∧ HasCompactSupport ψ ∧ ⇑u =ᵐ[volume] ψ}
  haveI : Nonempty ↥S := by
    have hc : Continuous (fun _ : TDPhase => (0 : ℝ)) := continuous_const
    have hs : HasCompactSupport (fun _ : TDPhase => (0 : ℝ)) := by
      simp [HasCompactSupport, tsupport, Function.support]
    obtain ⟨u, hu⟩ := td_to_l1 hc hs
    exact ⟨⟨u, (fun _ : TDPhase => (0 : ℝ)), hc, hs, hu⟩⟩
  letI : SecondCountableTopology ↥S := by infer_instance
  letI : TopologicalSpace.SeparableSpace ↥S := by infer_instance
  let a : ℕ → ↥S := TopologicalSpace.denseSeq ↥S
  have hd : DenseRange a := TopologicalSpace.denseRange_denseSeq ↥S
  have hr : ∀ j : ℕ, ∃ ψ : TDPhase → ℝ,
      Continuous ψ ∧ HasCompactSupport ψ ∧
        ⇑((a j).val) =ᵐ[volume] ψ :=
    fun j => (a j).property
  let φ : ℕ → TDPhase → ℝ := fun j => Classical.choose (hr j)
  have hφ : ∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j) ∧
      ⇑((a j).val) =ᵐ[volume] φ j :=
    fun j => Classical.choose_spec (hr j)
  refine ⟨φ, fun j => ⟨(hφ j).1, (hφ j).2.1⟩, ?_⟩
  intro ψ hc hs δ hδ
  obtain ⟨u, hu⟩ := td_to_l1 hc hs
  let U : ↥S := ⟨u, ψ, hc, hs, hu⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hd U) δ hδ
  have hj' : dist u (a j).val < δ := hj
  rw [dist_eq_norm] at hj'
  refine ⟨j, ?_⟩
  rw [td_norm_sub hu (hφ j).2.2]
  exact hj'

private lemma td_integrable_mul {W : ℝ} {F ψ : TDPhase → ℝ}
    (hm : Measurable F) (hb : ∀ᵐ z ∂volume, |F z| ≤ W)
    (hi : Integrable ψ volume) :
    Integrable (fun z => F z * ψ z) volume := by
  refine (hi.norm.const_mul W).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hb] with z hz
  change ‖F z * ψ z‖ ≤ W * ‖ψ z‖
  rw [norm_mul, Real.norm_eq_abs (F z)]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

private lemma td_pairing_bound {W : ℝ} {F ψ χ : TDPhase → ℝ}
    (hm : Measurable F) (hb : ∀ᵐ z ∂volume, |F z| ≤ W)
    (hi : Integrable ψ volume) (hj : Integrable χ volume) :
    dist (∫ z, F z * ψ z) (∫ z, F z * χ z) ≤
      W * ∫ z, ‖ψ z - χ z‖ := by
  have h₁ := td_integrable_mul hm hb hi
  have h₂ := td_integrable_mul hm hb hj
  rw [dist_eq_norm, ← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ z, ‖F z * ψ z - F z * χ z‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, W * ‖ψ z - χ z‖ := by
      refine integral_mono_ae (h₁.sub h₂).norm
        ((hi.sub hj).norm.const_mul W) ?_
      filter_upwards [hb] with z hz
      change ‖F z * ψ z - F z * χ z‖ ≤ W * ‖ψ z - χ z‖
      rw [← mul_sub, norm_mul, Real.norm_eq_abs (F z)]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = W * ∫ z, ‖ψ z - χ z‖ := by
      rw [integral_const_mul]

private lemma td_small_error {W ε d : ℝ}
    (hW : 0 ≤ W) (hd : 0 ≤ d)
    (h : d < ε / (2 * (W + 1))) :
    W * d < ε / 2 := by
  have hp : 0 < 2 * (W + 1) :=
    mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hW zero_lt_one)
  calc
    W * d ≤ (W + 1) * d :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd
    _ < ε / 2 := by
      rw [lt_div_iff₀ zero_lt_two, mul_comm (W + 1), mul_assoc,
        mul_comm (W + 1)]
      exact (lt_div_iff₀ hp).mp h

/-- Compactly supported continuous tests on phase space have a countable determining subfamily on each bounded ball. -/
lemma determining_tests :
    ∃ φ : ℕ → Torus3 × Vec3 → ℝ, (∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) ∧
      ∀ (W : ℝ), 0 ≤ W → ∀ (h : ℕ → Torus3 × Vec3 → ℝ) (g : Torus3 × Vec3 → ℝ),
        (∀ n, Measurable (h n)) → Measurable g →
        (∀ n, ∀ᵐ z ∂volume, |h n z - g z| ≤ W) →
        (∀ j, Tendsto (fun n => ∫ z, (h n z - g z) * φ j z) atTop (𝓝 0)) →
        WeakTo h g := by
  obtain ⟨φ, hφ, hd⟩ := td_countable_family
  refine ⟨φ, hφ, ?_⟩
  intro W hW h g hm hg hb hlim ψ hc hs
  have hi : Integrable ψ volume := hc.integrable_of_hasCompactSupport hs
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hδ : 0 < ε / (2 * (W + 1)) :=
    div_pos hε (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hW zero_lt_one))
  obtain ⟨j, hj⟩ := hd ψ hc hs (ε / (2 * (W + 1))) hδ
  have hj' : Integrable (φ j) volume :=
    (hφ j).1.integrable_of_hasCompactSupport (hφ j).2
  have hn : 0 ≤ ∫ z, ‖ψ z - φ j z‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hsmall := td_small_error hW hn hj
  have hconv := Metric.tendsto_nhds.mp (hlim j) (ε / 2) (half_pos hε)
  filter_upwards [hconv] with n hn'
  have hbound := td_pairing_bound (F := fun z => h n z - g z)
    ((hm n).sub hg) (hb n) hi hj'
  calc
    dist (∫ z, (h n z - g z) * ψ z) 0 ≤
        dist (∫ z, (h n z - g z) * ψ z) (∫ z, (h n z - g z) * φ j z) +
        dist (∫ z, (h n z - g z) * φ j z) 0 :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (lt_of_le_of_lt hbound hsmall) hn'
    _ = ε := add_halves ε

end BoltzmannRelaxation.PartII
