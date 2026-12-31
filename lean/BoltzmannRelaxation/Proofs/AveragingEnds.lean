-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.SpatialGain
import all BoltzmannRelaxation.Proofs.SpatialGain

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma averaging_ends_cutoff {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1 / 2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ tsupport χ ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Icc δ (1 - δ), χ t = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - δ, 1 / 2 - δ / 2, sub_pos.mpr hd, by linarith⟩
  refine ⟨b, b.contDiff, ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro t ht
    change t ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 2 - δ / 2) at ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    change t ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 2 - δ)
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma averaging_ends_strip_measure (δ : ℝ) :
    txMeasure ((Ioo (0 : ℝ) δ ∪ Ioo (1 - δ) 1) ×ˢ (univ : Set Torus3)) ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  have hs : MeasurableSet (Ioo (0 : ℝ) δ ∪ Ioo (1 - δ) 1) :=
    measurableSet_Ioo.union measurableSet_Ioo
  unfold txMeasure
  rw [Measure.prod_prod, c_torus_volume, mul_one, Measure.restrict_apply hs]
  refine (measure_mono inter_subset_left).trans ?_
  refine (measure_union_le _ _).trans ?_
  simp only [Real.volume_Ioo, sub_zero, sub_sub_cancel, le_refl]

private lemma averaging_ends_time :
    ∀ᵐ z ∂txMeasure, z.1 ∈ Ioo (0 : ℝ) 1 := by
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Torus3)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  rw [txMeasure_eq_restrict]
  filter_upwards [ae_restrict_mem hs] with z hz
  exact hz.1

private lemma averaging_ends_bound
    {a : ℝ × Torus3 → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hm : Measurable a)
    (hb : ∀ᵐ z ∂txMeasure, |a z| ≤ B)
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hone : ∀ t ∈ Icc δ (1 - δ), χ t = 1) :
    (∫⁻ z, ENNReal.ofReal |a z| ∂txMeasure) ≤
      (∫⁻ z, ENNReal.ofReal (|χ z.1| * |a z|) ∂txMeasure) +
        ENNReal.ofReal (B * (δ + δ)) := by
  let s : Set (ℝ × Torus3) :=
    (Ioo (0 : ℝ) δ ∪ Ioo (1 - δ) 1) ×ˢ univ
  have hs : MeasurableSet s :=
    (measurableSet_Ioo.union measurableSet_Ioo).prod MeasurableSet.univ
  have hμ : txMeasure s ≤ ENNReal.ofReal δ + ENNReal.ofReal δ :=
    averaging_ends_strip_measure δ
  let f : ℝ × Torus3 → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (|χ z.1| * |a z|)
  have hχm : Measurable (fun z : ℝ × Torus3 => χ z.1) :=
    hχ.measurable.comp measurable_fst
  have hf : Measurable f := by
    simpa only [f, Pi.mul_apply, Real.norm_eq_abs] using
      (hχm.norm.mul hm.norm).ennreal_ofReal
  calc
    (∫⁻ z, ENNReal.ofReal |a z| ∂txMeasure) ≤
        ∫⁻ z, f z + s.indicator (fun _ => ENNReal.ofReal B) z ∂txMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hb, averaging_ends_time] with z hz ht
      change ENNReal.ofReal |a z| ≤
        f z + s.indicator (fun _ => ENNReal.ofReal B) z
      by_cases he : z ∈ s
      · rw [Set.indicator_of_mem he]
        exact (ENNReal.ofReal_le_ofReal hz).trans (le_add_of_nonneg_left bot_le)
      · have hmid : z.1 ∈ Icc δ (1 - δ) := by
          constructor
          · by_contra! h
            exact he ⟨Or.inl ⟨ht.1, h⟩, mem_univ _⟩
          · by_contra! h
            exact he ⟨Or.inr ⟨h, ht.2⟩, mem_univ _⟩
        have heq : f z = ENNReal.ofReal |a z| := by
          simp [f, hone z.1 hmid]
        rw [heq]
        exact le_add_of_nonneg_right bot_le
    _ ≤ (∫⁻ z, f z ∂txMeasure) + ENNReal.ofReal (B * (δ + δ)) := by
      rw [lintegral_add_left hf, lintegral_indicator hs, lintegral_const,
        Measure.restrict_apply_univ, ENNReal.ofReal_mul hB,
        ENNReal.ofReal_add hδ.le hδ.le]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ bot_le)

/-- Remove time cutoffs using a uniform bound at both endpoints. -/
lemma averaging_ends {a : ℕ → ℝ × Torus3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, Measurable (a n))
    (hb : ∀ n, ∀ᵐ z ∂txMeasure, |a n z| ≤ B)
    (hc : ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0:ℝ) 1 →
      Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (|χ z.1| * |a n z|) ∂txMeasure)
        atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |a n z| ∂txMeasure) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ r from bot_le) hr).elim
  · intro ε hε
    have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal (B * (d + d)))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun d : ℝ => B * (d + d)) := by
        fun_prop
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.comp hcont).tendsto (0 : ℝ)
    have hsmall : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ),
        ENNReal.ofReal (B * (d + d)) < ε :=
      hlim.eventually (gt_mem_nhds hε)
    have hhalf : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    have hpos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d :=
      self_mem_nhdsWithin
    obtain ⟨δ, hδ, hd, herr⟩ :=
      (hpos.and ((hhalf.and hsmall).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨χ, hχ, hsupp, hone⟩ := averaging_ends_cutoff hδ hd
    have ht : Tendsto
        (fun n => (∫⁻ z, ENNReal.ofReal (|χ z.1| * |a n z|) ∂txMeasure) +
          ENNReal.ofReal (B * (δ + δ)))
        atTop (𝓝 (0 + ENNReal.ofReal (B * (δ + δ)))) :=
      (hc χ hχ hsupp).add tendsto_const_nhds
    rw [zero_add] at ht
    filter_upwards [ht.eventually (gt_mem_nhds herr)] with n hn
    exact lt_of_le_of_lt
      (averaging_ends_bound hB hδ (hm n) (hb n) hχ.continuous hone) hn

end BoltzmannRelaxation.PartII
