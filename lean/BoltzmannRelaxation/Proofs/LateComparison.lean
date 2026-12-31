-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.DecayFrequency
public import BoltzmannRelaxation.Proofs.FixedFinite

import all BoltzmannRelaxation.Proofs.ComparisonPaths

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma late_attenuation (hZ4 : ZhuGainLossZ4)
    {p a t c : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSol p f)
    (hν : ∀ s ≥ a, ∀ᵐ x : Torus3 ∂volume, ∀ v, c ≤ nu (fun w => f s (x,w)) v) :
    ∀ᵐ z ∂volume, |attenuate f t z| ≤ Real.exp (-c * (t-a)) := by
  have ht := ha.trans hat
  have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 |
      c ≤ nuAt f (z.1, shift3D z.1 z.2)} :=
    measurableSet_le measurable_const
      ((meas_nuAt hf.meas).comp (measurable_fst.prodMk core_shift3D_meas))
  have hline : ∀ᵐ w : Torus3 × Vec3 ∂volume, ∀ᵐ s ∂volume.restrict (Icc a t),
      c ≤ nuAt f (s, shift3D s w) := by
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply (c_shift_mp s).quasiMeasurePreserving.ae
      (p := fun z => c ≤ nuAt f (s,z))
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Vec3))).ae
      (hν s hs.1)] with z hz
    exact hz z.2
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hline,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae
      (path_integrability hZ4 hp ht (c_global_on hf ht))] with z hz hi
  let g := fun s => nuAt f (s, shift3D s (shift3D (-t) z))
  have hint : IntegrableOn g (Icc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi.1
  have hsub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc ha le_rfl
  have hn : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s hs.1 _)
  unfold attenuate
  rw [abs_of_pos (Real.exp_pos _),neg_mul]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    c * (t-a) = ∫ _s in Icc a t, c := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hat), smul_eq_mul, mul_comm]
    _ ≤ ∫ s in Icc a t, g s :=
      setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) hz
    _ ≤ ∫ s in Icc (0:ℝ) t, g s := setIntegral_mono_set hint hn (Eventually.of_forall hsub)

/-- Uniform late-time closeness of the damped comparison profiles. -/
lemma late_comparison (hZ4 : ZhuGainLossZ4)
    {p m θ A : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0))
    (hA : 0 ≤ A) (hf0 : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ≥ a, ∀ h : Torus3 × Vec3 → ℝ,
      (∀ z, 0 ≤ h z) → weightedSupENN3D p h ≤ ENNReal.ofReal A →
      weightedSupENN3D p (fun z => comparison f h t z - f t z) ≤ ENNReal.ofReal δ ∧
      weightedSupENN3D p (fun z => comparison f h t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal δ := by
  obtain ⟨ρ,c,hρ,hc,hν⟩ := decay_frequency hp u hm hθ
  have hd := half_pos hδ
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (hconv.eventually (gt_mem_nhds (lt_min hρ hd))))
  have ha0 := (ha a le_rfl).1
  have hlo : ∀ s ≥ a, weightedSupENN3D p (fun z => f s z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (min ρ (δ/2)) := by
    intro s hs
    have hst := (ha s hs).1
    exact c_sup_le (c_diff_finite (by linarith) hm hθ
      (c_finite (c_global_on hf hst) ⟨hst,le_rfl⟩)) (ha s hs).2.le
  have hfreq := fun s (hs : a ≤ s) => hν (f s) (c_slice_meas hf.meas s)
    (hf.nonneg s (ha s hs).1)
    ((hlo s hs).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨T,hT,hsmall⟩ := c_exp_small (add_nonneg hA hA) hc hd
  refine ⟨a + T, by positivity, ?_⟩
  intro t ht h hn hb
  have hat : a ≤ t := by linarith
  have ht0 := ha0.trans hat
  have hdiff : weightedSupENN3D p (fun z => comparison f h t z - f t z) ≤
      ENNReal.ofReal (δ/2) := by
    rw [← c_sup_congr (comparison_difference hZ4 hp ht0 (c_global_on hf ht0) hn t ⟨ht0,le_rfl⟩)]
    apply c_bound_of_ae
    have hi := c_ae_bound (add_nonneg hA hA) (c_sub_bound hA hA hb hf0)
    filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hi,
      late_attenuation hZ4 hp ha0 hat hf hfreq] with z hz hz'
    unfold perturbation
    rw [abs_mul, mul_comm |attenuate f t z|, ← mul_assoc]
    exact (mul_le_mul hz hz' (abs_nonneg _) (add_nonneg hA hA)).trans
      (hsmall (t-a) (by linarith)).le
  refine ⟨hdiff.trans (ENNReal.ofReal_le_ofReal (half_le_self hδ.le)), ?_⟩
  have hfm := (hlo t hat).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  simpa only [add_halves] using c_triangle hd.le hd.le hdiff hfm

end BoltzmannRelaxation.PartII
