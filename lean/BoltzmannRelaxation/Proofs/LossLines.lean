-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialBarrier
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Positivity of the loss in velocity slices gives the same bound on almost every characteristic after time T. -/
lemma eventual_loss_lines {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) {c T : ℝ}
    (hl : ∀ t ≥ T, ∀ᵐ x : Torus3 ∂volume, ∀ v, c ≤ nu (fun w => f t (x, w)) v) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume, ∀ t ≥ T, ∀ᵐ s ∂volume.restrict (Icc T t),
      c ≤ nuChar f z s := by
  have hmeas : Measurable (fun q : ℝ × (Torus3 × Vec3) => nuChar f q.2 q.1) :=
    (measurable_nu_spatial hf).comp (measurable_fst.prodMk measurable_shift3D)
  have hall : ∀ n : ℕ, ∀ᵐ z : Torus3 × Vec3 ∂volume,
      ∀ᵐ s ∂volume.restrict (Icc T (n : ℝ)), c ≤ nuChar f z s := by
    intro n
    refine ae_time_of_forall_ae_space (fun q => c ≤ nuChar f q.2 q.1)
      (measurableSet_le measurable_const hmeas) ?_
    intro s hs
    have hx : ∀ᵐ z : Torus3 × Vec3 ∂volume,
        ∀ v, c ≤ nu (fun w => f s (z.1, w)) v := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (hl s hs.1)
    filter_upwards [(shift3D_measurePreserving s).quasiMeasurePreserving.ae hx] with z hz
    exact hz z.2
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with z hz t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hn) (hz n)

/-- The same temperature and mass parameters serve all times in this estimate. -/
lemma eventual_polynomial {f : ℝ → Torus3 × Vec3 → ℝ} {m θ : ℝ} {u : Vec3}
    (hs : IsMild3DSol 12 f) (hm : 0 < m) (hθ : 0 < θ)
    (hc : Tendsto (fun t => weightedNorm3D 12 (fun z => f t z - maxwellian m u θ z.2))
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T P : ℝ, 0 ≤ T ∧ 0 < P ∧
      (∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal (P / 2)) ∧
      ∀ t ≥ T, weightedSupENN3D 12 (fun z => f t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal δ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_order.1 hc).2 δ hδ))
  have hT0 := (hT T le_rfl).1
  have hlate : ∀ t ≥ T, weightedSupENN3D 12 (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal δ := by
    intro t ht
    obtain ⟨a, b⟩ := hT t ht
    have hfin := c_finite (c_global_on hs a) (show t ∈ Icc (0 : ℝ) t from ⟨a, le_rfl⟩)
    exact c_sup_le (c_diff_finite (by norm_num) hm hθ hfin) b.le
  obtain ⟨A, hA, ha⟩ := hs.bounded_on_Icc T hT0
  obtain ⟨B, hB, hb⟩ := c_max_sup (by norm_num : (0 : ℝ) ≤ 12) hm hθ u
  refine ⟨T, 2 * (A + δ + B), hT0, by positivity, ?_, hlate⟩
  intro t ht
  rcases le_total t T with h|h
  · exact (ha t ⟨ht,h⟩).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact (c_add_back hδ.le hB (hlate t h) hb).trans (ENNReal.ofReal_le_ofReal (by linarith))

end BoltzmannRelaxation.PartII
