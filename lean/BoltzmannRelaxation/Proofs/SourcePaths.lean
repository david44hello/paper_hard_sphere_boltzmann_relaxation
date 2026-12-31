-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Integrating the weighted defect along free characteristics preserves its total. -/
lemma source_paths {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    {N : ℝ × Torus3 × Vec3 → ℝ} (hm : Measurable N)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume, |N (t, z)| ≤ B)
    (hi : Integrable (fun z => ang z.2.2 ^ 2 * |N z|)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod volume)) :
    ∃ H : Torus3 × Vec3 → ℝ, Integrable H ∧
      (∫ z, H z) = ∫ z, ang z.2.2 ^ 2 * |N z|
        ∂(volume.restrict (Ioo (0 : ℝ) T)).prod volume ∧
      ∀ᵐ z ∂volume,
        (∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), |N (s, shift3D s z)| ≤ B) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          ang z.2 ^ 2 * (∫ s in (0 : ℝ)..t, |N (s, shift3D s z)|) ≤ H z := by
  have hrestrict : (volume : Measure ℝ).restrict (Ioo 0 T) =
      volume.restrict (Ioc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hrestrict] at hi ⊢
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let F : ℝ × Torus3 × Vec3 → ℝ :=
    fun z => ang z.2.2 ^ 2 * |N z|
  let S : ℝ × Torus3 × Vec3 → ℝ × Torus3 × Vec3 :=
    fun z => (z.1, shift3D z.1 z.2)
  let G : ℝ × Torus3 × Vec3 → ℝ := F ∘ S
  have hS : Measurable S := measurable_fst.prodMk core_shift3D_meas
  have ha : Measurable (fun z : ℝ × Torus3 × Vec3 => ang z.2.2) :=
    c_ang_meas.comp (measurable_snd.comp measurable_snd)
  have hNabs : Measurable (fun z => |N z|) := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have hF : Measurable F := by
    simp only [F, pow_two]
    exact (ha.mul ha).mul hNabs
  have hG : Measurable G := hF.comp hS
  have hG0 (s : ℝ) (z : Torus3 × Vec3) : 0 ≤ G (s, z) :=
    mul_nonneg (sq_nonneg (ang z.2)) (abs_nonneg (N (s, shift3D s z)))
  have hslice (s : ℝ) : Measurable (fun z : Torus3 × Vec3 => F (s, z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change Integrable F (μ.prod volume) at hi
  have hiF := (integrable_prod_iff hF.aestronglyMeasurable).mp hi
  have hiG : Integrable G (μ.prod volume) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hiF.1] with s hs
      exact c_shift_integrable (hslice s) hs s
    · refine hiF.2.congr ?_
      filter_upwards with s
      exact (core_shift_integral3D (fun z => ‖F (s, z)‖) (hslice s).norm s).symm
  have hiG' := (integrable_prod_iff' hG.aestronglyMeasurable).mp hiG
  let H : Torus3 × Vec3 → ℝ := fun z => ∫ s, G (s, z) ∂μ
  have hH : Integrable H volume := by
    refine hiG'.2.congr ?_
    filter_upwards with z
    exact integral_congr_ae (Eventually.of_forall fun s =>
      Real.norm_of_nonneg (hG0 s z))
  have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 |
      |N (z.1, shift3D z.1 z.2)| ≤ B} :=
    measurableSet_le (hNabs.comp hS) measurable_const
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  have hbound : ∀ᵐ z : Torus3 × Vec3 ∂volume,
      ∀ᵐ s ∂μ, |N (s, shift3D s z)| ≤ B := by
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [hmem] with s hs
    exact (c_shift_mp s).quasiMeasurePreserving.ae (hb s ⟨hs.1.le, hs.2⟩)
  refine ⟨H, hH, ?_, ?_⟩
  · calc
      (∫ z, H z) = ∫ y, G y ∂μ.prod volume :=
        (integral_prod_symm G hiG).symm
      _ = ∫ s, ∫ z : Torus3 × Vec3, G (s, z) ∂volume ∂μ :=
        integral_prod G hiG
      _ = ∫ s, ∫ z : Torus3 × Vec3, F (s, z) ∂volume ∂μ := by
        apply integral_congr_ae
        filter_upwards with s
        exact core_shift_integral3D (fun z => F (s, z)) (hslice s) s
      _ = ∫ y, F y ∂μ.prod volume :=
        (integral_prod F hi).symm
  · filter_upwards [hbound, hiG'.1] with z hz hiz
    refine ⟨hz, ?_⟩
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    change (∫ s in Ioc (0 : ℝ) t, G (s, z)) ≤
      ∫ s in Ioc (0 : ℝ) T, G (s, z)
    refine setIntegral_mono_set hiz (Eventually.of_forall fun s => hG0 s z) ?_
    filter_upwards with s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩

end BoltzmannRelaxation.PartII
