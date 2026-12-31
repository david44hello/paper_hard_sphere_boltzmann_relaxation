-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TransferMoments
import all BoltzmannRelaxation.Proofs.WeakTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1800000

local instance : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩

private lemma size_of_bound {T B : ℝ} (hT : 0 < T) {φ : Vec3 → ℝ} (hφ : Continuous φ)
    (f : ℝ → Torus3 × Vec3 → ℝ)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ z ∂volume, |f t z| ≤ B) :
    momentSize T φ f ≤ ∫⁻ v, ENNReal.ofReal ((B * φ v)^2) := by
  let b := ∫⁻ v, ENNReal.ofReal ((B * φ v)^2)
  unfold momentSize
  calc
    _ ≤ ∫⁻ _t in Ioo (0:ℝ) 1, b := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h : T*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩
      calc
        _ ≤ ∫⁻ z : Torus3 × Vec3, ENNReal.ofReal ((B * φ z.2)^2) := by
          apply lintegral_mono_ae
          filter_upwards [hb (T*t) h] with z hz
          apply ENNReal.ofReal_le_ofReal
          rw [mul_pow,mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hz.trans (le_abs_self _))) (sq_nonneg _)
        _ = b := by
          change (∫⁻ z, (fun v => ENNReal.ofReal ((B * φ v)^2)) (Prod.snd z)
            ∂(volume : Measure (Torus3 × Vec3))) = b
          rw [Measure.volume_eq_prod]
          exact measurePreserving_snd.lintegral_comp (f := fun v => ENNReal.ofReal ((B * φ v)^2)) (by fun_prop)
    _ = b := by simp [Real.volume_Ioo]

private lemma weak_scalar {T B : ℝ} (hT : 0 < T)
    {g : ℕ → ℝ → Torus3 × Vec3 → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (g n)))
    (hb : ∀ n, ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ z ∂volume, |g n t z| ≤ B)
    (hw : ∀ ψ : ℝ × Torus3 × Vec3 → ℝ, Integrable ψ stMeasure →
      Tendsto (fun n => ∫ z, g n (T*z.1) z.2 * ψ z ∂stMeasure) atTop (𝓝 0))
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (ψ : ℝ × Torus3 → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun n => ∫ x : ℝ × Torus3, ψ x *
      (∫ v, g n (T*x.1) (x.2,v) * φ v) ∂txMeasure) atTop (𝓝 0) := by
  let u := fun z : ℝ × Torus3 × Vec3 => ψ (z.1,z.2.1) * φ z.2.2
  have hu : Integrable u stMeasure := by
    rw [stMeasure_eq_restrict]
    have hs := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      ((isCompact_univ (X := Torus3)).prod hcs)
    have hc : Continuous u := by unfold u; fun_prop
    have he : (Ioo (0:ℝ) 1 ×ˢ (Set.univ : Set (Torus3 × Vec3))).indicator u =
        (Ioo (0:ℝ) 1 ×ˢ ((Set.univ : Set Torus3) ×ˢ tsupport φ)).indicator u := by
      funext z
      by_cases hz : z.2.2 ∈ tsupport φ
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz, u, image_eq_zero_of_notMem_tsupport hz]
    change IntegrableOn u (Ioo (0:ℝ) 1 ×ˢ (Set.univ : Set (Torus3 × Vec3))) volume
    rw [← integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ),he,
      integrable_indicator_iff (measurableSet_Ioo.prod (MeasurableSet.univ.prod hcs.measurableSet))]
    exact (hc.continuousOn.integrableOn_compact hs).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  refine (hw _ hu).congr' (Eventually.of_forall fun n => ?_)
  let F := fun z : ℝ × Torus3 × Vec3 => g n (T*z.1) z.2 * u z
  have hm' : Measurable (fun z : ℝ × Torus3 × Vec3 => g n (T*z.1) z.2) :=
    (hm n).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hi : Integrable F stMeasure := by
    refine (weak_test_mul (B := B) hm' ?_ hu).1
    rw [stMeasure, Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hb n _ ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩
    · exact measurableSet_le (continuous_abs.measurable.comp hm') measurable_const
  have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0:ℝ) 1))
    (volume : Measure Torus3) (volume : Measure Vec3)
  change MeasurePreserving _ (txMeasure.prod volume) stMeasure at hmp
  change (∫ z, F z ∂stMeasure) = _
  rw [← hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding F,
    integral_prod (fun x => F (MeasurableEquiv.prodAssoc x)) (hmp.integrable_comp_of_integrable hi)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  exact mul_left_comm _ _ _

theorem bounded_diagonal (hav : GLPSFixedMoments) : GLPSLocalBoundedDiagonal := by
  intro d hd T B hT hB g S hm hs hb he hw φ χ hφ hcs hc ht
  have hmom : Integrable (fun v => (B * φ v)^2) := by
    apply (show Continuous (fun v => (B * φ v)^2) by fun_prop).integrable_of_hasCompactSupport
    simp only [sq]
    exact HasCompactSupport.mul_right (HasCompactSupport.mul_left (f := fun _ => B) hcs)
  have hfin := hmom.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at hfin
  have hb' : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ᶠ n in atTop,
      momentSize T φ (g n) ≤ D ∧ momentSize T φ (Function.curry (S n)) ≤ D :=
    ⟨_,hfin,Eventually.of_forall fun n =>
      ⟨size_of_bound hT hφ _ (fun t h => (hb n t h).mono fun _ hv => hv.1),
       size_of_bound hT hφ _ (fun t h => (hb n t h).mono fun _ hv => hv.2)⟩⟩
  have h := diagonal_moments hav hd hT g (fun n => Function.curry (S n)) hm hs he hφ hcs
    hb' (fun _ => 0) (integrable_zero _ _ _) (by
      simp only [sub_zero]
      exact weak_scalar hT hm (fun n t h => (hb n t h).mono fun _ hv => hv.1) hw hφ hcs) χ hc ht
  simpa only [sub_zero] using h.2


end BoltzmannRelaxation.PartII
