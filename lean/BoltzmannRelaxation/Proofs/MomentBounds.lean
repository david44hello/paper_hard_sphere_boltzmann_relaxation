-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TransferMoments
import all BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1400000

local instance : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩

noncomputable def scaledSize (w : Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z : Torus3 × Vec3, ENNReal.ofReal (f t z ^ 2 / w z.2)

lemma total_square_le_one {M : Vec3 → ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, (∫⁻ z : Torus3 × Vec3, ENNReal.ofReal (f t z ^ 2 / M z.2)) ≤ 1) :
    scaledSize M f ≤ 1 := by
  unfold scaledSize
  calc
    _ ≤ ∫⁻ _t in Ioo (0:ℝ) 1, (1:ℝ≥0∞) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hb t (Ioo_subset_Icc_self ht)
    _ = 1 := by simp [Real.volume_Ioo]

private lemma size_from_weight {w : Vec3 → ℝ} (hw : ∀ v, 0 < w v)
    {L : Vec3 → ℝ} (hL : Continuous L) (hle : ∀ v, w v ≤ L v)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, scaledSize w f ≤ 1 → momentSize 1 φ f ≤ C := by
  have hcts : Continuous (fun v => L v * φ v ^ 2) := by fun_prop
  obtain ⟨C,hC⟩ := hcs.exists_bound_of_continuousOn hcts.continuousOn
  have hu (v : Vec3) : w v * φ v ^ 2 ≤ max C 0 := by
    by_cases hz : φ v = 0
    · simp [hz]
    exact (mul_le_mul_of_nonneg_right (hle v) (sq_nonneg _)).trans
      ((le_abs_self _).trans ((hC v (subset_tsupport φ hz)).trans (le_max_left _ _)))
  refine ⟨ENNReal.ofReal (max C 0),ENNReal.ofReal_lt_top,?_⟩
  intro f hf
  calc
    _ ≤ ENNReal.ofReal (max C 0) * scaledSize w f := by
      unfold scaledSize momentSize
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro t
      simp only [one_mul]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro z
      simp only [← ENNReal.ofReal_mul (le_max_right C 0)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow,← mul_div_assoc,le_div_iff₀ (hw _)]
      calc
        _ = (w z.2 * φ z.2 ^ 2) * f t z ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hu _) (sq_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hf

lemma square_sizes {m θ : ℝ} {u : Vec3} (hm : 0 < m) (hθ : 0 < θ)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    let M := maxwellian m u θ
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    (∀ f, scaledSize M f ≤ 1 → momentSize 1 φ f ≤ C) ∧
    (∀ S, scaledSize (fun v => nu M v * M v) S ≤ 1 → momentSize 1 φ S ≤ C) := by
  intro M
  have hM : Continuous M := by unfold M maxwellian; fun_prop
  have hpos (v) : 0 < M v := maxwellian_pos hm hθ _ _
  obtain ⟨A,hA,hb⟩ := c_maxwellian_bound (by norm_num : (0:ℝ) ≤ 7) hm hθ u
  have hw : NearVBound 7 A M := ⟨hM.measurable,hb⟩
  obtain ⟨c,hc,hl⟩ := near_nu_M_ang_lower m θ u hm hθ
  let L := fun v => (2 * ang v * A) * (∫ w, nearWeight w) * M v
  have hL : Continuous L := by unfold L ang angR; fun_prop
  have hp (v : Vec3) : 0 < nu M v * M v :=
    mul_pos ((mul_pos hc (ang_pos v)).trans_le (hl v)) (hpos v)
  have hu (v : Vec3) : nu M v * M v ≤ L v :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (near_frequency_bound (by norm_num : (6:ℝ) < 7) hA hw v)) (hpos v).le
  obtain ⟨C,hC,h1⟩ := size_from_weight hpos hM (fun _ => le_rfl) hφ hcs
  obtain ⟨D,hD,h2⟩ := size_from_weight hp hL hu hφ hcs
  exact ⟨max C D,max_lt hC hD,fun f h => (h1 f h).trans (le_max_left _ _),
    fun f h => (h2 f h).trans (le_max_right _ _)⟩

end BoltzmannRelaxation.PartII
