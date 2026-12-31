-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialDifference
import all BoltzmannRelaxation.Proofs.SpatialDifference
public import BoltzmannRelaxation.Proofs.StrongProduction
public import BoltzmannRelaxation.Proofs.DampedWeight
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Finite-time continuation with a decaying free part and a small generated part.
The data are close in weighted L¹ and in the flux of all their free translates. -/
lemma track (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSol 14 f)
    {A R c T ε : ℝ} (hA : 1 ≤ A) (hR : 0 ≤ R) (hc : 0 < c)
    (hT : 0 < T) (hε : 0 < ε)
    (hb : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal A)
    (hn : ∀ᵐ w ∂volume, (∀ t ≥ 0, IntervalIntegrable (nuChar f w) volume 0 t) ∧
      ∀ t ≥ R, ∀ᵐ s ∂volume.restrict (Icc R t), c ≤ nuChar f w s) :
    ∃ δ P : ℝ, 0 < δ ∧ 0 < P ∧
      ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
        weightedSupENN3D 14 g ≤ ENNReal.ofReal A →
        (∫ z, ang z.2 ^ 2 * |g z - f 0 z|) ≤ δ →
        (∀ t ≥ 0, fluxNorm3D (fun z => g (shift3D (-t) z) - f 0 (shift3D (-t) z)) ≤
          ENNReal.ofReal δ) →
        ∃ h : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSolOn 12 T h ∧ h 0 = g ∧
          (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D 12 (h t) ≤ ENNReal.ofReal P) ∧
          weightedSupENN3D 12 (fun z => h T z - f T z) ≤
            ENNReal.ofReal (Real.exp (-c * (T - R)) * (A + A) + ε) := by
  let L := Real.exp (c * R) * (A + A) + ε + A
  have hA0 : 0 < A := by linarith
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨M, hM, hreach⟩ := c_reach hZ4 (by norm_num : (6:ℝ) < 14)
    (by norm_num : (6:ℝ) < 12) hT hA hL.le
  obtain ⟨W, hW, hfW⟩ := hf.bounded_on_Icc T hT.le
  let P := max M W
  have hMP : M ≤ P := le_max_left _ _
  have hWP : W ≤ P := le_max_right _ _
  have hP : 0 < P := hA0.trans_le (hM.trans hMP)
  obtain ⟨d, hd, hwt⟩ := damped_weight (add_nonneg hP.le hP.le) hε
  obtain ⟨b, hb0, hline⟩ := spatial_difference hZ5 hP.le hT hd
  obtain ⟨δ, hδ, hprod⟩ := strong_production hZ4 hZ5 hP.le hT hb0
  refine ⟨δ, P, hδ, hP, ?_⟩
  intro g hgm hgn hga herr hfree
  have hinit := c_sub_bound hA0.le hA0.le
    (c_lower_weight (by norm_num : (12:ℝ) ≤ 14) hA0.le hga) (hb 0 le_rfl)
  have hclose : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → CPhase → ℝ, IsMild3DSolOn 14 S h → h 0 = g →
        (∀ s ∈ Icc (0 : ℝ) S, weightedNorm3D 14 (h s) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D 12 (fun z => h t z - f t z) ≤
          ENNReal.ofReal (Real.exp (-c * (t - R)) * (A + A) + ε) := by
    intro S hS hST h hh he hm t ht
    have hft := c_global_on hf hS.le
    have hB : ∀ s ∈ Icc (0 : ℝ) S,
        weightedSupENN3D 14 (h s) ≤ ENNReal.ofReal P ∧
        weightedSupENN3D 14 (f s) ≤ ENNReal.ofReal P := by
      intro s hs
      exact ⟨c_sup_le (c_finite hh hs) ((hm s hs).trans hMP),
        (hfW s ⟨hs.1,hs.2.trans hST⟩).trans (ENNReal.ofReal_le_ofReal hWP)⟩
    have hflux := hprod S hS hST h f hh hft hB (by rwa [he]) (by rwa [he])
    have sub : Icc (0 : ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
    have hl := hline t ⟨ht.1, ht.2.trans hST⟩ h f (c_restrict hh ht.2)
      (c_global_on hf ht.1) (fun s hs => hB s (sub hs))
      (fun s hs => hflux s (sub hs)) R c hR hc (by
        filter_upwards [hn] with w hw
        exact ⟨hw.1 t ht.1, hw.2 t⟩)
    let a := fun z => h 0 (shift3D (-t) z) - f 0 (shift3D (-t) z)
    have ha : weightedSupENN3D 12 a ≤ ENNReal.ofReal (A + A) := by
      apply c_bound_of_ae
      unfold a
      rw [he]
      exact (c_shift_mp (-t)).quasiMeasurePreserving.ae
        (c_ae_bound (add_nonneg hA0.le hA0.le) hinit)
    exact hwt _ a _ _ (by positivity) (by positivity)
      (c_sub_bound hP.le hP.le (hB t ht).1 (hB t ht).2) ha hl
  obtain ⟨h, hh, he, hm⟩ := hreach g hgm hgn hga (by
    intro S hS hST k hk he hkM t ht
    have hdiff := hclose S hS hST k hk he hkM t ht
    refine (c_add_back (by positivity) hA0.le hdiff (hb t ht.1)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hex : Real.exp (-c * (t - R)) ≤ Real.exp (c * R) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right hex (by positivity : 0 ≤ A + A)) _) _)
  refine ⟨h, c_lower_sol hh (by norm_num), he, ?_, hclose T hT le_rfl h hh he hm T ⟨hT.le,le_rfl⟩⟩
  exact fun t ht => c_lower_weight (by norm_num : (12:ℝ) ≤ 14) hP.le
    (c_sup_le (c_finite hh ht) ((hm t ht).trans hMP))

end BoltzmannRelaxation.PartII
