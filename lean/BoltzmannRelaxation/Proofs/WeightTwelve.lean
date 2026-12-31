-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
public import BoltzmannRelaxation.Proofs.PartG
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A solution convergent at some weight above six with Gaussian datum also converges at weight twelve. -/
lemma weight_twelve (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ K b : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hK : 0 < K) (hb : 0 < b)
    {f : ℝ → Torus3 × Vec3 → ℝ}
    (hs : IsMild3DSol p f)
    (hi : ∀ᵐ z ∂volume, f 0 z ≤ K * Real.exp (-b * ‖z.2‖ ^ 2))
    (hc : Tendsto (fun t => weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2))
        atTop (𝓝 0)) :
    IsMild3DSol 12 f ∧
    Tendsto (fun t => weightedNorm3D 12 (fun z => f t z - maxwellian m u θ z.2))
      atTop (𝓝 0) := by
  rcases lt_or_ge p 12 with hlt | hge
  · obtain ⟨C, _, hC⟩ :=
      gaussian_weighted_bound (by norm_num : (0 : ℝ) ≤ 12) hK hb
    have hn : ∀ z, 0 ≤ f 0 z :=
      (c_global_on hs (le_refl (0 : ℝ))).nonneg 0 ⟨le_rfl, le_rfl⟩
    have hbound : weightedSupENN3D 12 (f 0) ≤ ENNReal.ofReal C := by
      apply c_bound_of_ae
      filter_upwards [hi] with z hz
      rw [abs_of_nonneg (hn z)]
      exact (mul_le_mul_of_nonneg_left hz
        (Real.rpow_nonneg (ang_pos z.2).le (12 : ℝ))).trans (hC z.2)
    have hfin : weightedSupENN3D 12 (f 0) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)
    have hs12 : IsMild3DSol 12 f :=
      c_persist hZ4 (by norm_num : (6 : ℝ) < 12) hp hlt hs hfin
    exact ⟨hs12, lem_upgrade hZ4 hZ5 hp hlt hm hθ f hs12 hc⟩
  · have hs12 : IsMild3DSol 12 f := by
      apply c_global_of_on
      intro T hT
      exact c_lower_sol (c_global_on hs hT) hge
    refine ⟨hs12, tendsto_order.2 ⟨?_, ?_⟩⟩
    · intro a ha
      exact Eventually.of_forall fun t =>
        ha.trans_le (c_norm_nonneg 12 (fun z => f t z - maxwellian m u θ z.2))
    · intro a ha
      filter_upwards [eventually_ge_atTop (0 : ℝ), (tendsto_order.1 hc).2 a ha]
        with t ht hta
      have hf : weightedSupENN3D p (f t) ≠ ⊤ :=
        c_finite (c_global_on hs ht)
          (show t ∈ Icc (0 : ℝ) t from ⟨ht, le_rfl⟩)
      have hd := c_diff_finite (u := u) (by linarith : 0 ≤ p) hm hθ hf
      have hn := c_norm_nonneg p (fun z => f t z - maxwellian m u θ z.2)
      have hsup := c_sup_le hd (le_refl
        (weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2)))
      exact lt_of_le_of_lt (c_norm_le hn (c_lower_weight hge hn hsup)) hta

end BoltzmannRelaxation.PartII
