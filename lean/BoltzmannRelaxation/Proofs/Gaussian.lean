-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.LossLines
public import BoltzmannRelaxation.Proofs.LossLower
public import BoltzmannRelaxation.Proofs.Damping
public import BoltzmannRelaxation.Proofs.WeightTwelve

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Proposition 10.1. A nonnegative mild solution converging at any weight p > 6
retains a Gaussian velocity bound uniformly for all nonnegative times.
The Maxwellian need only have positive mass and temperature. -/
theorem gaussian_of_convergence (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ K₀ β₀ : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hK : 0 < K₀) (hβ : 0 < β₀) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hs : IsMild3DSol p f)
    (hi : ∀ᵐ z ∂volume, f 0 z ≤ K₀ * Real.exp (-β₀ * ‖z.2‖ ^ 2))
    (hc : Tendsto (fun t => weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2))
        atTop (𝓝 0)) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ β ≤ β₀ ∧
      ∀ t ≥ 0, ∀ᵐ z ∂volume, f t z ≤ K * Real.exp (-β * ‖z.2‖ ^ 2) := by
  obtain ⟨hs12, hc12⟩ := weight_twelve hZ4 hZ5 hp hm hθ hK hβ hs hi hc
  obtain ⟨δ, c, hδ, hcpos, hlower⟩ := loss_lower u hm hθ
  obtain ⟨T, P, hT, hP, hpol, hlate⟩ := eventual_polynomial hs12 hm hθ hc12 hδ
  have hlines := eventual_loss_lines (c := c) (T := T) hs.meas (fun t ht =>
    hlower (f t) (hs.meas.comp (measurable_const.prodMk measurable_id))
      (hs.nonneg t (hT.trans ht)) (hlate t ht))
  have hdamp : ∀ᵐ z : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
      (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f z τ))) ≤ T + 1 / c := by
    filter_upwards [hlines, ae_char_duhamel_f (by positivity) hs12 hpol] with z hl hchar
    apply damping_tail hT hcpos _ (fun t ht => (hchar.2 t ht).1) hl
    exact fun t ht => integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hs.nonneg t ht _)
  obtain ⟨K, β, hk, hb, hle, h⟩ :=
    gauss_family hZ5 hK hβ hP (show 0 < T + 1 / c by positivity)
  exact ⟨K, β, hk, hb, hle, h f hs12 hpol hi hdamp⟩

end BoltzmannRelaxation.PartII
