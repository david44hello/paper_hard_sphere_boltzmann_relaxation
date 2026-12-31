-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

lemma dual_variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f ψ : ℕ → X → ℝ} {φ : X → ℝ} {y : ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ)
    (hb : ∀ k, ∫⁻ x, ENNReal.ofReal ((f k x)^2) ∂μ ≤ 1)
    (hφ : MemLp φ 2 μ) (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => ψ k x - φ x) 2 μ) atTop (𝓝 0))
    (hw : Tendsto (fun k => ∫ x, f k x * φ x ∂μ) atTop (𝓝 y)) :
    Tendsto (fun k => ∫ x, f k x * ψ k x ∂μ) atTop (𝓝 y) := by
  let d := fun k x => ψ k x - φ x
  have hd (k) : MemLp (d k) 2 μ := (hψ k).sub hφ
  have hnorm (k) : ‖(hf k).toLp (f k)‖ ≤ 1 := by
    have hsq : ‖(hf k).toLp (f k)‖ ^ 2 = ∫ x, f k x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hf k).coeFn_toLp] with x hx
      rw [hx,RCLike.inner_apply,conj_trivial,← sq]
    have hh := hb k
    rw [← ofReal_integral_eq_lintegral_ofReal (hf k).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), ENNReal.ofReal_le_one] at hh
    nlinarith
  have hzero : Tendsto (fun k => ∫ x, f k x * d k x ∂μ) atTop (𝓝 0) := by
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [ENNReal.toReal_zero] at hlim
    refine squeeze_zero_norm (fun k => ?_) hlim
    have hin : inner ℝ ((hf k).toLp (f k)) ((hd k).toLp (d k)) = ∫ x, f k x * d k x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hf k).coeFn_toLp,(hd k).coeFn_toLp] with x h1 h2
      rw [h1,h2,RCLike.inner_apply,conj_trivial,mul_comm]
    rw [← hin, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hnorm k)).trans_eq ?_
    exact Lp.norm_toLp (d k) (hd k)
  have he := hw.add hzero
  rw [add_zero] at he
  refine he.congr fun k => ?_
  have h1 : Integrable (fun x => f k x * φ x) μ := (hf k).integrable_mul hφ
  have h2 : Integrable (fun x => f k x * d k x) μ := (hf k).integrable_mul (hd k)
  rw [← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with x
  unfold d
  ring

end BoltzmannRelaxation.PartII
