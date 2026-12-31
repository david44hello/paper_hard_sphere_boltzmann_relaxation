-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.MomentIntegral

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1400000

theorem square_diagonal (hav : GLPSFixedMoments) : GLPS3DL2Diagonal := by
  intro d hd m u θ hm hθ M f g hf hg hb hg' hw hS φ χ hφ hcs hc ht
  obtain ⟨S,hs,he,hlim⟩ := hS
  obtain ⟨C,hC,h1,h2⟩ := square_sizes (u := u) hm hθ hφ hcs
  have hev : ∀ᶠ n in atTop, scaledSize (fun v => nu M v * M v) (S n) ≤ 1 :=
    hlim.eventually (ge_mem_nhds zero_lt_one)
  have hn (n) := h1 (f n) (total_square_le_one (hb n))
  have hbound : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n in atTop,
      momentSize 1 φ (f n) ≤ B ∧ momentSize 1 φ (S n) ≤ B :=
    ⟨C,hC,hev.mono fun n h => ⟨hn n,h2 _ h⟩⟩
  have hM : Continuous M := by unfold M maxwellian; fun_prop
  have hp (v) : 0 < M v := maxwellian_pos hm hθ u v
  have hi := moment_integral hM hp hφ hcs hg (total_square_le_one hg')
  have hj (n) := moment_integral hM hp hφ hcs (hf n) (total_square_le_one (hb n))
  let H := fun z : ℝ × Torus3 => ∫ v, g z.1 (z.2,v) * φ v
  have hH : Integrable H txMeasure := hi.integral_prod_left
  let E := fun n (z : ℝ × Torus3) =>
    (∫ v, f n (1*z.1) (z.2,v) * φ v) - H z
  let D := fun n (z : ℝ × Torus3) =>
    ∫ v, (f n z.1 (z.2,v) - g z.1 (z.2,v)) * φ v
  have heq (n) : E n =ᵐ[txMeasure] D n := by
    filter_upwards [hi.prod_right_ae,(hj n).prod_right_ae] with z hg₁ hf₁
    unfold E D H
    rw [one_mul,← integral_sub hf₁ hg₁]
    simp_rw [sub_mul]
  have hweak (ψ : ℝ × Torus3 → ℝ) (hψ : Continuous ψ) :
      Tendsto (fun n => ∫ z, ψ z * E n z ∂txMeasure) atTop (𝓝 0) := by
    have h := hw φ hφ hcs ψ hψ
    rw [← txMeasure_eq_restrict] at h
    refine h.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards [heq n] with z hz
    rw [hz]
  have ha := (diagonal_moments hav hd zero_lt_one f S hf hs he hφ hcs hbound H hH hweak χ hc ht).1
  rw [← txMeasure_eq_restrict]
  refine ha.congr' (Eventually.of_forall fun n => lintegral_congr_ae ?_)
  filter_upwards [heq n] with z hz
  exact congrArg (fun x => ENNReal.ofReal ((χ z.1 * x)^2)) hz


end BoltzmannRelaxation.PartII
