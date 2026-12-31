-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FluxLinear
public import BoltzmannRelaxation.Proofs.QuadFlux
import all BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A sufficiently small first moment gives contraction at all velocities, up to
a prescribed additive error. The threshold is independent of the weighted norm B. -/
lemma flux_source (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ : ℝ} (u : Vec3) (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ) :
    let M := maxwellian m u θ
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η < 1 ∧ (∀ v, c ≤ nu M v) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      weightedSupENNVel p g ≤ ENNReal.ofReal B →
      (∫ w, ang w * g w) ≤ ε →
      ∀ v, ang v ^ p * g v ≤ B →
        ang v ^ p * (2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v)) ≤
          nu M v * ((1-η)*B + δ) := by
  intro M
  obtain ⟨η,R,hη,hη',hR,hlarge⟩ := lem_gainlarge hZ5 p m θ u hp hm hθ
  obtain ⟨c,hc,hfreq⟩ := near_nu_M_ang_lower m θ u hm hθ
  have hlow (v) : c ≤ nu M v :=
    (le_mul_of_one_le_right hc.le (one_le_ang v)).trans (hfreq v)
  obtain ⟨C,hC,hsmall⟩ := flux_linear_low hZ5 (u := u) hp hm hθ hR
  obtain ⟨K,hK,hquad⟩ := quad_flux hZ4 hp
  refine ⟨c,η,hc,hη,by linarith,hlow,?_⟩
  intro δ hδ
  let ρ := Real.sqrt ((1-2*η)*c / C)
  have hη2 : 0 < 1 - 2*η := by linarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ' : C * ρ^2 = (1-2*η)*c := by
    unfold ρ
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hC.ne']
  let ε := min (η*c/K) (δ*c/(C*(ρ⁻¹+1)))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : K*ε ≤ η*c := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_left _ _)
  have hε₂ : C*(ρ⁻¹+1)*ε ≤ δ*c := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C*(ρ⁻¹+1))).mp (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  intro B hB g hg hn hb hj v hv
  have hν := hc.le.trans (hlow v)
  have hlinear : ang v ^ p * (2 * Qplus M g v + M v * nu g v) ≤
      (1-2*η)*nu M v * B + δ * nu M v := by
    rcases le_total R ‖v‖ with hr|hr
    · have hnorm : weightedNormVel p g ≤ B :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
          (le_of_eq (ENNReal.toReal_ofReal hB))
      exact (hlarge g hg hn (hb.trans_lt ENNReal.ofReal_lt_top) v hr).trans
        ((mul_le_mul_of_nonneg_left hnorm (mul_nonneg hη2.le hν)).trans
          (le_add_of_nonneg_right (mul_nonneg hδ.le hν)))
    · apply (hsmall B ε ρ hB hε.le hρ g hg hn hb hj v hr).trans
      calc
        _ = C*ρ^2*B + C*(ρ⁻¹+1)*ε := by ring
        _ ≤ (1-2*η)*c*B + δ*c := by rw [hρ']; exact add_le_add le_rfl hε₂
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlow v) hη2.le) hB)
          (mul_le_mul_of_nonneg_left (hlow v) hδ.le)
  have hnlin : ang v ^ p * (Qplus g g v + g v * nu g v) ≤ η * nu M v * B := by
    apply (hquad B ε hB hε.le g hg hn hb hj v hv).trans
    calc
      K * ang v * B * ε = K*ε * ang v * B := by ring
      _ ≤ η*c * ang v * B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hε₁ (ang_pos v).le) hB
      _ ≤ η * nu M v * B := by
        rw [mul_assoc η c]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfreq v) hη.le) hB
  rw [mul_add]
  exact (add_le_add hlinear hnlin).trans (le_of_eq (by ring))

end BoltzmannRelaxation.PartII
