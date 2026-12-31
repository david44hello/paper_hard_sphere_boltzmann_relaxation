-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
import all BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma mixed_separate (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
      ∀ P : ℝ, 0 ≤ P → ∀ F G : Vec3 → ℝ, CVelProfile p P F → CVelProfile p A G →
      ∀ v : Vec3, QplusENN F G v ≤
        ENNReal.ofReal (K * (P * (2 * Real.pi * δ ^ 2) +
          δ⁻¹ * ∫ w : Vec3, ang w * F w)) := by
  obtain ⟨B, hB, hplane⟩ := c_radial_plane hA
  let L := 1 / Real.pi
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * B + 1, by positivity, ?_⟩
  intro δ hδ P hP F G hf hg v
  let U := cRadial A
  have hu := c_radial_meas A
  have hnu := c_radial_nonneg hA
  have hb : QplusENN F G v ≤ QplusENN F U v := by
    rw [c_plus_symm hZ5 hf.1 hg.1 hf.2.1 hg.2.1 v,
      c_plus_symm hZ5 hf.1 hu hf.2.1 hnu v]
    exact c_plus_mono_first hZ5 hg.1 hf.1 hu hg.2.1 hf.2.1 hnu
      (c_radial_dom hp hA hg) v
  have hm : Measurable (fun ω : Sphere2 => cRay v F ω.1) :=
    (c_ray_meas v hf.1).comp measurable_subtype_coe
  have hray := lintegral_div_norm_eq_sphere_radial v
    (fun w => ENNReal.ofReal (F w)) hf.1.ennreal_ofReal
  let D := P * (2 * Real.pi * δ ^ 2) + δ⁻¹ * ∫ w : Vec3, ang w * F w
  have hJ : 0 ≤ ∫ w : Vec3, ang w * F w :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (hf.2.1 w)
  have hD : 0 ≤ D := by unfold D; positivity
  have hr : (∫⁻ ω : Sphere2, cRay v F ω.1 ∂sphereArea) ≤ ENNReal.ofReal D :=
    hray.symm.le.trans (c_potential_bound hp hP hδ hf v)
  refine hb.trans ?_
  rw [c_carleman_rays hZ5 hf.1 hu hf.2.1 hnu v]
  calc
    _ ≤ ENNReal.ofReal L *
        ∫⁻ ω : Sphere2, cRay v F ω.1 * ENNReal.ofReal B ∂sphereArea := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro ω
      change (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        cRay v F ω.1 * cRay v (cRadial A) (orthoDir ω θ)) ≤
          cRay v F ω.1 * ENNReal.ofReal B
      have hθ : Measurable (fun θ => cRay v (cRadial A) (orthoDir ω θ)) := by
        apply (c_ray_meas v hu).comp
        unfold orthoDir
        fun_prop
      rw [lintegral_const_mul _ hθ]
      exact mul_le_mul_right (hplane v ω) _
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal D * ENNReal.ofReal B) := by
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_right (mul_le_mul_left hr _) _
    _ ≤ ENNReal.ofReal ((L * B + 1) * D) := by
      rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hL.le]
      apply ENNReal.ofReal_le_ofReal
      nlinarith


private lemma mixed_real (v : Vec3) {F G : Vec3 → ℝ}
    (hf : Measurable F) (hn : ∀ w, 0 ≤ F w)
    (hg : Measurable G) (hgn : ∀ w, 0 ≤ G w)
    (hfin : QplusENN F G v < ⊤) :
    ENNReal.ofReal (Qplus F G v) = QplusENN F G v := by
  rw [c_gain_prod v hf hg] at hfin ⊢
  have hm := c_gain_integrand_meas v hf hg
  have hnn : ∀ z, 0 ≤ cGainIntegrand v F G z :=
    fun z => mul_nonneg (norm_nonneg _) (mul_nonneg (hn _) (hgn _))
  have hi : Integrable (cGainIntegrand v F G)
      ((volume : Measure Vec3).prod sphereProb) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖cGainIntegrand v F G z‖ₑ
      ∂((volume : Measure Vec3).prod sphereProb)) < ⊤
    refine lt_of_eq_of_lt ?_ hfin
    apply lintegral_congr
    intro z
    first
    | exact Real.enorm_eq_ofReal (hnn z)
    | rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    integral_prod _ hi]
  rfl

lemma flux_linear_low (hZ5 : ZhuCarlemanZ5)
    {p m θ R : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hR : 1 ≤ R) :
    let M := maxwellian m u θ
    ∃ C : ℝ, 0 < C ∧ ∀ B ε ρ : ℝ, 0 ≤ B → 0 ≤ ε → 0 < ρ →
      ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      weightedSupENNVel p g ≤ ENNReal.ofReal B →
      (∫ w, ang w * g w) ≤ ε →
      ∀ v, ‖v‖ ≤ R →
        ang v ^ p * (2 * Qplus M g v + M v * nu g v) ≤
          C * (B * ρ ^ 2 + (ρ⁻¹ + 1) * ε) := by
  intro M
  have hp' : 0 ≤ p := by linarith
  obtain ⟨A,hA,ha⟩ := c_maxwellian_bound hp' hm hθ u
  have hM : CVelProfile p A M := by
    refine ⟨core_M_meas _ _ _, fun w => (maxwellian_pos hm hθ u w).le, ?_⟩
    exact essSup_le_of_ae_le _ (ae_of_all _ fun w => ENNReal.ofReal_le_ofReal (ha w))
  obtain ⟨K,hK,hmix⟩ := mixed_separate hZ5 hp hA
  let D := (1+R) ^ p
  have hD : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  let C := D * (2*K*(2*Real.pi+1)) + A * (2*(1+R))
  have hR' : 0 < 1 + R := by linarith
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro B ε ρ hB hε hρ g hg hn hb he v hv
  have hg' : CVelProfile p B g := ⟨hg,hn,hb⟩
  have hq : Qplus M g v ≤ K * (B * (2 * Real.pi * ρ ^ 2) + ρ⁻¹ * ε) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ K * (B * (2 * Real.pi * ρ ^ 2) + ρ⁻¹ * ε))).mp
    have h := hmix ρ hρ B hB g M hg' hM v
    rw [c_plus_symm hZ5 hg hM.1 hn hM.2.1 v] at h
    rw [mixed_real v hM.1 hM.2.1 hg hn (h.trans_lt ENNReal.ofReal_lt_top)]
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))) hK.le))
  have hν : nu g v ≤ 2*(1+R)*ε := by
    have hi := c_velocity_integrable hp hB hg hb
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(1+R) by positivity))
    rw [← integral_const_mul]
    apply integral_mono (c_frequency_integrable hp hB hg' v) (hi.const_mul _)
    intro w
    change ‖v - w‖ * g w ≤ 2*(1+R)*(ang w * g w)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((c_frequency_distance v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((core_ang_le v).trans (by linarith)) (by norm_num))
        (ang_pos w).le)) (hn w)
  have hvp : ang v ^ p ≤ D := Real.rpow_le_rpow (ang_pos _).le
    ((core_ang_le v).trans (by linarith)) hp'
  let X := B * ρ ^ 2 + (ρ⁻¹ + 1) * ε
  have hX : ε ≤ X := by unfold X; nlinarith [mul_nonneg hB (sq_nonneg ρ), mul_nonneg (inv_pos.mpr hρ).le hε]
  have hY : B * (2 * Real.pi * ρ ^ 2) + ρ⁻¹ * ε ≤ (2*Real.pi+1)*X := by
    unfold X
    have h₁ : 0 ≤ 2*Real.pi*((ρ⁻¹+1)*ε) := by positivity
    nlinarith only [h₁, mul_nonneg hB (sq_nonneg ρ), hε]
  have hM' : ang v ^ p * M v ≤ A := by simpa [M,abs_of_nonneg (hM.2.1 v)] using ha v
  unfold C
  rw [mul_add, add_mul, ← mul_assoc (ang v ^ p) (M v), mul_assoc A]
  apply add_le_add
  · calc
      _ ≤ D * (2 * (K * ((2*Real.pi+1)*X))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hY hK.le))
            (by norm_num)) (Real.rpow_nonneg (ang_pos _).le p) |>.trans
          (mul_le_mul_of_nonneg_right hvp (by have := hε.trans hX; positivity))
      _ = _ := by unfold X; ring
  · have hνn : 0 ≤ nu g v := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (hn _)
    exact mul_le_mul hM' (hν.trans (mul_le_mul_of_nonneg_left hX (by positivity))) hνn hA

end BoltzmannRelaxation.PartII
