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

private lemma decay_unweight {p : ℝ} {w : Vec3} {a A : ℝ}
    (ha : ang w ^ (p : ℝ) * a ≤ A) :
    a ≤ A * ang w ^ (-p : ℝ) := by
  rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) (p : ℝ))).2
  rw [mul_comm]
  exact ha

set_option maxHeartbeats 800000 in
private lemma decay_nu_compare {p : ℝ} (hp : 6 < p) {F M : Vec3 → ℝ} {δ B : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hF : Measurable F) (hM : Measurable M)
    (hFn : ∀ w, 0 ≤ F w) (hMn : ∀ w, 0 ≤ M w)
    (hMb : ∀ w, ang w ^ (p : ℝ) * |M w| ≤ B)
    (hd : ∀ᵐ w : Vec3 ∂volume, ang w ^ (p : ℝ) * |F w - M w| ≤ δ)
    (v : Vec3) :
    nu M v ≤ nu F v + 2 * ang v * δ * (∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have hq : (5 : ℝ) ≤ p := by linarith
  have hMbound (w : Vec3) : M w ≤ B * ang w ^ (-p : ℝ) :=
    (le_abs_self (M w)).trans (decay_unweight (hMb w))
  have hdiff : ∀ᵐ w : Vec3 ∂volume,
      |F w - M w| ≤ δ * ang w ^ (-p : ℝ) := by
    filter_upwards [hd] with w hw
    exact decay_unweight hw
  have hFbound : ∀ᵐ w : Vec3 ∂volume,
      F w ≤ (δ + B) * ang w ^ (-p : ℝ) := by
    filter_upwards [hdiff] with w hw
    rw [add_mul]
    linarith only [le_abs_self (F w - M w), hw, hMbound w]
  have hDm : Measurable (fun w => |F w - M w|) := by
    have hn : Measurable (fun w => ‖F w - M w‖) :=
      continuous_norm.measurable.comp (hF.sub hM)
    simpa only [Real.norm_eq_abs] using hn
  have hiM := (core_nu_envelope hq hB hM hMn
    (Eventually.of_forall hMbound) v).1
  have hiF := (core_nu_envelope hq (add_nonneg hδ hB) hF hFn hFbound v).1
  obtain ⟨hiD, huD⟩ := core_nu_envelope hq hδ hDm
    (fun w => abs_nonneg (F w - M w)) hdiff v
  refine le_trans ?_ (add_le_add (le_refl (nu F v)) huD)
  unfold nu
  rw [← integral_add hiF hiD]
  refine integral_mono hiM (hiF.add hiD) ?_
  intro w
  change ‖v - w‖ * M w ≤ ‖v - w‖ * F w + ‖v - w‖ * |F w - M w|
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [neg_le_abs (F w - M w)]

set_option maxHeartbeats 800000 in
/-- A single weighted neighborhood of a Maxwellian gives positive loss, uniformly for all velocities. -/
lemma decay_frequency {p : ℝ} (hp : 6 < p) {m θ : ℝ} (u : Vec3) (hm : 0 < m) (hθ : 0 < θ) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
        weightedSupENN3D p (fun z => g z - maxwellian m u θ z.2) ≤ ENNReal.ofReal δ →
        ∀ᵐ x : Torus3 ∂volume, ∀ v : Vec3, c ≤ nu (fun w => g (x, w)) v := by
  obtain ⟨a, ha, hlower⟩ := near_nu_M_ang_lower m θ u hm hθ
  obtain ⟨B, hB, hMb⟩ :=
    c_maxwellian_bound (p := p) (by linarith) hm hθ u
  have hM : Measurable (maxwellian m u θ) := by
    change Measurable (fun w : Vec3 => maxwellian m u θ w)
    unfold maxwellian
    fun_prop
  let J : ℝ := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hJ : 0 ≤ J := by
    exact integral_nonneg (fun w => Real.rpow_nonneg (ang_pos w).le _)
  have hden : 0 < 4 * (J + 1) := by positivity
  let δ : ℝ := a / (4 * (J + 1))
  have hδ : 0 < δ := div_pos ha hden
  have hc : 0 < a / 2 := by positivity
  have hsmall : 2 * δ * J ≤ a / 2 := by
    have heq : δ * (4 * (J + 1)) = a := div_mul_cancel₀ _ hden.ne'
    calc
      2 * δ * J ≤ 2 * δ * (J + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (by positivity)
      _ = δ * (4 * (J + 1)) / 2 := by ring
      _ = a / 2 := by rw [heq]
  refine ⟨δ, a / 2, hδ, hc, ?_⟩
  intro g hg hn hclose
  have hphase : ∀ᵐ z : Torus3 × Vec3 ∂(volume.prod volume),
      ang z.2 ^ (p : ℝ) * |g z - maxwellian m u θ z.2| ≤ δ :=
    c_ae_bound hδ.le hclose
  filter_upwards [Measure.ae_ae_of_ae_prod hphase] with x hx
  have hF : Measurable (fun w : Vec3 => g (x, w)) := by
    fun_prop
  intro v
  have hcomp := decay_nu_compare hp hδ.le hB hF hM
    (fun w => hn (x, w)) (fun w => (maxwellian_pos hm hθ u w).le)
    hMb hx v
  have hpert : 2 * ang v * δ * J ≤ a / 2 * ang v := by
    calc
      2 * ang v * δ * J = (2 * δ * J) * ang v := by ring
      _ ≤ a / 2 * ang v :=
        mul_le_mul_of_nonneg_right hsmall (ang_pos v).le
  have hstep : a * ang v ≤ nu (fun w => g (x, w)) v + a / 2 * ang v :=
    (hlower v).trans (hcomp.trans (add_le_add le_rfl hpert))
  calc
    a / 2 ≤ a / 2 * ang v :=
      le_mul_of_one_le_right hc.le (one_le_ang v)
    _ = a * ang v - a / 2 * ang v := by ring
    _ ≤ nu (fun w => g (x, w)) v := sub_le_iff_le_add.mpr hstep

end BoltzmannRelaxation.PartII
