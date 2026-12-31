-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.Residual
public import BoltzmannRelaxation.Proofs.TailSmall

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma late_residual_frequency {p W δ : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) {F G : Vec3 → ℝ}
    (hF : CVelProfile p W F) (hG : CVelProfile p W G)
    (hm : (∫ w : Vec3, ang w * |F w - G w|) ≤ δ) (v : Vec3) :
    |nu F v - nu G v| ≤ 2 * ang v * δ := by
  have hFi := c_frequency_integrable hp hW hF v
  have hGi := c_frequency_integrable hp hW hG v
  have hd := c_vel_profile_diff hW hF hG
  have hi : Integrable (fun w : Vec3 => ang w * |F w - G w|) volume :=
    c_velocity_integrable hp hW hd.1 hd.2.2
  unfold nu
  rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w : Vec3, ‖‖v - w‖ * F w - ‖v - w‖ * G w‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ w : Vec3, 2 * ang v * (ang w * |F w - G w|) := by
      refine integral_mono (hFi.sub hGi).norm (hi.const_mul (2 * ang v)) ?_
      intro w
      change ‖‖v - w‖ * F w - ‖v - w‖ * G w‖ ≤
        2 * ang v * (ang w * |F w - G w|)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (norm_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (c_frequency_distance v w) (abs_nonneg _)
    _ = 2 * ang v * ∫ w : Vec3, ang w * |F w - G w| := by
      rw [integral_const_mul]
    _ ≤ 2 * ang v * δ :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (ang_pos v).le)

set_option maxHeartbeats 800000 in
private lemma late_residual_velocity (hZ5 : ZhuCarlemanZ5)
    {p W a : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F G : Vec3 → ℝ,
      CVelProfile p W F → CVelProfile p W G →
      (∫ w : Vec3, ang w * |F w - G w|) ≤ δ →
      ∀ v : Vec3, ang v * |F v| ≤ W →
        |Qplus F F v - Qplus G G v - F v * (nu F v - nu G v)| ≤ a := by
  obtain ⟨C, hC, hgain⟩ := c_gain_difference hZ5 hp hW (half_pos ha)
  have hden : 0 < C + 2 * W := by positivity
  let δ := (a / 2) / (C + 2 * W)
  have hδ : 0 < δ := div_pos (half_pos ha) hden
  have hbudget : δ * (C + 2 * W) ≤ a / 2 :=
    (le_div_iff₀ hden).mp le_rfl
  rw [mul_add, mul_comm δ C, mul_comm δ (2 * W)] at hbudget
  refine ⟨δ, hδ, ?_⟩
  intro F G hF hG hm v hv
  have hrev : (∫ w : Vec3, ang w * |G w - F w|) ≤ δ := by
    calc
      _ = ∫ w : Vec3, ang w * |F w - G w| := by
        apply integral_congr_ae
        filter_upwards with w
        rw [abs_sub_comm (G w) (F w)]
      _ ≤ δ := hm
  have h₁ : Qplus F F v - Qplus G G v ≤ a / 2 + C * δ :=
    (hgain F G hF hG v).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hC.le))
  have h₂ : Qplus G G v - Qplus F F v ≤ a / 2 + C * δ :=
    (hgain G F hG hF v).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrev hC.le))
  have hν := late_residual_frequency hp hW hF hG hm v
  have hloss : |F v * (nu F v - nu G v)| ≤ 2 * W * δ := by
    rw [abs_mul]
    calc
      _ ≤ |F v| * (2 * ang v * δ) :=
        mul_le_mul_of_nonneg_left hν (abs_nonneg _)
      _ = 2 * (ang v * |F v|) * δ := by ring
      _ ≤ 2 * W * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv (by norm_num)) hδ.le
  obtain ⟨hl, hu⟩ := abs_le.mp hloss
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, hl, hu, hbudget]

private lemma late_residual_moment {p A δ : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    {d : ℝ → Torus3 × Vec3 → ℝ} {t : ℝ}
    (hm : Measurable (d t))
    (hb : weightedSupENN3D p (d t) ≤ ENNReal.ofReal A)
    (hf : fluxNorm3D (d t) ≤ ENNReal.ofReal δ) :
    ∀ᵐ x : Torus3 ∂volume,
      (∫ w : Vec3, ang w * |d t (x, w)|) ≤ δ := by
  filter_upwards [weak_ae_vel hb, c_ae_sup (cMoment d t) volume] with x hx hmx
  have hle : cMoment d t x ≤ ENNReal.ofReal δ := hmx.trans hf
  calc
    _ = (cMoment d t x).toReal :=
      (c_moment_real hp hA (d := d) (s := t) (x := x) hm hx).symm
    _ ≤ (ENNReal.ofReal δ).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = δ := ENNReal.toReal_ofReal hδ

/-- When two profiles are close in flux, their residual becomes small
at every weight below p-1, uniformly for profiles bounded at weight p. -/
lemma late_residual (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p q W ε : ℝ} (hp : 6 < p) (hq : 5 < q) (hqp : q < p-1)
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k f : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ),
      Measurable (Function.uncurry k) → Measurable (Function.uncurry f) →
      (∀ z, 0 ≤ k t z) → (∀ z, 0 ≤ f t z) →
      weightedSupENN3D p (k t) ≤ ENNReal.ofReal W →
      weightedSupENN3D p (f t) ≤ ENNReal.ofReal W →
      fluxNorm3D (fun z => k t z - f t z) ≤ ENNReal.ofReal δ →
      ∀ᵐ z ∂volume, |residual k f (t,z)| ≤ ε * ang z.2 ^ (-q) := by
  obtain ⟨B, hB, htail⟩ := residual_bound hZ4 hp hW
  obtain ⟨a, ha, hcut⟩ := tail_small hqp (by linarith only [hq]) hB hε
  obtain ⟨δ, hδ, hpoint⟩ := late_residual_velocity hZ5 hp hW ha
  refine ⟨δ, hδ, ?_⟩
  intro k f t hkm hfm hkn hfn hkb hfb hflux
  have hkt : Measurable (k t) := c_slice_meas hkm t
  have hft : Measurable (f t) := c_slice_meas hfm t
  let d : ℝ → Torus3 × Vec3 → ℝ := fun s z => k s z - f s z
  have hdm : Measurable (d t) := hkt.sub hft
  have hdb : weightedSupENN3D p (d t) ≤ ENNReal.ofReal (W + W) :=
    c_sub_bound hW hW hkb hfb
  have hmom := late_residual_moment hp (add_nonneg hW hW) hδ.le
    (d := d) (t := t) hdm hdb hflux
  have hkone : ∀ᵐ z ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
      ang z.2 ^ (1 : ℝ) * |k t z| ≤ W :=
    c_ae_bound hW
      (c_lower_weight (p := p) (q := 1) (by linarith only [hp]) hW hkb)
  have hsmall : ∀ᵐ z : Torus3 × Vec3 ∂volume,
      |residual k f (t,z)| ≤ a := by
    have hi : Measurable (fun z : Torus3 × Vec3 => (t,z)) :=
      measurable_const.prodMk measurable_id
    have hr : Measurable (fun z : Torus3 × Vec3 => residual k f (t,z)) :=
      (meas_residual hkm hfm).comp hi
    have hs : MeasurableSet {z : Torus3 × Vec3 | |residual k f (t,z)| ≤ a} :=
      by simpa only [Real.norm_eq_abs] using measurableSet_le hr.norm (measurable_const (a := a))
    change ∀ᵐ z ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
      |residual k f (t,z)| ≤ a
    refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
    filter_upwards [weak_ae_vel hkb, weak_ae_vel hfb, hmom,
      Measure.ae_ae_of_ae_prod hkone] with x hkx hfx hmx hkxone
    have hix : Measurable (fun w : Vec3 => (x,w)) :=
      measurable_const.prodMk measurable_id
    have hK : CVelProfile p W (fun w => k t (x,w)) :=
      ⟨hkt.comp hix, fun w => hkn (x,w), hkx⟩
    have hF : CVelProfile p W (fun w => f t (x,w)) :=
      ⟨hft.comp hix, fun w => hfn (x,w), hfx⟩
    filter_upwards [hkxone] with v hv
    rw [Real.rpow_one] at hv
    exact hpoint (fun w => k t (x,w)) (fun w => f t (x,w))
      hK hF hmx v hv
  filter_upwards [hsmall, htail k f t hkm hfm hkn hfn hkb hfb] with z hz htz
  apply hcut (ang z.2) |residual k f (t,z)| (one_le_ang z.2) hz
  rw [neg_sub]
  exact htz

end BoltzmannRelaxation.PartII
