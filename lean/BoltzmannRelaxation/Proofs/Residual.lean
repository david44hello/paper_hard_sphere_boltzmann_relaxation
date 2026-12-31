-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.SpatialGain
public import BoltzmannRelaxation.Proofs.ApproxReach

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable def gainAt (f : ℝ → Torus3 × Vec3 → ℝ) (z : ℝ × Torus3 × Vec3) :=
  Qplus (fun v => f z.1 (z.2.1,v)) (fun v => f z.1 (z.2.1,v)) z.2.2

noncomputable def nuAt (f : ℝ → Torus3 × Vec3 → ℝ) (z : ℝ × Torus3 × Vec3) :=
  nu (fun v => f z.1 (z.2.1,v)) z.2.2

/-- The defect of a profile evolving with gain and collision frequency frozen at f. -/
noncomputable def residual (k f : ℝ → Torus3 × Vec3 → ℝ) (z : ℝ × Torus3 × Vec3) :=
  gainAt k z - gainAt f z - k z.1 z.2 * (nuAt k z - nuAt f z)

lemma meas_nuAt {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (nuAt f) :=
  core_stab_nu_meas hf

lemma meas_gainAt {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (gainAt f) :=
  measurable_gain_space hf hf

lemma meas_residual {k f : ℝ → Torus3 × Vec3 → ℝ}
    (hk : Measurable (Function.uncurry k)) (hf : Measurable (Function.uncurry f)) :
    Measurable (residual k f) :=
  ((meas_gainAt hk).sub (meas_gainAt hf)).sub (hk.mul ((meas_nuAt hk).sub (meas_nuAt hf)))

lemma collision_bounds (hZ4 : ZhuGainLossZ4) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → Torus3 × Vec3 → ℝ) (s : ℝ),
      Measurable (Function.uncurry f) → (∀ z, 0 ≤ f s z) →
      weightedSupENN3D p (f s) ≤ ENNReal.ofReal A →
      ∀ᵐ z : Torus3 × Vec3 ∂volume,
        0 ≤ nuAt f (s,z) ∧ nuAt f (s,z) ≤ K * ang z.2 ∧
        0 ≤ gainAt f (s,z) ∧ gainAt f (s,z) ≤ K * ang z.2 ^ (1-p) ∧
        |f s z| ≤ A * ang z.2 ^ (-p) := by
  obtain ⟨K,hK,hnu⟩ := core_stab_single hZ4 hp hA
  obtain ⟨G,hG,hg⟩ := Qplus_tail_bound_of_Z4 hZ4 hp hA
  refine ⟨K + G,add_nonneg hK hG,?_⟩
  intro f s hm hn hb
  have hnm : Measurable (fun z => nuAt f (s,z)) :=
    (meas_nuAt hm).comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (fun z => gainAt f (s,z)) :=
    (meas_gainAt hm).comp (measurable_const.prodMk measurable_id)
  have ham : Measurable (fun z : Torus3 × Vec3 => ang z.2) := c_ang_meas.comp measurable_snd
  have hsm := c_slice_meas hm s
  have hset : MeasurableSet {z : Torus3 × Vec3 |
        0 ≤ nuAt f (s,z) ∧ nuAt f (s,z) ≤ (K+G) * ang z.2 ∧
        0 ≤ gainAt f (s,z) ∧ gainAt f (s,z) ≤ (K+G) * ang z.2 ^ (1-p) ∧
        |f s z| ≤ A * ang z.2 ^ (-p)} := by
    simp only [setOf_and, ← Real.norm_eq_abs]
    exact (measurableSet_le measurable_const hnm).inter
      ((measurableSet_le hnm (measurable_const.mul ham)).inter
        ((measurableSet_le measurable_const hgm).inter
          ((measurableSet_le hgm (measurable_const.mul (ham.pow_const _))).inter
            (measurableSet_le hsm.norm (measurable_const.mul (ham.pow_const _))))))
  apply (Measure.ae_prod_iff_ae_ae hset).mpr
  filter_upwards [weak_ae_vel hb, Measure.ae_ae_of_ae_prod (c_ae_bound hA hb)] with x hx hx'
  let F := fun v => f s (x,v)
  have hF : Measurable F := hsm.comp (measurable_const.prodMk measurable_id)
  have hFn : ∀ v, 0 ≤ F v := fun _ => hn _
  filter_upwards [hnu F hF hFn hx', hx'] with v hv hv'
  have hg' := hg F hF hFn hx v
  refine ⟨hv.1, hv.2.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG)
    (ang_pos _).le), hg'.1, hg'.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK) (Real.rpow_nonneg (ang_pos _).le _)), ?_⟩
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv]
  exact cd_cap_le hv'

lemma residual_bound (hZ4 : ZhuGainLossZ4) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k f : ℝ → Torus3 × Vec3 → ℝ) (s : ℝ),
      Measurable (Function.uncurry k) → Measurable (Function.uncurry f) →
      (∀ z, 0 ≤ k s z) → (∀ z, 0 ≤ f s z) →
      weightedSupENN3D p (k s) ≤ ENNReal.ofReal A →
      weightedSupENN3D p (f s) ≤ ENNReal.ofReal A →
      ∀ᵐ z ∂volume, |residual k f (s,z)| ≤ B * ang z.2 ^ (1-p) := by
  obtain ⟨K,hK,hh⟩ := collision_bounds hZ4 hp hA
  refine ⟨K + K + A * (K + K), by positivity, ?_⟩
  intro k f s hkm hfm hkn hfn hkb hfb
  filter_upwards [hh k s hkm hkn hkb, hh f s hfm hfn hfb] with z hk hf
  have hgain : |gainAt k (s,z) - gainAt f (s,z)| ≤ (K+K) * ang z.2 ^ (1-p) := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hk.2.2.1, abs_of_nonneg hf.2.2.1, add_mul]
    exact add_le_add hk.2.2.2.1 hf.2.2.2.1
  have hloss : |nuAt k (s,z) - nuAt f (s,z)| ≤ (K+K) * ang z.2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hk.1, abs_of_nonneg hf.1, add_mul]
    exact add_le_add hk.2.1 hf.2.1
  unfold residual
  apply (abs_sub _ _).trans
  rw [abs_mul, add_mul (K + K) (A * _)]
  refine add_le_add hgain ((mul_le_mul hk.2.2.2.2 hloss (abs_nonneg _)
    (mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _))).trans ?_)
  rw [show (1:ℝ) - p = 1 + -p by ring, Real.rpow_add (ang_pos _), Real.rpow_one]
  exact le_of_eq (by ring)

end BoltzmannRelaxation.PartII
