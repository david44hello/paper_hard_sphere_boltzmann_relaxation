-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.Residual
public import BoltzmannRelaxation.Proofs.LossConvergence
public import BoltzmannRelaxation.Proofs.WeightedError
public import BoltzmannRelaxation.Proofs.VelocityCongr
public import BoltzmannRelaxation.Proofs.StretchTime

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Strong local velocity averaging on the unit interval. -/
def AverageZero (g : ℕ → ℝ → Torus3 × Vec3 → ℝ) : Prop :=
  ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫⁻ tx : ℝ × Torus3,
      ENNReal.ofReal |∫ v : Vec3, g n tx.1 (tx.2, v) * φ v| ∂txMeasure)
      atTop (𝓝 0)

private lemma pointwise_weight {p A y : ℝ} {v : Vec3} (hn : 0 ≤ y)
    (hb : ang v ^ p * y ≤ A) : |y| ≤ A * ang v ^ (-p) := by
  rw [abs_of_nonneg hn, Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv]
  exact cd_cap_le hb

lemma residual_convergence (hZ4 : ZhuGainLossZ4) (hBD : BDGainCompactness)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    (k : ℕ → ℝ → Torus3 × Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (k n))) (hf : Measurable (Function.uncurry f))
    (hb : ∀ n t z, 0 ≤ k n t z ∧ ang z.2 ^ p * k n t z ≤ A)
    (hc : ∀ t z, 0 ≤ f t z ∧ ang z.2 ^ p * f t z ≤ A)
    (ha : AverageZero (fun n t z => k n t z - f t z)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |residual (k n) f z| ∂stMeasure) atTop (𝓝 0) := by
  have hn := fun n t z => (hb n t z).1
  have hsup : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, weightedSupENN3D p (k n t) ≤ ENNReal.ofReal A := by
    intro n t _
    apply c_bound_of_ae
    filter_upwards with z
    rw [abs_of_nonneg (hn n t z)]
    exact (hb n t z).2
  have hsmall : ∀ n t z, 0 ≤ k n t z ∧ k n t z ≤ A := by
    intro n t z
    refine ⟨hn n t z, ?_⟩
    exact (le_mul_of_one_le_left (hn n t z) (Real.one_le_rpow (one_le_ang z.2)
      (show 0 ≤ p by linarith))).trans (hb n t z).2
  have havg := fun (φ : Vec3 → ℝ) (C : ℝ) (hφ : Continuous φ) (hC : 0 ≤ C)
      (hφ' : ∀ v, |φ v| ≤ C * ang v) =>
    vel_avg_conv_of_ang_bound hp hA k k f hm hm hf hn hsup hsmall hc
      (by simpa using (tendsto_const_nhds (x := (0:ℝ≥0∞)) (f := (atTop : Filter ℕ))))
      ha hφ hC hφ'
  have hg := Qplus_L1_conv_of_BD hZ4 hBD hp hA k f hm hf hn hsup hc
    (fun _ => Qplus_test_conv hp hA k f hm hf hn hsup hc havg)
  have hl := loss_convergence hp hA k f hm hf
    (fun n t z => pointwise_weight (hn n t z) (hb n t z).2)
    (fun t z => pointwise_weight (hc t z).1 (hc t z).2) havg
  have hlim := hg.add hl
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) ?_
  intro n
  let G := fun z => gainAt (k n) z - gainAt f z
  let L := fun z : ℝ × Torus3 × Vec3 => k n z.1 z.2 * (nuAt (k n) z - nuAt f z)
  have hG : Measurable (fun z => ENNReal.ofReal |G z|) := by
    simp only [← Real.norm_eq_abs]
    exact ((meas_gainAt (hm n)).sub (meas_gainAt hf)).norm.ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal |G z - L z| ∂stMeasure) ≤
    (∫⁻ z, ENNReal.ofReal |G z| ∂stMeasure) + ∫⁻ z, ENNReal.ofReal |L z| ∂stMeasure
  rw [← lintegral_add_left hG]
  exact lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (abs_sub (G z) (L z))).trans
    (le_of_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))

noncomputable def restrictWeight (p A : ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  min (max 0 (f t z)) (A * ang z.2 ^ (-p))

lemma meas_restrictWeight {p A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (restrictWeight p A f)) :=
  (measurable_const.max hm).min (measurable_const.mul
    ((c_ang_meas.comp measurable_snd.snd).pow_const _))

lemma bound_restrictWeight {p A : ℝ} (hA : 0 ≤ A)
    (f : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) (z : Torus3 × Vec3) :
    0 ≤ restrictWeight p A f t z ∧ ang z.2 ^ p * restrictWeight p A f t z ≤ A := by
  have h := Real.rpow_pos_of_pos (ang_pos z.2) p
  refine ⟨le_min (le_max_left _ _) (mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)), ?_⟩
  unfold restrictWeight
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) h.le).trans
  rw [Real.rpow_neg (ang_pos _).le, mul_left_comm, mul_inv_cancel₀ h.ne', mul_one]

lemma ae_restrictWeight {p A : ℝ} (hA : 0 ≤ A)
    {f : ℝ → Torus3 × Vec3 → ℝ} {t : ℝ} (hn : ∀ z, 0 ≤ f t z)
    (hb : weightedSupENN3D p (f t) ≤ ENNReal.ofReal A) :
    restrictWeight p A f t =ᵐ[volume] f t := by
  filter_upwards [c_ae_bound hA hb] with z hz
  rw [abs_of_nonneg (hn z)] at hz
  have h := pointwise_weight (hn z) hz
  rw [abs_of_nonneg (hn z)] at h
  exact (congrArg (fun y => min y (A * ang z.2 ^ (-p))) (max_eq_right (hn z))).trans
    (min_eq_left h)

end BoltzmannRelaxation.PartII
