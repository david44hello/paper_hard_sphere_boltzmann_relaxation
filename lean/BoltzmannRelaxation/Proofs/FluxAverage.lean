-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma flux_average_ball_volume (y : Torus3) (r : ℝ) :
    volume (Metric.ball y r) = volume (Metric.ball (0 : Torus3) r) := by
  have hmp : MeasurePreserving (fun x : Torus3 => x + y) volume volume := by
    apply measurePreserving_add_right
  have he : (fun x : Torus3 => x + y) ⁻¹' Metric.ball y r =
      Metric.ball (0 : Torus3) r := by
    ext x
    change dist (x + y) y < r ↔ dist x 0 < r
    have hd : dist (x + y) y = dist x 0 := by
      simpa only [zero_add] using dist_add_right x (0 : Torus3) y
    rw [hd]
  calc
    volume (Metric.ball y r) =
        (Measure.map (fun x : Torus3 => x + y) volume) (Metric.ball y r) := by
          rw [hmp.map_eq]
    _ = volume (Metric.ball (0 : Torus3) r) := by
          rw [Measure.map_apply hmp.measurable Metric.isOpen_ball.measurableSet, he]

private lemma flux_average_ball (y : Torus3) (r : ℝ)
    (c e : ℝ≥0∞) (f : Torus3 → ℝ≥0∞)
    (h : ∀ x ∈ Metric.ball y r, c ≤ e + f x) :
    volume (Metric.ball (0 : Torus3) r) * c ≤
      volume (Metric.ball (0 : Torus3) r) * e + ∫⁻ x : Torus3, f x := by
  rw [← flux_average_ball_volume y r]
  calc
    volume (Metric.ball y r) * c =
        ∫⁻ _x in Metric.ball y r, c := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ ≤ ∫⁻ x in Metric.ball y r, e + f x := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
          exact h x hx
    _ = volume (Metric.ball y r) * e +
        ∫⁻ x in Metric.ball y r, f x := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            Measure.restrict_apply_univ, mul_comm e]
    _ ≤ volume (Metric.ball y r) * e + ∫⁻ x : Torus3, f x := by
          exact add_le_add le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

private lemma flux_average_point {B r : ℝ} (hB : 0 < B)
    {g : Torus3 × Vec3 → ℝ}
    (hlip : ∀ (x y : Torus3) (v : Vec3),
      |g (x,v) - g (y,v)| ≤ B * ang v ^ (-14 : ℝ) * dist x y)
    (v : Vec3) (x y : Torus3) (hd : dist x y ≤ r) :
    ang v * |g (y,v)| ≤
      B * r * ang v ^ (-13 : ℝ) + ang v ^ 2 * |g (x,v)| := by
  have hv := ang_pos v
  have hd' : dist y x ≤ r := by
    rw [dist_comm]
    exact hd
  have hb : |g (y,v)| ≤ B * ang v ^ (-14 : ℝ) * r + |g (x,v)| := by
    calc
      |g (y,v)| ≤ |g (y,v) - g (x,v)| + |g (x,v)| := by
        simpa only [sub_add_cancel] using
          abs_add_le (g (y,v) - g (x,v)) (g (x,v))
      _ ≤ B * ang v ^ (-14 : ℝ) * r + |g (x,v)| := by
        exact add_le_add ((hlip y x v).trans
          (mul_le_mul_of_nonneg_left hd'
            (mul_nonneg hB.le (Real.rpow_nonneg hv.le _)))) le_rfl
  have hpow : ang v ^ (-13 : ℝ) = ang v * ang v ^ (-14 : ℝ) := by
    rw [show (-13 : ℝ) = 1 + (-14 : ℝ) by norm_num,
      Real.rpow_add hv, Real.rpow_one]
  have hv2 : ang v ≤ ang v ^ 2 := by
    simpa only [mul_one, pow_two] using
      mul_le_mul_of_nonneg_left (one_le_ang v) hv.le
  calc
    ang v * |g (y,v)| ≤
        ang v * (B * ang v ^ (-14 : ℝ) * r + |g (x,v)|) :=
          mul_le_mul_of_nonneg_left hb hv.le
    _ = B * r * ang v ^ (-13 : ℝ) + ang v * |g (x,v)| := by
          rw [hpow]
          ring
    _ ≤ B * r * ang v ^ (-13 : ℝ) + ang v ^ 2 * |g (x,v)| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))

private lemma flux_average_kernel {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧
      (∫⁻ v : Vec3, ENNReal.ofReal (B * r * ang v ^ (-13 : ℝ))) ≤
        ENNReal.ofReal (ε / 2) := by
  have hk : Integrable (fun v : Vec3 => ang v ^ (-13 : ℝ)) volume := by
    have h := (c_kernel (p := 15) (by norm_num)).1
    rw [show (2 : ℝ) - 15 = -13 by norm_num] at h
    exact h
  let K : ℝ := ∫ v : Vec3, ang v ^ (-13 : ℝ)
  have hK : 0 ≤ K := by
    exact integral_nonneg (fun v => Real.rpow_nonneg (ang_pos v).le _)
  let r := (ε / 2) / (B * K + 1)
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  have hsmall : B * r * K ≤ ε / 2 := by
    calc
      B * r * K = r * (B * K) := by ring
      _ ≤ r * (B * K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = ε / 2 := by
        dsimp only [r]
        exact div_mul_cancel₀ _ (by positivity)
  refine ⟨r, hr, ?_⟩
  have hi : Integrable (fun v : Vec3 => B * r * ang v ^ (-13 : ℝ)) volume :=
    hk.const_mul (B * r)
  have hn : ∀ᵐ v : Vec3 ∂volume, 0 ≤ B * r * ang v ^ (-13 : ℝ) :=
    Eventually.of_forall fun v =>
      mul_nonneg (mul_nonneg hB.le hr.le) (Real.rpow_nonneg (ang_pos v).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul]
  exact ENNReal.ofReal_le_ofReal hsmall

private lemma flux_average_abs {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun z => |g z|) := by
  simpa only [Real.norm_eq_abs] using hg.norm

private lemma flux_average_mass
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g)
    (hi : Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g z|)) :
    (∫⁻ v : Vec3, ∫⁻ x : Torus3, ENNReal.ofReal (ang v ^ 2 * |g (x,v)|)) =
      ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) := by
  let F : Torus3 × Vec3 → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (ang z.2 ^ 2 * |g z|)
  have hF : Measurable F := by
    exact (((c_ang_meas.comp measurable_snd).pow_const (2 : ℕ)).mul
      (flux_average_abs hg)).ennreal_ofReal
  have hn : ∀ᵐ z : Torus3 × Vec3 ∂volume, 0 ≤ ang z.2 ^ 2 * |g z| :=
    Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  calc
    (∫⁻ v : Vec3, ∫⁻ x : Torus3, ENNReal.ofReal (ang v ^ 2 * |g (x,v)|)) =
        ∫⁻ z, F z ∂((volume : Measure Torus3).prod (volume : Measure Vec3)) := by
          exact (lintegral_prod_symm F hF.aemeasurable).symm
    _ = ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) := by
          exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm

set_option maxHeartbeats 800000 in
private lemma flux_average_scaled {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g)
    (hlip : ∀ (x y : Torus3) (v : Vec3),
      |g (x,v) - g (y,v)| ≤ B * ang v ^ (-14 : ℝ) * dist x y)
    (hi : Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g z|))
    (a : Vec3 → Torus3) (ha : Measurable a) :
    volume (Metric.ball (0 : Torus3) r) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g (a v,v)|)) ≤
      volume (Metric.ball (0 : Torus3) r) *
        (∫⁻ v : Vec3, ENNReal.ofReal (B * r * ang v ^ (-13 : ℝ))) +
      ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) := by
  let m := volume (Metric.ball (0 : Torus3) r)
  let A : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (ang v * |g (a v,v)|)
  let E : Vec3 → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (B * r * ang v ^ (-13 : ℝ))
  let F : Torus3 × Vec3 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (ang z.2 ^ 2 * |g z|)
  have hA : Measurable A := by
    exact (c_ang_meas.mul
      ((flux_average_abs hg).comp (ha.prodMk measurable_id))).ennreal_ofReal
  have hE : Measurable E := by
    exact (measurable_const.mul
      (c_ang_meas.pow_const (-13 : ℝ))).ennreal_ofReal
  have hmE : Measurable (fun v => m * E v) := measurable_const.mul hE
  have hpoint (v : Vec3) :
      m * A v ≤ m * E v + ∫⁻ x : Torus3, F (x,v) := by
    apply flux_average_ball (a v) r (A v) (E v) (fun x => F (x,v))
    intro x hx
    have hp := ENNReal.ofReal_le_ofReal
      (flux_average_point hB hlip v x (a v) (Metric.mem_ball.mp hx).le)
    rw [ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg hB.le hr.le) (Real.rpow_nonneg (ang_pos v).le _))
      (mul_nonneg (sq_nonneg _) (abs_nonneg _))] at hp
    exact hp
  calc
    m * (∫⁻ v : Vec3, A v) = ∫⁻ v : Vec3, m * A v :=
      (lintegral_const_mul m hA).symm
    _ ≤ ∫⁻ v : Vec3, m * E v + (∫⁻ x : Torus3, F (x,v)) :=
      lintegral_mono hpoint
    _ = m * (∫⁻ v : Vec3, E v) +
        (∫⁻ v : Vec3, ∫⁻ x : Torus3, F (x,v)) := by
      rw [lintegral_add_left hmE, lintegral_const_mul m hE]
    _ = m * (∫⁻ v : Vec3, E v) +
        ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) := by
      exact congrArg (fun t : ℝ≥0∞ => m * (∫⁻ v : Vec3, E v) + t)
        (flux_average_mass hg hi)

/-- The spatial supremum after any velocity-dependent shift is small for equicontinuous L1-small profiles. -/
lemma flux_average {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Torus3 × Vec3 → ℝ, Measurable g →
      (∀ (x y : Torus3) (v : Vec3),
        |g (x,v) - g (y,v)| ≤ B * ang v ^ (-14 : ℝ) * dist x y) →
      Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g z|) →
      (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) ≤ δ →
      ∀ a : Vec3 → Torus3, Measurable a →
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g (a v,v)|)) ≤ ENNReal.ofReal ε := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  obtain ⟨r, hr, hkernel⟩ := flux_average_kernel hB hε
  let m := volume (Metric.ball (0 : Torus3) r)
  have hm : 0 < m := by
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩
  have hmfin : m ≠ ⊤ := measure_ne_top _ _
  have hhalf : 0 < ε / 2 := half_pos hε
  refine ⟨m.toReal * (ε / 2),
    mul_pos (ENNReal.toReal_pos hm.ne' hmfin) hhalf, ?_⟩
  intro g hg hlip hi hmass a ha
  have hmass' :
      ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) ≤
        m * ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ENNReal.ofReal (m.toReal * (ε / 2)) :=
        ENNReal.ofReal_le_ofReal hmass
      _ = m * ENNReal.ofReal (ε / 2) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmfin]
  have hscaled :
      m * (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g (a v,v)|)) ≤
        m * ENNReal.ofReal ε := by
    calc
      _ ≤ m * (∫⁻ v : Vec3, ENNReal.ofReal (B * r * ang v ^ (-13 : ℝ))) +
          ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g z|) :=
        flux_average_scaled hB hr hg hlip hi a ha
      _ ≤ m * ENNReal.ofReal (ε / 2) + m * ENNReal.ofReal (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hkernel hm.le) hmass'
      _ = m * ENNReal.ofReal ε := by
        rw [← mul_add, ← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]
  have hcancel := mul_le_mul_of_nonneg_left hscaled
    (show (0 : ℝ≥0∞) ≤ m⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hm.ne' hmfin, one_mul] using hcancel

end BoltzmannRelaxation.PartII
