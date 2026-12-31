-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.SpatialGain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

local instance : IsProbabilityMeasure (volume : Measure Torus3) :=
  ⟨c_torus_volume⟩

local instance : IsProbabilityMeasure txMeasure :=
  ⟨txMeasure_univ⟩

private lemma loss_slice_meas {g : ℝ → Torus3 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (tx : ℝ × Torus3) :
    Measurable (fun w : Vec3 => g tx.1 (tx.2, w)) := by
  have hm : Measurable (fun w : Vec3 => (tx.1, tx.2, w)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  exact hg.comp hm

private lemma loss_nu_data {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ w, |g w| ≤ W * ang w ^ (-p)) (v : Vec3) :
    |g v| ≤ cdCap p W v ∧
    Integrable (fun w => ‖v - w‖ * g w) volume ∧
    |nu g v| ≤ cdRate p W v := by
  have hcap : ∀ w, |g w| ≤ cdCap p W w := by
    intro w
    simpa only [cdCap, div_eq_mul_inv, Real.rpow_neg (ang_pos w).le] using hb w
  obtain ⟨hi, _, hrate⟩ := cd_nu_data hp (cd_cap_profile (p := p) hW) v
  have hm : Measurable (fun w : Vec3 => ‖v - w‖ * g w) :=
    (measurable_const.sub measurable_id).norm.mul hg
  have hd : ∀ w : Vec3, ‖‖v - w‖ * g w‖ ≤ ‖v - w‖ * cdCap p W w := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left (hcap w) (norm_nonneg _)
  have hi' : Integrable (fun w : Vec3 => ‖v - w‖ * g w) volume :=
    hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hd)
  refine ⟨hcap v, hi', ?_⟩
  calc
    |nu g v| = ‖∫ w : Vec3, ‖v - w‖ * g w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : Vec3, ‖‖v - w‖ * g w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : Vec3, ‖v - w‖ * cdCap p W w :=
      integral_mono hi'.norm hi hd
    _ ≤ cdRate p W v := hrate

private lemma loss_pointwise {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hb : ∀ w, |g w| ≤ W * ang w ^ (-p))
    (hc : ∀ w, |h w| ≤ W * ang w ^ (-p)) (v : Vec3) :
    ENNReal.ofReal |g v * (nu g v - nu h v)| ≤
      ENNReal.ofReal (4 * cdJ p W * cdE p W v) ∧
    ENNReal.ofReal |g v * (nu g v - nu h v)| ≤
      ENNReal.ofReal |∫ w : Vec3,
        (g w - h w) * (cdCap p W v * ‖v - w‖)| := by
  obtain ⟨hgv, hgi, hgn⟩ := loss_nu_data hp hW hg hb v
  obtain ⟨_, hhi, hhn⟩ := loss_nu_data hp hW hh hc v
  have hprof := cd_cap_profile (p := p) hW
  have hcap : 0 ≤ cdCap p W v := (hprof.2 v).1
  constructor
  · apply ENNReal.ofReal_le_ofReal
    have hsub : |nu g v - nu h v| ≤ cdRate p W v + cdRate p W v := by
      calc
        _ ≤ |nu g v| + |nu h v| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (nu g v) (nu h v)
        _ ≤ _ := add_le_add hgn hhn
    calc
      |g v * (nu g v - nu h v)| = |g v| * |nu g v - nu h v| := abs_mul _ _
      _ ≤ cdCap p W v * (cdRate p W v + cdRate p W v) :=
        mul_le_mul hgv hsub (abs_nonneg _) hcap
      _ = 4 * cdJ p W * (ang v * cdCap p W v) := by
        unfold cdRate
        ring
      _ ≤ 4 * cdJ p W * cdE p W v :=
        mul_le_mul_of_nonneg_left (cd_one hprof v)
          (mul_nonneg (by norm_num) (cd_Jn hW p))
  · apply ENNReal.ofReal_le_ofReal
    have he :
        (∫ w : Vec3, (g w - h w) * (cdCap p W v * ‖v - w‖)) =
          cdCap p W v * (nu g v - nu h v) := by
      unfold nu
      rw [← integral_sub hgi hhi, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      ring
    rw [he, abs_mul, abs_mul (cdCap p W v), abs_of_nonneg hcap]
    exact mul_le_mul_of_nonneg_right hgv (abs_nonneg _)

private lemma loss_reorder {H : ℝ × Torus3 × Vec3 → ℝ≥0∞}
    (hm : Measurable H) :
    (∫⁻ z, H z ∂stMeasure) =
      ∫⁻ v : Vec3, ∫⁻ tx : ℝ × Torus3, H (tx.1, tx.2, v) ∂txMeasure := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let K : (ℝ × Torus3) × Vec3 → ℝ≥0∞ :=
    fun q => H (q.1.1, q.1.2, q.2)
  have hk : Measurable K := by
    have ha : Measurable (fun q : (ℝ × Torus3) × Vec3 =>
        (q.1.1, q.1.2, q.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact hm.comp ha
  have hinner : Measurable (fun tx : ℝ × Torus3 => ∫⁻ v : Vec3, K (tx, v)) :=
    hk.lintegral_prod_right'
  calc
    (∫⁻ z, H z ∂stMeasure) =
        ∫⁻ t, (∫⁻ xv : Torus3 × Vec3, H (t, xv)) ∂μ :=
      lintegral_prod H hm.aemeasurable
    _ = ∫⁻ t, (∫⁻ x : Torus3, ∫⁻ v : Vec3, H (t, x, v)) ∂μ := by
      apply lintegral_congr_ae
      refine Eventually.of_forall fun t => ?_
      have ht : Measurable (fun xv : Torus3 × Vec3 => H (t, xv)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      exact lintegral_prod (μ := (volume : Measure Torus3))
        (ν := (volume : Measure Vec3)) _ ht.aemeasurable
    _ = ∫⁻ tx : ℝ × Torus3, (∫⁻ v : Vec3, K (tx, v)) ∂txMeasure :=
      (lintegral_prod (μ := μ) (ν := (volume : Measure Torus3))
        (fun tx : ℝ × Torus3 => ∫⁻ v : Vec3, K (tx, v))
        hinner.aemeasurable).symm
    _ = ∫⁻ q, K q ∂(txMeasure.prod (volume : Measure Vec3)) :=
      (lintegral_prod K hk.aemeasurable).symm
    _ = _ := lintegral_prod_symm K hk.aemeasurable

private lemma loss_integrate
    {H : ℕ → ℝ × Torus3 × Vec3 → ℝ≥0∞}
    (hm : ∀ n, Measurable (H n))
    {b : Vec3 → ℝ} (hi : Integrable b volume) (hn : ∀ v, 0 ≤ b v)
    (hb : ∀ n (tx : ℝ × Torus3) (v : Vec3),
      H n (tx.1, tx.2, v) ≤ ENNReal.ofReal (b v))
    (ht : ∀ v : Vec3, Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus3, H n (tx.1, tx.2, v) ∂txMeasure)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, H n z ∂stMeasure) atTop (𝓝 0) := by
  let I : ℕ → Vec3 → ℝ≥0∞ :=
    fun n v => ∫⁻ tx : ℝ × Torus3, H n (tx.1, tx.2, v) ∂txMeasure
  have hmI : ∀ n, Measurable (I n) := by
    intro n
    have ha : Measurable (fun q : Vec3 × ℝ × Torus3 =>
        (q.2.1, q.2.2, q.1)) :=
      measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)
    have hk : Measurable (fun q : Vec3 × ℝ × Torus3 =>
        H n (q.2.1, q.2.2, q.1)) :=
      (hm n).comp ha
    exact hk.lintegral_prod_right'
  have hbI : ∀ n, ∀ᵐ v : Vec3 ∂volume, I n v ≤ ENNReal.ofReal (b v) := by
    intro n
    refine Eventually.of_forall fun v => ?_
    calc
      I n v ≤ ∫⁻ _tx : ℝ × Torus3, ENNReal.ofReal (b v) ∂txMeasure :=
        lintegral_mono (fun tx => hb n tx v)
      _ = ENNReal.ofReal (b v) := by
        rw [lintegral_const, txMeasure_univ, mul_one]
  have hfin : (∫⁻ v : Vec3, ENNReal.ofReal (b v)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun n => ∫⁻ v : Vec3, I n v) atTop
      (𝓝 (∫⁻ _v : Vec3, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun v => ENNReal.ofReal (b v)) hmI hbI hfin ?_
    exact Eventually.of_forall ht
  rw [lintegral_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  exact (loss_reorder (hm n)).symm

/-- Strong convergence of velocity averages with linear growth controls the loss residual. -/
lemma loss_convergence {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (F : ℕ → ℝ → Torus3 × Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (hf : Measurable (Function.uncurry f))
    (hb : ∀ n t z, |F n t z| ≤ W * ang z.2 ^ (-p))
    (hc : ∀ t z, |f t z| ≤ W * ang z.2 ^ (-p))
    (ha : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, (F n tx.1 (tx.2, v) - f tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z : ℝ × Torus3 × Vec3,
      ENNReal.ofReal |F n z.1 z.2 * (nu (fun w => F n z.1 (z.2.1, w)) z.2.2 -
        nu (fun w => f z.1 (z.2.1, w)) z.2.2)| ∂stMeasure) atTop (𝓝 0) := by
  let H : ℕ → ℝ × Torus3 × Vec3 → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal |F n z.1 z.2 * (nu (fun w => F n z.1 (z.2.1, w)) z.2.2 -
      nu (fun w => f z.1 (z.2.1, w)) z.2.2)|
  have hm : ∀ n, Measurable (H n) := by
    intro n
    simp only [H, ← Real.norm_eq_abs]
    exact ((hF n).mul ((core_stab_nu_meas (hF n)).sub
      (core_stab_nu_meas hf))).norm.ennreal_ofReal
  have hest (n : ℕ) (tx : ℝ × Torus3) (v : Vec3) :=
    loss_pointwise hp hW (loss_slice_meas (hF n) tx) (loss_slice_meas hf tx)
      (fun w => hb n tx.1 (tx.2, w)) (fun w => hc tx.1 (tx.2, w)) v
  have hi : Integrable (fun v : Vec3 => 4 * cdJ p W * cdE p W v) volume :=
    (cd_E_int hp W).const_mul (4 * cdJ p W)
  have hn : ∀ v : Vec3, 0 ≤ 4 * cdJ p W * cdE p W v := by
    intro v
    exact mul_nonneg (mul_nonneg (by norm_num) (cd_Jn hW p)) (cd_En hW p v)
  refine loss_integrate (H := H) hm hi hn (fun n tx v => (hest n tx v).1) ?_
  intro v
  have hcap : 0 ≤ cdCap p W v := ((cd_cap_profile (p := p) hW).2 v).1
  have htest := ha (fun w => cdCap p W v * ‖v - w‖)
    (cdCap p W v * (2 * ang v))
    (continuous_const.mul (continuous_const.sub continuous_id).norm)
    (mul_nonneg hcap (mul_nonneg (by norm_num) (ang_pos v).le))
    (by
      intro w
      rw [abs_mul, abs_of_nonneg hcap, abs_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (c_distance_bound v w) hcap)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds htest (fun _ => bot_le) ?_
  intro n
  exact lintegral_mono (fun tx => (hest n tx v).2)

end BoltzmannRelaxation.PartII
