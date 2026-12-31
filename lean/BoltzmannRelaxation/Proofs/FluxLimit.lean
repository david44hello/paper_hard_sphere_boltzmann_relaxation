-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma flux_ae_subsequence
    (g : ℕ → Torus3 × Vec3 → ℝ) (f : Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n)) (hf : Measurable f)
    (hi : ∀ n, Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g n z - f z|))
    (hc : Tendsto (fun n => ∫ z, ang z.2 ^ 2 * |g n z - f z|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ z : Torus3 × Vec3 ∂volume,
        Tendsto (fun j => g (φ j) z) atTop (𝓝 (f z)) := by
  let W : (Torus3 × Vec3 → ℝ) → Torus3 × Vec3 → ℝ :=
    fun u z => ang z.2 ^ 2 * u z
  have h0 : Tendsto
      (fun n => ENNReal.ofReal (∫ z, ang z.2 ^ 2 * |g n z - f z|))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hc
  have he : Tendsto
      (fun n => eLpNorm (W (g n) - W f) 1 volume) atTop (𝓝 0) := by
    refine h0.congr' (Eventually.of_forall fun n => ?_)
    change ENNReal.ofReal (∫ z : Torus3 × Vec3, ang z.2 ^ 2 * |g n z - f z|) =
      eLpNorm (W (g n) - W f) 1 volume
    have hn : ∀ᵐ z : Torus3 × Vec3 ∂volume,
        0 ≤ ang z.2 ^ 2 * |g n z - f z| :=
      ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) hn,
      eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    change ENNReal.ofReal (ang z.2 ^ 2 * |g n z - f z|) =
      ‖ang z.2 ^ 2 * g n z - ang z.2 ^ 2 * f z‖ₑ
    have hsq : |ang z.2 ^ 2| = ang z.2 ^ 2 :=
      abs_of_nonneg (sq_nonneg (ang z.2))
    rw [← mul_sub, Real.enorm_eq_ofReal_abs, abs_mul, hsq]
    exact ((((c_ang_meas.comp measurable_snd).pow_const (2 : ℕ)).mul (hg n)).sub
      (((c_ang_meas.comp measurable_snd).pow_const (2 : ℕ)).mul hf)).aestronglyMeasurable
  have hm : TendstoInMeasure volume (fun n => W (g n)) atTop (W f) := by
    exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero he
  obtain ⟨φ, hφ, ha⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ, hφ.tendsto_atTop, ?_⟩
  filter_upwards [ha] with z hz
  have hz' : Tendsto (fun j => ang z.2 ^ 2 * g (φ j) z) atTop
      (𝓝 (ang z.2 ^ 2 * f z)) := hz
  have hne : ang z.2 ^ 2 ≠ 0 := (pow_pos (ang_pos z.2) 2).ne'
  have hcancel (r : ℝ) : ang z.2 ^ 2 * r / ang z.2 ^ 2 = r := by
    exact (div_eq_iff hne).2 (mul_comm _ _)
  rw [← hcancel (f z)]
  refine (hz'.div_const (ang z.2 ^ 2)).congr' ?_
  exact Eventually.of_forall fun j => hcancel (g (φ j) z)

private lemma flux_velocity_fatou {ε : ℝ}
    (u : ℕ → Vec3 → ℝ) (w : Vec3 → ℝ)
    (hu : ∀ j, Measurable (u j))
    (hc : ∀ᵐ v : Vec3 ∂volume,
      Tendsto (fun j => u j v) atTop (𝓝 (w v)))
    (hb : ∀ᶠ j in atTop,
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |u j v|)) ≤ ENNReal.ofReal ε) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |w v|)) ≤ ENNReal.ofReal ε := by
  let F : ℕ → Vec3 → ℝ≥0∞ :=
    fun j v => ENNReal.ofReal (ang v * |u j v|)
  have hF : ∀ j, Measurable (F j) := by
    intro j
    have habs : Measurable (fun v => |u j v|) := by
      simpa only [Real.norm_eq_abs] using (hu j).norm
    exact (c_ang_meas.mul habs).ennreal_ofReal
  have hbound : (fun j => ∫⁻ v : Vec3, F j v) ≤ᶠ[atTop]
      (fun _ : ℕ => ENNReal.ofReal ε) := hb
  calc
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |w v|)) ≤
        ∫⁻ v : Vec3, liminf (fun j => F j v) atTop := by
      refine lintegral_mono_ae ?_
      filter_upwards [hc] with v hv
      have ht : Tendsto (fun j => ang v * |u j v|) atTop
          (𝓝 (ang v * |w v|)) :=
        tendsto_const_nhds.mul hv.abs
      have ht' : Tendsto (fun j => F j v) atTop
          (𝓝 (ENNReal.ofReal (ang v * |w v|))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ht
      exact ht'.liminf_eq.ge
    _ ≤ liminf (fun j => ∫⁻ v : Vec3, F j v) atTop := by
      apply lintegral_liminf_le
      exact hF
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ε) atTop :=
      liminf_le_liminf hbound
    _ = ENNReal.ofReal ε := by simp

/-- Pass a uniform bound on the flux of free translates through a weighted L¹ limit. -/
lemma flux_limit {ε : ℝ} (hε : 0 < ε)
    (g : ℕ → Torus3 × Vec3 → ℝ) (f : Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n)) (hf : Measurable f)
    (hi : ∀ n, Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ 2 * |g n z - f z|))
    (hc : Tendsto (fun n => ∫ z, ang z.2 ^ 2 * |g n z - f z|) atTop (𝓝 0))
    (hpair : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ x : Torus3,
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v *
        |g n (shift3D (-t) (x,v)) - g k (shift3D (-t) (x,v))|)) ≤ ENNReal.ofReal ε) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, fluxNorm3D
      (fun z => g n (shift3D (-t) z) - f (shift3D (-t) z)) ≤ ENNReal.ofReal ε := by
  obtain ⟨φ, hφ, hlim⟩ := flux_ae_subsequence g f hg hf hi hc
  filter_upwards [hpair] with n hn
  intro t ht
  have hmp := c_shift_mp (-t)
  have hshift : ∀ᵐ z : Torus3 × Vec3 ∂volume,
      Tendsto (fun j => g (φ j) (shift3D (-t) z)) atTop
        (𝓝 (f (shift3D (-t) z))) :=
    hmp.quasiMeasurePreserving.ae hlim
  rw [Measure.volume_eq_prod] at hshift
  have hsections := Measure.ae_ae_of_ae_prod hshift
  unfold fluxNorm3D
  refine essSup_le_of_ae_le (ENNReal.ofReal ε) ?_
  filter_upwards [hsections] with x hx
  have hs : Measurable (fun v : Vec3 => shift3D (-t) (x, v)) :=
    hmp.measurable.comp (measurable_const.prodMk measurable_id)
  refine flux_velocity_fatou
    (fun j v => g n (shift3D (-t) (x, v)) - g (φ j) (shift3D (-t) (x, v)))
    (fun v => g n (shift3D (-t) (x, v)) - f (shift3D (-t) (x, v)))
    (fun j => ((hg n).comp hs).sub ((hg (φ j)).comp hs)) ?_ ?_
  · filter_upwards [hx] with v hv
    exact tendsto_const_nhds.sub hv
  · filter_upwards [hφ.eventually hn] with j hj
    exact hj t ht x

end BoltzmannRelaxation.PartII
