-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ComparisonPaths
public import BoltzmannRelaxation.Proofs.AveragingEnds

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma velocity_averaging (hGLPS : GLPSLocalBounded)
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (g : ℕ → ℝ → Torus3 × Vec3 → ℝ) (S : ℕ → ℝ × Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (g n))) (hs : ∀ n, Measurable (S n))
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume, |g n t z| ≤ B ∧ |S n (t,z)| ≤ B)
    (he : ∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => S n (s,shift3D s z)) volume 0 t ∧
      g n t (shift3D t z) = g n 0 z + ∫ s in (0 : ℝ)..t, S n (s,shift3D s z))
    (hw : ∀ t ∈ Icc (0:ℝ) T, ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n t z * ψ z) atTop (𝓝 0)) :
    AverageZero (fun n t => g n (T*t)) := by
  let u := fun n t => g n (T*t)
  have hum (n) : Measurable (Function.uncurry (u n)) :=
    (hm n).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have ht (t) (ht : t ∈ Ioo (0:ℝ) 1) : T*t ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩
  have hub (n) (t) (h : t ∈ Ioo (0:ℝ) 1) : ∀ᵐ z ∂volume, |u n t z| ≤ B :=
    (hb n _ (ht t h)).mono fun _ hz => hz.1
  have hweak := weak_time (g := u) hB hum hub (fun t h => hw _ (ht t h))
  have hloc := hGLPS T B hT hB g S hm hs hb he hweak
  intro φ hφ hφs
  let a := fun n (tx : ℝ × Torus3) => ∫ v, u n tx.1 (tx.2,v) * φ v
  have ha (n) : Measurable (a n) := by
    have hmap : Measurable (fun z : (ℝ × Torus3) × Vec3 => (z.1.1,z.1.2,z.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact (((hum n).comp hmap).mul
      (hφ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  have hi : Integrable (fun v => B * ‖φ v‖) volume :=
    (hφ.integrable_of_hasCompactSupport hφs).norm.const_mul B
  apply averaging_ends (a := a)
    (B := ∫ v, B * ‖φ v‖) (integral_nonneg fun _ => mul_nonneg hB (norm_nonneg _)) ha
  · intro n
    have hset := measurableSet_le (ha n).norm (measurable_const
      (a := ∫ v, B * ‖φ v‖))
    simp only [← Real.norm_eq_abs]
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
    filter_upwards [Measure.ae_ae_of_ae_prod (hub n t h)] with x hx
    apply norm_integral_le_of_norm_le hi
    filter_upwards [hx] with v hv
    rw [norm_mul, Real.norm_eq_abs (u n t (x,v))]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · exact fun χ => hloc φ χ hφ hφs

lemma perturbation_average (hZ4 : ZhuGainLossZ4) (hGLPS : GLPSLocalBounded)
    {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hA : 0 ≤ A) (hf : IsMild3DSolOn p T f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    AverageZero (fun n t => perturbation f (h n) (T*t)) := by
  let g := fun n => perturbation f (h n)
  let S := fun n (z : ℝ × Torus3 × Vec3) => -(nuAt f z * g n z.1 z.2)
  have hgm (n) : Measurable (Function.uncurry (g n)) := meas_perturbation hf.meas (hm n)
  have hs (n) : Measurable (S n) := ((meas_nuAt hf.meas).mul (hgm n)).neg
  obtain ⟨K,hK,hbound⟩ := collision_bounds hZ4 hp hA
  have hf0 := hc 0 ⟨le_rfl,hT.le⟩
  refine velocity_averaging hGLPS hT (B := A+A+K*(A+A)) (by positivity)
    g S hgm hs ?_ ?_ (perturbation_weak hf hp hm hA hb hf0 hw)
  · intro n t ht
    have hg := c_ae_bound (add_nonneg hA hA) (perturbation_bound hf ht hA (hb n) hf0)
    filter_upwards [hg,hbound f t hf.meas (hf.nonneg t ht) (hc t ht)] with z hz hu
    have hv : ang z.2 ≤ ang z.2 ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang z.2) (show 1 ≤ p by linarith)
    have hg' : ang z.2 * |g n t z| ≤ A+A :=
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans hz
    constructor
    · exact ((le_mul_of_one_le_left (abs_nonneg _) (one_le_ang _)).trans hg').trans
        (le_add_of_nonneg_right (by positivity))
    · change |-(nuAt f (t,z) * g n t z)| ≤ _
      rw [abs_neg,abs_mul,abs_of_nonneg hu.1]
      apply (mul_le_mul_of_nonneg_right hu.2.1 (abs_nonneg _)).trans
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hg' hK).trans (le_add_of_nonneg_left (by positivity))
  · intro n
    filter_upwards [comparison_paths hZ4 hp hT.le hf (hn n)] with z hz
    exact fun t ht => ⟨(hz t ht).2.1,(hz t ht).2.2.1⟩

end BoltzmannRelaxation.PartII
