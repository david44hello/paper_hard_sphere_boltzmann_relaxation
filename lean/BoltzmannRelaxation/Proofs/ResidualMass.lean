-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ResidualAE

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The error in Section 8, on the fixed three-torus. -/
lemma residual_vanishes (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness)
    {p T A : ℝ} (hp : 6 < p) (hT : 0 < T) (hA : 0 ≤ A)
    (k : ℕ → ℝ → Torus3 × Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (k n))) (hf : Measurable (Function.uncurry f))
    (hn : ∀ n, ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ k n t z)
    (ho : ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ f t z)
    (hb : ∀ n, ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (k n t) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (ha : AverageZero (fun n t z => k n (T*t) z - f (T*t) z)) :
    Tendsto (fun n => defectMass T (residual (k n) f)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hnb⟩ := residual_bound hZ4 hp hA
  let N := fun n => residual (k n) f
  have hN := fun n => meas_residual (hm n) hf
  refine weighted_error hp hB N hN ?_ ?_
  · intro n
    have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 | |N n z| ≤ B * ang z.2.2 ^ (1-p)} := by
      simp only [← Real.norm_eq_abs]
      exact measurableSet_le (hN n).norm
        (measurable_const.mul ((c_ang_meas.comp measurable_snd.snd).pow_const _))
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    exact hnb _ _ t (hm n) hf (hn n t ht') (ho t ht') (hb n t ht') (hc t ht')
  · have hscale : Measurable (fun z : ℝ × Torus3 × Vec3 => (T*z.1, z.2)) :=
      (measurable_const.mul measurable_fst).prodMk measurable_snd
    have htime (t) (ht : t ∈ Ioo (0:ℝ) 1) : T*t ∈ Icc (0:ℝ) T :=
      ⟨mul_nonneg hT.le ht.1.le, mul_le_of_le_one_right hT.le ht.2.le⟩
    have hv := residual_ae hZ4 hZ5 hBD hp hA (fun n t => k n (T*t)) (fun t => f (T*t))
      (fun n => (hm n).comp hscale) (hf.comp hscale)
      (fun n t ht => hn n _ (htime t ht)) (fun t ht => ho _ (htime t ht))
      (fun n t ht => hb n _ (htime t ht)) (fun t ht => hc _ (htime t ht)) ha
    have hv' : Tendsto (fun n => ENNReal.ofReal T *
        ∫⁻ z : ℝ × Torus3 × Vec3, ENNReal.ofReal |N n (T*z.1,z.2)| ∂stMeasure)
        atTop (𝓝 (ENNReal.ofReal T * 0)) :=
      ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hv'
    refine hv'.congr' ?_
    filter_upwards with n
    symm
    apply stretch_time hT
    simp only [← Real.norm_eq_abs]
    exact (hN n).norm.ennreal_ofReal

end BoltzmannRelaxation.PartII
