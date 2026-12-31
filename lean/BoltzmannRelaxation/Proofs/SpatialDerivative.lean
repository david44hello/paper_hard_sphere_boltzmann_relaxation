-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma sp_smear_test
    {K p : SpacePoint → ℝ} {δ A : ℝ}
    (hK : SKernel K δ) (hm : Measurable p)
    (hp : Integrable p) (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂volume, |p x| ≤ A)
    (z : ℝ → SpacePoint) (hzc : Continuous z) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ t in Ioc (0 : ℝ) 1, sp_smear K p (z t) * ψ t) =
      ∫ y : SpacePoint, K y *
        ∫ t in Ioc (0 : ℝ) 1, p ((z t) + y) * ψ t := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (x : ℝ × SpacePoint) := K x.2 * p (z x.1 + x.2) * ψ x.1
  have hFm : Measurable F := by
    exact ((hK.cont.measurable.comp measurable_snd).mul
      (hm.comp ((hzc.measurable.comp measurable_fst).add measurable_snd))).mul
      (hψ.measurable.comp measurable_fst)
  have hψi : Integrable ψ μ :=
    hψ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmajor : Integrable (fun x : ℝ × SpacePoint =>
      (A * |ψ x.1|) * K x.2) (μ.prod volume) :=
    (hψi.abs.const_mul A).mul_prod hK.moments.int
  have hbd : ∀ᵐ x : ℝ × SpacePoint ∂μ.prod volume,
      |p (z x.1 + x.2)| ≤ A := by
    have hmeas : Measurable (fun x : ℝ × SpacePoint => |p (z x.1 + x.2)|) := by
      simp only [← Real.norm_eq_abs]
      exact (hm.comp ((hzc.measurable.comp measurable_fst).add measurable_snd)).norm
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hmeas measurable_const)).mpr
    filter_upwards with t
    have hmp : MeasurePreserving (fun y : SpacePoint => z t + y) volume volume := by
      simpa only [add_comm (z t)] using
        (show MeasurePreserving (fun y : SpacePoint => y + z t) volume volume from
          sp_translate_mp (z t).1 (z t).2)
    exact hmp.quasiMeasurePreserving.ae hb
  have hFi : Integrable F (μ.prod volume) := by
    apply hmajor.mono' hFm.aestronglyMeasurable
    filter_upwards [hbd] with x hx
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nn _)]
    calc
      _ ≤ K x.2 * A * |ψ x.1| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (hK.nn _)) (abs_nonneg _)
      _ = _ := by ring
  have hswap := integral_integral_swap
    (f := fun t y => F (t, y)) hFi
  calc
    _ = ∫ t, ∫ y, F (t, y) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      change sp_smear K p (z t) * ψ t =
        ∫ y : SpacePoint, K y * p (z t + y) * ψ t
      rw [integral_mul_const]
      rfl
    _ = ∫ y, ∫ t, F (t, y) ∂μ ∂volume := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [F, mul_assoc, integral_const_mul, μ]



private lemma sp_smear_derivative {K p : SpacePoint → ℝ} {dp : SpacePoint → Vec3}
    {δ A : ℝ} (hK : SKernel K δ) (i : Fin 3)
    (hpm : Measurable p) (hdm : Measurable (fun z => dp z i))
    (hpi : Integrable p) (hdi : Integrable (fun z => dp z i)) (hA : 0 ≤ A)
    (hpb : ∀ᵐ x ∂volume, |p x| ≤ A)
    (hdb : ∀ᵐ x ∂volume, |dp x i| ≤ A)
    (hw : WeakGradient p dp) (y : SpacePoint) :
    HasDerivAt (fun r : ℝ => sp_smear K p ((axis i r, (0 : Vec3)) + y))
      (sp_smear K (fun z => dp z i) y) 0 := by
  let z (t : ℝ) : SpacePoint := (axis i t, (0 : Vec3)) + y
  have hzc : Continuous z := ((axis_cont i).prodMk continuous_const).add continuous_const
  have hper : Function.Periodic z 1 := by
    intro t
    have ha : axis i 1 = 0 := by
      funext j
      by_cases hj : j = i <;> simp [axis, hj, Torus1]
    simp [z, axis_add, ha]
  have hzero : z 0 = y := by simp [z]
  have hd := d_weak_classical_real (fun t => sp_smear K p (z t))
      (fun t => sp_smear K (fun x => dp x i) (z t))
      ((sp_smear_cont hK hpi).comp hzc) ((sp_smear_cont hK hdi).comp hzc)
      (fun t => by dsimp only; rw [hper t]) (fun t => by dsimp only; rw [hper t])
  have test : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      (∫ t in Ioc (0 : ℝ) 1, sp_smear K p (z t) * deriv φ t) =
        -∫ t in Ioc (0 : ℝ) 1, sp_smear K (fun x => dp x i) (z t) * φ t := by
    intro φ hc hφ
    rw [sp_smear_test hK hpm hpi hA hpb z hzc _ (contDiff_one_iff_deriv.mp hc).2,
      sp_smear_test hK hdm hdi hA hdb z hzc _ hc.continuous, ← integral_neg]
    apply integral_congr_ae
    have mp : MeasurePreserving (fun w : SpacePoint => y + w) volume volume := by
      simpa only [add_comm y] using
        (show MeasurePreserving (fun w : SpacePoint => w + y) volume volume from
          sp_translate_mp y.1 y.2)
    filter_upwards [mp.quasiMeasurePreserving.ae (hw i φ hc hφ)] with a ha
    simp only [z, add_assoc]
    rw [ha, mul_neg]
  simpa only [hzero] using hd test 0

end BoltzmannRelaxation.PartII
