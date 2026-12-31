-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.DampedProfile

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma path_integrability (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSolOn p T f) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume,
      IntervalIntegrable (fun s => nuAt f (s,shift3D s z)) volume 0 T ∧
      IntervalIntegrable (fun s => gainAt f (s,shift3D s z)) volume 0 T ∧
      IntervalIntegrable (fun s => nuAt f (s,shift3D s z) * f s (shift3D s z)) volume 0 T := by
  obtain ⟨A,hA,hb⟩ := hf.bounded
  obtain ⟨K,hK,hbound⟩ := collision_bounds hZ4 hp hA
  let S := fun y : ℝ × Torus3 × Vec3 => (y.1, shift3D y.1 y.2)
  have hS : Measurable S := measurable_fst.prodMk core_shift3D_meas
  let G := fun y : ℝ × Torus3 × Vec3 =>
    0 ≤ nuAt f (S y) ∧ nuAt f (S y) ≤ K * ang y.2.2 ∧
    0 ≤ gainAt f (S y) ∧ gainAt f (S y) ≤ K * ang y.2.2 ^ (1-p)
  have hm : MeasurableSet {y | G y} := by
    unfold G
    simp only [setOf_and]
    have hn := (meas_nuAt hf.meas).comp hS
    have hg := (meas_gainAt hf.meas).comp hS
    have ha : Measurable (fun y : ℝ × Torus3 × Vec3 => ang y.2.2) := c_ang_meas.comp measurable_snd.snd
    exact (measurableSet_le measurable_const hn).inter
      ((measurableSet_le hn (measurable_const.mul ha)).inter
        ((measurableSet_le measurable_const hg).inter
          (measurableSet_le hg (measurable_const.mul (ha.pow_const _)))))
  have hae : ∀ᵐ z ∂volume, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), G (s,z) := by
    apply (Measure.ae_ae_comm hm).mp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1.le,hs.2⟩
    filter_upwards [(c_shift_mp s).quasiMeasurePreserving.ae
      (hbound f s hf.meas (hf.nonneg s hs') (hb s hs'))] with z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩
  filter_upwards [hae,hf.mild_eq] with z hz he
  have hm' : Measurable (fun s : ℝ => (s,shift3D s z)) :=
    hS.comp (measurable_id.prodMk measurable_const)
  have hi : IntervalIntegrable (fun s => nuAt f (s,shift3D s z)) volume 0 T := by
    apply core_time_int (K := K * ang z.2) ((meas_nuAt hf.meas).comp hm') _ le_rfl hT le_rfl
    filter_upwards [hz] with s hs
    exact (abs_of_nonneg hs.1).le.trans hs.2.1
  have hj : IntervalIntegrable (fun s => gainAt f (s,shift3D s z)) volume 0 T := by
    apply core_time_int (K := K * ang z.2 ^ (1-p)) ((meas_gainAt hf.meas).comp hm') _ le_rfl hT le_rfl
    filter_upwards [hz] with s hs
    exact (abs_of_nonneg hs.2.2.1).le.trans hs.2.2.2
  refine ⟨hi,hj,?_⟩
  have hmul : (fun s => nuAt f (s,shift3D s z) * f s (shift3D s z)) =
      fun s => gainAt f (s,shift3D s z) - Q (fun v => f s ((shift3D s z).1,v)) z.2 := by
    funext s
    unfold Q gainAt nuAt
    simp only [shift3D]
    ring
  rw [hmul]
  exact hj.sub (he T ⟨hT,le_rfl⟩).1

lemma comparison_paths (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSolOn p T f)
    {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume, ∀ r ∈ Icc (0:ℝ) T,
      let g := perturbation f h
      let k := comparison f h
      let D := fun s => -(nuAt f (s,shift3D s z) * g s (shift3D s z))
      let V := fun s => Q (fun v => k s ((shift3D s z).1,v)) z.2 - residual k f (s,shift3D s z)
      k r (shift3D r z) = f r (shift3D r z) + g r (shift3D r z) ∧
      IntervalIntegrable D volume 0 r ∧
      g r (shift3D r z) = g 0 z + ∫ s in (0:ℝ)..r, D s ∧
      IntervalIntegrable V volume 0 r ∧
      k r (shift3D r z) = k 0 z + ∫ s in (0:ℝ)..r, V s := by
  filter_upwards [path_integrability hZ4 hp hT hf,hf.mild_eq] with z hz he
  let y := fun s => f s (shift3D s z)
  let P := fun s => gainAt f (s, shift3D s z)
  let N := fun s => nuAt f (s, shift3D s z)
  have hN : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ N s := by
    intro s hs
    exact integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (hf.nonneg s hs _)
  have hP : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ P s := by
    intro s hs
    exact integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hf.nonneg s hs _) (hf.nonneg s hs _))
  have hy : ∀ r ∈ Icc (0 : ℝ) T, y r = y 0 + ∫ s in (0:ℝ)..r, P s - N s * y s := by
    intro r hr
    unfold y
    rw [c_shift_zero, (he r hr).2]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    unfold P N Q gainAt nuAt
    simp only [shift3D]
    ring
  let d := fun r => Real.exp (-(∫ s in Icc (0:ℝ) r, N s)) * (h z - y 0)
  have hd : (fun s => perturbation f h s (shift3D s z)) = d := by
    funext s
    simp only [perturbation, attenuate, c_shift_add, add_neg_cancel, c_shift_zero, d, y, N]
  have hk : (fun s => comparison f h s (shift3D s z)) = (fun s => max 0 (y s + d s)) := by
    funext s
    exact congrArg (fun a => max 0 (y s + a)) (congrFun hd s)
  have hv : (fun s => Q (fun v => comparison f h s ((shift3D s z).1,v)) z.2 -
      residual (comparison f h) f (s,shift3D s z)) =
      fun s => P s - N s * max 0 (y s + d s) := by
    funext s
    change _ = P s - N s * ((fun a => max 0 (y a + d a)) s)
    rw [← hk]
    unfold residual P N Q gainAt nuAt
    simp only [shift3D]
    ring
  have hline := damped_line hT (hn z) hN hP hz.1 hz.2.1 hz.2.2 hy
  intro r hr g k D V
  have hD : D = fun s => -(N s * d s) := by
    funext s
    exact congrArg (fun a => -(N s * a)) (congrFun hd s)
  have hV : V = fun s => P s - N s * max 0 (y s + d s) := hv
  have h0 : g 0 z = h z - y 0 := by
    simp [g, y, perturbation, attenuate, c_shift_zero]
  rw [hD,hV,h0,show k 0 = h from comparison_initial f hn]
  have hdr : g r (shift3D r z) = d r := congrFun hd r
  have hkr : k r (shift3D r z) = max 0 (y r + d r) := congrFun hk r
  rw [hdr,hkr]
  have hsol := hline.2 r hr
  exact ⟨hline.1 r hr,hsol.1.neg,hsol.2⟩

end BoltzmannRelaxation.PartII
