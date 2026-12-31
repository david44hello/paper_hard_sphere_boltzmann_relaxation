-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
public import BoltzmannRelaxation.Proofs.FixedFinite
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.DampedProfile
import all BoltzmannRelaxation.Proofs.ComparisonPaths
import all BoltzmannRelaxation.Proofs.FixedFinite

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

set_option maxHeartbeats 1700000

noncomputable def v_attenuate (f : ℝ → Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  Real.exp (-(∫ s in Icc (0:ℝ) t, nuAt f (s, v_shift3D s (v_shift3D (-t) z))))

noncomputable def v_perturbation (f : ℝ → Torus3 × Vec3 → ℝ) (h : Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  v_attenuate f t z * (h (v_shift3D (-t) z) - f 0 (v_shift3D (-t) z))

noncomputable def v_comparison (f : ℝ → Torus3 × Vec3 → ℝ) (h : Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  max 0 (f t z + v_perturbation f h t z)

lemma v_comparison_initial (f : ℝ → Torus3 × Vec3 → ℝ)
    {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z) : v_comparison f h 0 = h := by
  funext z
  simp [v_comparison, v_perturbation, v_attenuate, v_c_shift_zero, max_eq_right (hn z)]

lemma v_backward_meas : Measurable (fun z : ℝ × Torus3 × Vec3 => v_shift3D (-z.1) z.2) :=
  v_core_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd)

lemma v_meas_attenuate {f : ℝ → Torus3 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (v_attenuate f)) := by
  let A := fun z : (ℝ × Torus3 × Vec3) × ℝ =>
    nuAt f (z.2, v_shift3D z.2 (v_shift3D (-z.1.1) z.1.2))
  have hm : Measurable A := (meas_nuAt hf).comp (measurable_snd.prodMk
    (v_core_shift3D_meas.comp (measurable_snd.prodMk (v_backward_meas.comp measurable_fst))))
  exact Real.continuous_exp.measurable.comp
    (measurable_setIntegral_Icc (F := A) measurable_const measurable_fst hm).neg

lemma v_meas_perturbation {f : ℝ → Torus3 × Vec3 → ℝ} {h : Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) :
    Measurable (Function.uncurry (v_perturbation f h)) :=
  (v_meas_attenuate hf).mul ((hh.sub (c_slice_meas hf 0)).comp v_backward_meas)

lemma v_meas_comparison {f : ℝ → Torus3 × Vec3 → ℝ} {h : Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) :
    Measurable (Function.uncurry (v_comparison f h)) :=
  measurable_const.max (hf.add (v_meas_perturbation hf hh))

lemma v_attenuate_le {p t T : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : v_IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T) (z : Torus3 × Vec3) :
    |v_attenuate f t z| ≤ 1 := by
  unfold v_attenuate
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s ⟨hs.1,hs.2.trans ht.2⟩ _)

lemma v_perturbation_bound {p t T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {h : Torus3 × Vec3 → ℝ} (hf : v_IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T)
    (hA : 0 ≤ A) (hb : weightedSupENN3D p h ≤ ENNReal.ofReal A)
    (hc : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A) :
    weightedSupENN3D p (v_perturbation f h t) ≤ ENNReal.ofReal (A + A) := by
  apply c_bound_of_ae
  have hdiff := c_ae_bound (add_nonneg hA hA) (c_sub_bound hA hA hb hc)
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hdiff] with z hz
  unfold v_perturbation
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (v_attenuate_le hf ht z))
    (Real.rpow_nonneg (ang_pos z.2).le p)).trans hz

lemma v_comparison_bound {p t T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {h : Torus3 × Vec3 → ℝ} (hf : v_IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T)
    (hA : 0 ≤ A) (hb : weightedSupENN3D p h ≤ ENNReal.ofReal A)
    (hc : ∀ s ∈ Icc (0:ℝ) T, weightedSupENN3D p (f s) ≤ ENNReal.ofReal A) :
    weightedSupENN3D p (v_comparison f h t) ≤ ENNReal.ofReal (A + (A + A)) := by
  have hg := v_perturbation_bound hf ht hA hb (hc 0 ⟨le_rfl,ht.1.trans ht.2⟩)
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA (hc t ht),c_ae_bound (add_nonneg hA hA) hg] with z hz hw
  unfold v_comparison
  rw [abs_of_nonneg (le_max_left _ _)]
  have h : max 0 (f t z + v_perturbation f h t z) ≤ |f t z| + |v_perturbation f h t z| :=
    max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_le_add (le_abs_self _) (le_abs_self _))
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (ang_pos z.2).le p)).trans
  rw [mul_add]
  exact add_le_add hz hw

private lemma v_path_integrability (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : v_IsMild3DSolOn p T f) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume,
      IntervalIntegrable (fun s => nuAt f (s,v_shift3D s z)) volume 0 T ∧
      IntervalIntegrable (fun s => gainAt f (s,v_shift3D s z)) volume 0 T ∧
      IntervalIntegrable (fun s => nuAt f (s,v_shift3D s z) * f s (v_shift3D s z)) volume 0 T := by
  obtain ⟨A,hA,hb⟩ := hf.bounded
  obtain ⟨K,hK,hbound⟩ := collision_bounds hZ4 hp hA
  let S := fun y : ℝ × Torus3 × Vec3 => (y.1, v_shift3D y.1 y.2)
  have hS : Measurable S := measurable_fst.prodMk v_core_shift3D_meas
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
    filter_upwards [(v_c_shift_mp s).quasiMeasurePreserving.ae
      (hbound f s hf.meas (hf.nonneg s hs') (hb s hs'))] with z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩
  filter_upwards [hae,hf.mild_eq] with z hz he
  have hm' : Measurable (fun s : ℝ => (s,v_shift3D s z)) :=
    hS.comp (measurable_id.prodMk measurable_const)
  have hi : IntervalIntegrable (fun s => nuAt f (s,v_shift3D s z)) volume 0 T := by
    apply core_time_int (K := K * ang z.2) ((meas_nuAt hf.meas).comp hm') _ le_rfl hT le_rfl
    filter_upwards [hz] with s hs
    exact (abs_of_nonneg hs.1).le.trans hs.2.1
  have hj : IntervalIntegrable (fun s => gainAt f (s,v_shift3D s z)) volume 0 T := by
    apply core_time_int (K := K * ang z.2 ^ (1-p)) ((meas_gainAt hf.meas).comp hm') _ le_rfl hT le_rfl
    filter_upwards [hz] with s hs
    exact (abs_of_nonneg hs.2.2.1).le.trans hs.2.2.2
  refine ⟨hi,hj,?_⟩
  have hmul : (fun s => nuAt f (s,v_shift3D s z) * f s (v_shift3D s z)) =
      fun s => gainAt f (s,v_shift3D s z) - Q (fun v => f s ((v_shift3D s z).1,v)) z.2 := by
    funext s
    unfold Q gainAt nuAt
    simp only [v_shift3D]
    ring
  rw [hmul]
  exact hj.sub (he T ⟨hT,le_rfl⟩).1

lemma v_comparison_paths (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : v_IsMild3DSolOn p T f)
    {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume, ∀ r ∈ Icc (0:ℝ) T,
      let g := v_perturbation f h
      let k := v_comparison f h
      let D := fun s => -(nuAt f (s,v_shift3D s z) * g s (v_shift3D s z))
      let V := fun s => Q (fun v => k s ((v_shift3D s z).1,v)) z.2 - residual k f (s,v_shift3D s z)
      k r (v_shift3D r z) = f r (v_shift3D r z) + g r (v_shift3D r z) ∧
      IntervalIntegrable D volume 0 r ∧
      g r (v_shift3D r z) = g 0 z + ∫ s in (0:ℝ)..r, D s ∧
      IntervalIntegrable V volume 0 r ∧
      k r (v_shift3D r z) = k 0 z + ∫ s in (0:ℝ)..r, V s := by
  filter_upwards [v_path_integrability hZ4 hp hT hf,hf.mild_eq] with z hz he
  let y := fun s => f s (v_shift3D s z)
  let P := fun s => gainAt f (s, v_shift3D s z)
  let N := fun s => nuAt f (s, v_shift3D s z)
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
    rw [v_c_shift_zero, (he r hr).2]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    unfold P N Q gainAt nuAt
    simp only [v_shift3D]
    ring
  let d := fun r => Real.exp (-(∫ s in Icc (0:ℝ) r, N s)) * (h z - y 0)
  have hd : (fun s => v_perturbation f h s (v_shift3D s z)) = d := by
    funext s
    simp only [v_perturbation, v_attenuate, v_c_shift_add, add_neg_cancel, v_c_shift_zero, d, y, N]
  have hk : (fun s => v_comparison f h s (v_shift3D s z)) = (fun s => max 0 (y s + d s)) := by
    funext s
    exact congrArg (fun a => max 0 (y s + a)) (congrFun hd s)
  have hv : (fun s => Q (fun v => v_comparison f h s ((v_shift3D s z).1,v)) z.2 -
      residual (v_comparison f h) f (s,v_shift3D s z)) =
      fun s => P s - N s * max 0 (y s + d s) := by
    funext s
    change _ = P s - N s * ((fun a => max 0 (y a + d a)) s)
    rw [← hk]
    unfold residual P N Q gainAt nuAt
    simp only [v_shift3D]
    ring
  have hline := damped_line hT (hn z) hN hP hz.1 hz.2.1 hz.2.2 hy
  intro r hr g k D V
  have hD : D = fun s => -(N s * d s) := by
    funext s
    exact congrArg (fun a => -(N s * a)) (congrFun hd s)
  have hV : V = fun s => P s - N s * max 0 (y s + d s) := hv
  have h0 : g 0 z = h z - y 0 := by
    simp [g, y, v_perturbation, v_attenuate, v_c_shift_zero]
  rw [hD,hV,h0,show k 0 = h from v_comparison_initial f hn]
  have hdr : g r (v_shift3D r z) = d r := congrFun hd r
  have hkr : k r (v_shift3D r z) = max 0 (y r + d r) := congrFun hk r
  rw [hdr,hkr]
  have hsol := hline.2 r hr
  exact ⟨hline.1 r hr,hsol.1.neg,hsol.2⟩

lemma v_comparison_difference (hZ4 : ZhuGainLossZ4) {p T : ℝ}
    (hp : 6 < p) (hT : 0 ≤ T) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : v_IsMild3DSolOn p T f) {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    v_perturbation f h t =ᵐ[volume] (fun z => v_comparison f h t z - f t z) := by
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae
    (v_comparison_paths hZ4 hp hT hf hn)] with z hz
  have he := (hz t ht).1
  rw [v_c_shift_add, neg_add_cancel, v_c_shift_zero] at he
  exact eq_sub_of_add_eq' he.symm

end BoltzmannRelaxation.PartII
