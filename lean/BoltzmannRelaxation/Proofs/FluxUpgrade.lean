-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FiniteContraction
public import BoltzmannRelaxation.Proofs.FluxSource

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma flux_upgrade_path
    (hZ5 : ZhuCarlemanZ5)
    {T p m0 temp : ℝ} {u : Vec3}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp)
    {h : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSolOn p T h)
    {a t A B ε c L : ℝ} (htT : t ≤ T)
    (ha : 0 ≤ a) (hat : a ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 ≤ L)
    (hstart : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ang xv.2 ^ p * |h a xv - maxwellian m0 u temp xv.2| ≤ A)
    (hb : ∀ s ∈ Icc a t, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ang xv.2 ^ p * |h s xv - maxwellian m0 u temp xv.2| ≤ B)
    (hflo : ∀ s ∈ Icc a t,
      fluxNorm3D (fun z => h s z - maxwellian m0 u temp z.2) ≤ ENNReal.ofReal ε)
    (hdamp : ∀ v : Vec3, c ≤ nu (maxwellian m0 u temp) v)
    (hsource : ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      weightedSupENNVel p g ≤ ENNReal.ofReal B →
      (∫ w, ang w * g w) ≤ ε →
      ∀ v : Vec3, ang v ^ p * g v ≤ B →
        ang v ^ p * (2 * Qplus (maxwellian m0 u temp) g v +
          maxwellian m0 u temp v * nu g v + (Qplus g g v + g v * nu g v)) ≤
          nu (maxwellian m0 u temp) v * L) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ p * |h t xv - maxwellian m0 u temp xv.2| ≤
        Real.exp (-(c * (t - a))) * A + L := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := core_M_meas _ _ _
  have ha' := core_ang_meas
  have hh := hsol.meas
  let F := Function.uncurry h
  have hF : Measurable F := hh
  let J := fun z : ℝ × Torus3 × Vec3 =>
    Q (fun w => F (z.1, (z.2.1, w))) z.2.2
  have hJ : Measurable J := by
    exact core_Q_meas
      (fun z : (ℝ × Torus3 × Vec3) × Vec3 => F (z.1.1, (z.1.2.1, z.2)))
      (fun z => z.2.2) (by fun_prop) (by fun_prop)
  have hν : Measurable (nu M) := by
    unfold nu
    apply core_meas_integral
    unfold Function.uncurry
    fun_prop
  let P := fun (s : ℝ) (xv : Torus3 × Vec3) =>
    ang xv.2 ^ p * |J (s, xv) + nu M xv.2 * (F (s, xv) - M xv.2)| ≤
        nu M xv.2 * L ∧
      ang xv.2 ^ p * |F (s, xv) - M xv.2| ≤ B
  have hPm : MeasurableSet {z : ℝ × Torus3 × Vec3 | P z.1 z.2} := by
    have h2 := measurableSet_le
      (show Measurable (fun z : ℝ × Torus3 × Vec3 =>
        ang z.2.2 ^ p * |J z + nu M z.2.2 * (F z - M z.2.2)|) by fun_prop)
      (show Measurable (fun z : ℝ × Torus3 × Vec3 =>
        nu M z.2.2 * L) by fun_prop)
    have h3 := measurableSet_le
      (show Measurable (fun z : ℝ × Torus3 × Vec3 =>
        ang z.2.2 ^ p * |F z - M z.2.2|) by fun_prop)
      (show Measurable (fun _ : ℝ × Torus3 × Vec3 => B) from measurable_const)
    exact h2.inter h3
  have htime : ∀ s ∈ Icc a t, ∀ᵐ xv : Torus3 × Vec3 ∂volume, P s xv := by
    intro s hs
    have hs0 := ha.trans hs.1
    have hpair := hb s hs
    have hslice : ∀ᵐ x : Torus3 ∂volume, ∀ᵐ v : Vec3 ∂volume,
        ang v ^ p * |h s (x, v) - M v| ≤ B :=
      Measure.ae_ae_of_ae_prod hpair
    have hset : MeasurableSet {xv : Torus3 × Vec3 | P s xv} :=
      (measurable_const.prodMk measurable_id) hPm
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have hflo' := c_ae_sup (fun x : Torus3 =>
      ∫⁻ v, ENNReal.ofReal (ang v * |h s (x,v) - M v|)) volume
    filter_upwards [hslice,hflo'] with x hx hx'
    let f := fun w : Vec3 => h s (x, w)
    let g := fun w : Vec3 => |f w - M w|
    have hf : Measurable f := by
      exact hF.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    have hfn : ∀ w, 0 ≤ f w := fun w => hsol.nonneg s ⟨hs0, hs.2.trans htT⟩ (x, w)
    have hg : Measurable g := by unfold g; fun_prop
    have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
    have hbp : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - M w| ≤ B := by
      filter_upwards [hx] with w hw
      exact hw
    have hbg : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |g w| ≤ B := by
      filter_upwards [hbp] with w hw
      rw [abs_of_nonneg (hgn w)]
      exact hw
    have hsup : weightedSupENNVel p g ≤ ENNReal.ofReal B :=
      essSup_le_of_ae_le _ (hbg.mono fun _ hw => ENNReal.ofReal_le_ofReal hw)
    have hsmall : (∫ w : Vec3, ang w * g w) ≤ ε := by
      have hi := c_velocity_integrable hp hB hg hsup
      apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun w => mul_nonneg (ang_pos _).le (hgn w))]
      exact hx'.trans (hflo s hs)
    filter_upwards [hx] with v hv
    have herr := core_collision_remainder hZ5 hp hB hm0 htemp hf hfn hbp v
    have hsrc := hsource g hg hgn hsup hsmall v hv
    change ang v ^ p * |Q f v + nu M v * (f v - M v)| ≤ nu M v * L ∧
      ang v ^ p * |f v - M v| ≤ B
    refine ⟨?_, hv⟩
    apply (mul_le_mul_of_nonneg_left herr
      (Real.rpow_nonneg (ang_pos v).le p)).trans
    exact hsrc
  have hshift : ∀ᵐ s ∂volume.restrict (Ioc a t),
      ∀ᵐ xv : Torus3 × Vec3 ∂volume, P s (shift3D s xv) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (core_shift3D_mp s).quasiMeasurePreserving.ae
      (htime s ⟨hs.1.le, hs.2⟩)
  have hshiftm : MeasurableSet
      {z : ℝ × Torus3 × Vec3 | P z.1 (shift3D z.1 z.2)} :=
    (measurable_fst.prodMk core_shift3D_meas) hPm
  have hpath : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ∀ᵐ s ∂volume.restrict (Ioc a t), P s (shift3D s xv) :=
    (Measure.ae_ae_comm hshiftm).mp hshift
  have hinit : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ang xv.2 ^ p * |h a (shift3D a xv) - M xv.2| ≤ A :=
    (core_shift3D_mp a).quasiMeasurePreserving.ae hstart
  let U := Real.exp (-(c * (t - a))) * A + L
  have hfinal : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ p * |h t (shift3D t xv) - M xv.2| ≤ U := by
    filter_upwards [hpath, hinit, hsol.mild_eq] with xv hpath' hinit' hm
    let v := xv.2
    let y := fun s : ℝ => h s (shift3D s xv) - M v
    let D := fun s : ℝ => Q (fun w => h s ((shift3D s xv).1, w)) v
    have he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧
        y t - y b = ∫ s in b..t, D s := by
      intro b hb'
      obtain ⟨hi0, he0⟩ := hm b ⟨ha.trans hb'.1,hb'.2.trans htT⟩
      obtain ⟨hi1, he1⟩ := hm t ⟨ha.trans hat, htT⟩
      have hib : IntervalIntegrable D volume 0 b := hi0
      have hit : IntervalIntegrable D volume 0 t := hi1
      have hib' := hib.symm.trans hit
      refine ⟨hib', ?_⟩
      have hsum := intervalIntegral.integral_add_adjacent_intervals hib hib'
      change h b (shift3D b xv) = h 0 xv + ∫ s in (0 : ℝ)..b, D s at he0
      change h t (shift3D t xv) = h 0 xv + ∫ s in (0 : ℝ)..t, D s at he1
      unfold y
      linarith only [he0, he1, hsum]
    have hd : ∀ᵐ s ∂volume.restrict (Ioc a t),
        ang v ^ p * |D s + nu M v * y s| ≤ nu M v * L ∧
        ang v ^ p * |y s| ≤ B := by
      filter_upwards [hpath'] with s hs
      exact hs
    exact core_damped_abs y D hat hc (hdamp v)
      (Real.rpow_nonneg (ang_pos v).le p) hA hB hL hinit' he hd
  have hmt : Measurable (h t) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have htarget : MeasurableSet {xv : Torus3 × Vec3 | ang xv.2 ^ p * |h t xv - M xv.2| ≤ U} := by
    have h2 := measurableSet_le
      (show Measurable (fun xv : Torus3 × Vec3 =>
        ang xv.2 ^ p * |h t xv - M xv.2|) by fun_prop)
      (show Measurable (fun _ : Torus3 × Vec3 => U) from measurable_const)
    exact h2
  change ∀ᵐ xv : Torus3 × Vec3 ∂volume,
    ang xv.2 ^ p * |h t xv - M xv.2| ≤ U
  rw [← (core_shift3D_mp t).map_eq]
  exact (ae_map_iff (core_shift3D_mp t).measurable.aemeasurable htarget).mpr hfinal

/-- Flux smallness implies norm smallness after a finite interval. Its length
may depend on the initial weighted bound. The flux threshold does not. -/
lemma flux_upgrade (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ r : ℝ} (u : Vec3) (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ) (hr : 0 < r) :
    let M := maxwellian m u θ
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, 0 ≤ A → ∃ T : ℝ, 0 < T ∧
    ∀ a : ℝ, 0 ≤ a → ∀ h : ℝ → Torus3 × Vec3 → ℝ,
      IsMild3DSolOn p (a + T) h →
      weightedSupENN3D p (h a) ≤ ENNReal.ofReal A →
      (∀ t ∈ Icc a (a+T), fluxNorm3D (fun z => h t z - M z.2) ≤ ENNReal.ofReal ε) →
      weightedSupENN3D p (fun z => h (a+T) z - M z.2) ≤ ENNReal.ofReal r := by
  intro M
  obtain ⟨c,η,hc,hη,hη',hdamp,hsource⟩ := flux_source hZ4 hZ5 u hp hm hθ
  obtain ⟨δ,hδ,hstep⟩ := finite_contraction hc hη hη' hr
  obtain ⟨ε,hε,hgain⟩ := hsource δ hδ
  refine ⟨ε,hε,?_⟩
  intro A hA
  have hp' : 0 ≤ p := by linarith
  obtain ⟨G,hG,hmax⟩ := c_max_sup hp' hm hθ u
  obtain ⟨T,hT,htime⟩ := hstep (A+G) (add_nonneg hA hG)
  refine ⟨T,hT,?_⟩
  intro a ha h hh hb hf
  let d := fun s z => h s z - M z.2
  let F := fun s => weightedNorm3D p (d s)
  have hfin (s) (hs : s ∈ Icc a (a+T)) : weightedSupENN3D p (d s) ≠ ⊤ :=
    c_diff_finite (u := u) hp' hm hθ (c_finite hh ⟨ha.trans hs.1,hs.2⟩)
  obtain ⟨P,hP,hpbd⟩ := hh.bounded
  have hne := fun s => c_norm_nonneg p (d s)
  apply c_sup_le (hfin (a+T) ⟨le_add_of_nonneg_right hT.le,le_rfl⟩)
  apply htime a F (c_norm_le (add_nonneg hA hG) (c_sub_bound hA hG hb hmax))
    (fun t _ => hne t)
  · exact ⟨P+G,fun t ht => c_norm_le (add_nonneg hP hG)
      (c_sub_bound hP hG (hpbd t ⟨ha.trans ht.1,ht.2⟩) hmax)⟩
  intro s t has hst ht B hB hbound
  have hsub : Icc s t ⊆ Icc a (a+T) := Icc_subset_Icc has ht
  have hL : 0 ≤ (1-η)*B + δ := add_nonneg (mul_nonneg (by linarith) hB) hδ.le
  have hs := hfin s (hsub ⟨le_rfl,hst⟩)
  have hpath := flux_upgrade_path hZ5 hp hm hθ hh ht (ha.trans has) hst (hne s) hB hε hc hL
    (c_ae_bound (hne s) (c_sup_le hs le_rfl))
    (fun b hb => c_ae_bound hB (c_sup_le (hfin b (hsub hb)) (hbound b hb)))
    (fun b hb => hf b (hsub hb)) hdamp (hgain B hB) (u := u)
  rw [add_assoc]
  exact c_norm_le (add_nonneg (mul_nonneg (Real.exp_pos _).le (hne s)) hL)
    (c_bound_of_ae hpath)

end BoltzmannRelaxation.PartII
