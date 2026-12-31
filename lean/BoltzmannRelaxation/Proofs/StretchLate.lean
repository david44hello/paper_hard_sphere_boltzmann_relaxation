-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchProfile
public import BoltzmannRelaxation.Proofs.StretchReach
public import BoltzmannRelaxation.Proofs.WeakStability
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.StretchLocal
import all BoltzmannRelaxation.Proofs.StretchDefect
import all BoltzmannRelaxation.Proofs.StretchProfile
import all BoltzmannRelaxation.Proofs.StretchReach
import all BoltzmannRelaxation.Proofs.LateLines
import all BoltzmannRelaxation.Proofs.LateFlux
import all BoltzmannRelaxation.Proofs.LateComparison
import all BoltzmannRelaxation.Proofs.LateStage
import all BoltzmannRelaxation.Proofs.FluxUpgrade

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

set_option maxHeartbeats 1700000

private lemma v_flux_upgrade_path
    (hZ5 : ZhuCarlemanZ5)
    {T p m0 temp : ℝ} {u : Vec3}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp)
    {h : ℝ → Torus3 × Vec3 → ℝ} (hsol : v_IsMild3DSolOn p T h)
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
      ∀ᵐ xv : Torus3 × Vec3 ∂volume, P s (v_shift3D s xv) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (v_core_shift3D_mp s).quasiMeasurePreserving.ae
      (htime s ⟨hs.1.le, hs.2⟩)
  have hshiftm : MeasurableSet
      {z : ℝ × Torus3 × Vec3 | P z.1 (v_shift3D z.1 z.2)} :=
    (measurable_fst.prodMk v_core_shift3D_meas) hPm
  have hpath : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ∀ᵐ s ∂volume.restrict (Ioc a t), P s (v_shift3D s xv) :=
    (Measure.ae_ae_comm hshiftm).mp hshift
  have hinit : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ang xv.2 ^ p * |h a (v_shift3D a xv) - M xv.2| ≤ A :=
    (v_core_shift3D_mp a).quasiMeasurePreserving.ae hstart
  let U := Real.exp (-(c * (t - a))) * A + L
  have hfinal : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ p * |h t (v_shift3D t xv) - M xv.2| ≤ U := by
    filter_upwards [hpath, hinit, hsol.mild_eq] with xv hpath' hinit' hm
    let v := xv.2
    let y := fun s : ℝ => h s (v_shift3D s xv) - M v
    let D := fun s : ℝ => Q (fun w => h s ((v_shift3D s xv).1, w)) v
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
      change h b (v_shift3D b xv) = h 0 xv + ∫ s in (0 : ℝ)..b, D s at he0
      change h t (v_shift3D t xv) = h 0 xv + ∫ s in (0 : ℝ)..t, D s at he1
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
  rw [← (v_core_shift3D_mp t).map_eq]
  exact (ae_map_iff (v_core_shift3D_mp t).measurable.aemeasurable htarget).mpr hfinal

lemma v_flux_upgrade (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ r : ℝ} (u : Vec3) (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ) (hr : 0 < r) :
    let M := maxwellian m u θ
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, 0 ≤ A → ∃ T : ℝ, 0 < T ∧ ∀ [sv : Stretch],
    ∀ a : ℝ, 0 ≤ a → ∀ h : ℝ → Torus3 × Vec3 → ℝ,
      v_IsMild3DSolOn p (a + T) h →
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
  intro sv a ha h hh hb hf
  let d := fun s z => h s z - M z.2
  let F := fun s => weightedNorm3D p (d s)
  have hfin (s) (hs : s ∈ Icc a (a+T)) : weightedSupENN3D p (d s) ≠ ⊤ :=
    c_diff_finite (u := u) hp' hm hθ (v_c_finite hh ⟨ha.trans hs.1,hs.2⟩)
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
  have hpath := v_flux_upgrade_path hZ5 hp hm hθ hh ht (ha.trans has) hst (hne s) hB hε hc hL
    (c_ae_bound (hne s) (c_sup_le hs le_rfl))
    (fun b hb => c_ae_bound hB (c_sup_le (hfin b (hsub hb)) (hbound b hb)))
    (fun b hb => hf b (hsub hb)) hdamp (hgain B hB) (u := u)
  rw [add_assoc]
  exact c_norm_le (add_nonneg (mul_nonneg (Real.exp_pos _).le (hne s)) hL)
    (c_bound_of_ae hpath)

private lemma v_late_lines {a T c b q : ℝ}
    {k : ℝ → Torus3 × Vec3 → ℝ} {N : ℝ × Torus3 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry k)) (hN : Measurable N)
    (h : ∀ s ∈ Icc a T, ∀ᵐ z ∂volume,
      c ≤ nuAt k (s,z) ∧ |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) :
    ∀ᵐ w : Torus3 × Vec3 ∂volume, ∀ᵐ s ∂volume.restrict (Icc a T),
      c ≤ nuAt k (s, v_shift3D s w) ∧ |N (s, v_shift3D s w)| ≤ c * (b * ang w.2 ^ (-q)) := by
  have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (z.1,v_shift3D z.1 z.2)) :=
    measurable_fst.prodMk v_core_shift3D_meas
  have hs : MeasurableSet {z : ℝ × Torus3 × Vec3 |
      c ≤ nuAt k (z.1, v_shift3D z.1 z.2) ∧
      |N (z.1, v_shift3D z.1 z.2)| ≤ c * (b * ang z.2.2 ^ (-q))} := by
    simp only [setOf_and,← Real.norm_eq_abs]
    exact (measurableSet_le measurable_const ((meas_nuAt hm).comp hmap)).inter
      (measurableSet_le (hN.comp hmap).norm (measurable_const.mul (measurable_const.mul
        ((c_ang_meas.comp measurable_snd.snd).pow_const _))))
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  exact (v_c_shift_mp s).quasiMeasurePreserving.ae (h s hs')

private lemma v_damped_remainder (hZ5 : ZhuCarlemanZ5)
    {p P T ε A c b q : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (hT : 0 < T)
    (hA : 0 ≤ A) (hc : 0 < c) (hb' : 0 ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ [sv : Stretch], ∀ a B : ℝ, 0 ≤ a →
      ∀ (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        v_IsMild3DSolOn p T h → v_ApproxOn p T B k N →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        weightedSupENN3D p (fun z => h a z - k a z) ≤ ENNReal.ofReal A →
        (∀ s ∈ Icc a T, ∀ᵐ z ∂volume, c ≤ nuAt k (s,z) ∧
          |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) →
        ∀ t ∈ Icc a T, ∀ᵐ z : Torus3 × Vec3 ∂volume,
          |h t z - k t z| ≤ Real.exp (-(c*(t-a))) * (A * ang z.2 ^ (-p)) +
            b * ang z.2 ^ (-q) + (ε + C * v_cTravel (fun s y => h s y - k s y) t z) := by
  let e := ε / T
  have he : 0 < e := div_pos hε hT
  obtain ⟨C,hC,hsrc⟩ := source_rise hZ5 hp hP he
  obtain ⟨K,hK,hfl⟩ := c_flux_constant hp
  refine ⟨C,hC,?_⟩
  intro sv a B ha h k N hh hk hb hstart hlate t ht'
  have ht : t ∈ Icc (0:ℝ) T := ⟨ha.trans ht'.1,ht'.2⟩
  let d := fun s y => h s y - k s y
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hhb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).1
  have hkb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).2
  have hdb : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hhb s hs) (hkb s hs)
  have hgood := (v_c_good_lines hh.meas hhb).and
    ((v_c_good_lines hk.meas hkb).and ((v_c_good_lines hd hdb).and
      ((v_c_point_lines hP hh.meas hhb).and (v_c_point_lines hP hk.meas hkb))))
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hgood,
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae (v_late_lines hk.meas hk.measN hlate),
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae ((v_c_shift_mp a).quasiMeasurePreserving.ae
      (c_ae_bound hA hstart)),
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae hh.mild_eq,
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae hk.mild_eq] with z hz hN hinit hh' hk'
  let w := v_shift3D (-t) z
  let f := fun s => (cMoment d s (v_shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hm : Measurable (fun s : ℝ => (s, (v_shift3D s w).1)) :=
      measurable_id.prodMk
        (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
    exact ((c_moment_meas hd).comp hm).ennreal_toReal
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  let L := K * (P + P)
  have hL : 0 ≤ L := by unfold L; positivity
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ L := by
    filter_upwards [hz.2.2.1, ae_restrict_mem measurableSet_Icc] with s hs hs'
    have hm := hs.2.trans (hfl _ (add_nonneg hP hP) _ (hdb s hs'))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
      (le_of_eq (ENNReal.toReal_ofReal hL))
  obtain ⟨hi, htravel⟩ := c_travel_integral ht.1 hL hfm hfn hfb
  have hboth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      |v_cPathSource h k w s + nuAt k (s,v_shift3D s w) * v_cPathDiff h k w s| ≤ e + C * f s := by
    filter_upwards [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs' hd' hv hv' hst
    let x := (v_shift3D s w).1
    let F := fun u => h s (x, u)
    let G := fun u => k s (x, u)
    have hf : CVelProfile p P F :=
      ⟨(c_slice_meas hh.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hh.nonneg s (hsub hst) (x, u), hs.1⟩
    have hg : CVelProfile p P G :=
      ⟨(c_slice_meas hk.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hk.nonneg s (hsub hst) (x, u), hs'.1⟩
    have hfe : f s = ∫ u : Vec3, ang u * |F u - G u| :=
      c_moment_real (d := d) (x := x) hp (add_nonneg hP hP)
        (c_slice_meas hd s) hd'.1
    rw [hfe]
    exact hsrc F G hf hg w.2 hv
  let E := fun s => N (s, v_shift3D s w)
  have hm : Measurable (fun s : ℝ => (s, v_shift3D s w)) :=
    measurable_id.prodMk (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const))
  have hfwd : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => v_cPathSource h k w s + E s) volume 0 r ∧
      v_cPathDiff h k w r = v_cPathDiff h k w 0 +
        ∫ s in (0 : ℝ)..r, v_cPathSource h k w s + E s := by
    intro r hr
    have h₁ := hh' r (hsub hr)
    have h₂ := hk' r (hsub hr)
    have he : (fun s => v_cPathSource h k w s + E s) =
        fun s => Q (fun u => h s ((v_shift3D s w).1, u)) w.2 -
          (Q (fun u => k s ((v_shift3D s w).1, u)) w.2 - N (s, v_shift3D s w)) := by
      funext s
      unfold v_cPathSource E
      ring
    rw [he]
    refine ⟨h₁.1.sub h₂.1, ?_⟩
    unfold v_cPathDiff w
    rw [v_c_shift_zero, h₁.2, h₂.2, intervalIntegral.integral_sub h₁.1 h₂.1]
    ring
  have hrev : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => v_cPathSource k h w s + -E s) volume 0 r ∧
      v_cPathDiff k h w r = v_cPathDiff k h w 0 +
        ∫ s in (0 : ℝ)..r, v_cPathSource k h w s + -E s := by
    intro r hr
    have he : (fun s => v_cPathSource k h w s + -E s) =
        fun s => -(v_cPathSource h k w s + E s) := by
      funext s
      unfold v_cPathSource
      ring
    rw [he]
    refine ⟨(hfwd r hr).1.neg, ?_⟩
    rw [intervalIntegral.integral_neg]
    have he' := (hfwd r hr).2
    unfold v_cPathDiff at *
    linarith only [he']
  let U := A * ang z.2 ^ (-p)
  let V := b * ang z.2 ^ (-q)
  have hU : 0 ≤ U := mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)
  have hV : 0 ≤ V := mul_nonneg hb' (Real.rpow_nonneg (ang_pos _).le _)
  have hu : |v_cPathDiff h k w a| ≤ U := core_weight_unwrap hinit
  have hforce : ∀ᵐ s ∂volume.restrict (Icc a t),
      (0 ≤ v_cPathDiff h k w s → v_cPathSource h k w s + E s + c*v_cPathDiff h k w s ≤
        c * V + (e + C * f s)) ∧
      (0 ≤ v_cPathDiff k h w s → v_cPathSource k h w s + -E s + c*v_cPathDiff k h w s ≤
        c * V + (e + C * f s)) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc ha le_rfl) le_rfl) hboth,
      ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) hN] with s hs hs'
    have hν : c ≤ nuAt k (s,v_shift3D s w) := hs'.1
    have hE : |E s| ≤ c*V := hs'.2
    have hrevD : v_cPathDiff k h w s = -v_cPathDiff h k w s := by unfold v_cPathDiff; ring
    have hrevS : v_cPathSource k h w s = -v_cPathSource h k w s := by unfold v_cPathSource; ring
    rw [hrevD,hrevS]
    constructor
    · intro hpos
      linarith only [(abs_le.mp hs).2,(abs_le.mp hE).2,mul_le_mul_of_nonneg_right hν hpos]
    · intro hpos
      linarith only [(abs_le.mp hs).1,(abs_le.mp hE).1,mul_le_mul_of_nonneg_right hν hpos]
  have h₁ := rise_damping ha ht'.1 hc hU hV he.le hC.le
    ((hh.meas.comp hm).sub (hk.meas.comp hm)) ((le_abs_self _).trans hu) hfwd hi hfn
    (hforce.mono fun _ hs => hs.1)
  have hu' : v_cPathDiff k h w a ≤ U := by
    apply (le_abs_self _).trans
    unfold v_cPathDiff
    rw [abs_sub_comm]
    exact hu
  have h₂ := rise_damping ha ht'.1 hc hU hV he.le hC.le
    ((hk.meas.comp hm).sub (hh.meas.comp hm)) hu' hrev hi hfn
    (hforce.mono fun _ hs => hs.2)
  have hw : v_shift3D t w = z := by
    unfold w
    rw [v_c_shift_add, neg_add_cancel, v_c_shift_zero]
  change h t (v_shift3D t w) - k t (v_shift3D t w) ≤ _ at h₁
  change k t (v_shift3D t w) - h t (v_shift3D t w) ≤ _ at h₂
  rw [hw] at h₁ h₂
  have hrt : e * t ≤ ε :=
    (mul_le_mul_of_nonneg_left ht.2 he.le).trans (div_mul_cancel₀ _ hT.ne').le
  exact (abs_sub_le_iff.mpr ⟨h₁,h₂⟩).trans (add_le_add le_rfl (add_le_add hrt le_rfl))

lemma v_late_flux (hZ5 : ZhuCarlemanZ5) {p q ε c : ℝ}
    (hp : 6 < p) (hq : 5 < q) (hqp : q ≤ p) (hε : 0 < ε) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 ≤ A → ∃ L : ℝ, 0 < L ∧
      ∀ T P : ℝ, 0 < T → 0 ≤ P → ∃ D : ℝ, 0 < D ∧ ∀ [sv : Stretch],
      ∀ (a B : ℝ) (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        0 ≤ a → v_IsMild3DSolOn p T h → v_ApproxOn p T B k N →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        weightedSupENN3D p (fun z => h a z - k a z) ≤ ENNReal.ofReal A →
        (∀ s ∈ Icc a T, ∀ᵐ z ∂volume, c ≤ nuAt k (s,z) ∧
          |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) →
        (∀ s ∈ Icc (0:ℝ) T, (∫ z, ang z.2 ^ 2 * |h s z - k s z|) ≤ D) →
        ∀ t ∈ Icc (a+L) T, fluxNorm3D (fun z => h t z - k t z) ≤ ENNReal.ofReal ε := by
  obtain ⟨K,hK,hflux⟩ := flux_constant hq
  let b := (ε/4)/K
  have hb : 0 < b := by unfold b; positivity
  have hKb : K*b = ε/4 := mul_div_cancel₀ _ hK.ne'
  let U : Torus3 × Vec3 → ℝ := fun z => (b+b) * ang z.2 ^ (-q)
  have hU : ∀ z, 0 ≤ U z := fun z => mul_nonneg (add_nonneg hb.le hb.le)
    (Real.rpow_nonneg (ang_pos _).le _)
  have hmU : Measurable U :=
    measurable_const.mul ((c_ang_meas.comp measurable_snd).pow_const _)
  have hfU : fluxNorm3D U ≤ ENNReal.ofReal (ε/2) := by
    have hk : K*(b+b) = ε/2 := by linarith
    rw [← hk]
    apply hflux _ (add_nonneg hb.le hb.le)
    apply c_bound_of_ae
    filter_upwards with z
    rw [abs_of_nonneg (hU z)]
    unfold U
    rw [mul_left_comm,← Real.rpow_add (ang_pos _),add_neg_cancel,Real.rpow_zero,mul_one]
  refine ⟨b,hb,?_⟩
  intro A hA
  obtain ⟨L,hL,hl⟩ := c_exp_small hA hc hb
  refine ⟨L,hL,?_⟩
  intro T P hT hP
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,havg⟩ := v_c_spatial_average hp (add_nonneg hP hP) hT hε4
  obtain ⟨C,hC,hline⟩ := v_damped_remainder hZ5 (q := q)
    hp hP hT hA hc hb.le hδ
  obtain ⟨W,hW,hspace⟩ := havg C hC
  let D := (ε/4)/W
  have hD : 0 < D := div_pos hε4 hW
  refine ⟨D,hD,?_⟩
  intro sv a B h k N ha hh hk hbound hstart hlate herr t ht
  have hat : a ≤ t := (le_add_of_nonneg_right hL.le).trans ht.1
  have h0t := ha.trans hat
  have ht' := show t ∈ Icc a T from ⟨hat,ht.2⟩
  have hline' := hline a B ha h k N hh hk hbound hstart hlate t ht'
  have htime : Real.exp (-(c*(t-a))) * A ≤ b := by
    rw [mul_comm, ← neg_mul]
    exact (hl _ (by linarith [ht.1] : L ≤ t-a)).le
  let d := fun s z => h s z - k s z
  let g := fun z => max (|d t z| - U z) 0
  have hng (z) : 0 ≤ g z := le_max_right _ _
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hfg : fluxNorm3D g ≤ ENNReal.ofReal (ε/2) := by
    have hf := hspace t D h0t ht.2 hD.le d (hh.meas.sub hk.meas)
      (fun s hs => c_sub_bound hP hP (hbound s (hsub hs)).1 (hbound s (hsub hs)).2)
      (fun s hs => herr s (hsub hs)) g
    rw [show W * D = ε/4 from mul_div_cancel₀ _ hW.ne',show ε/4+ε/4 = ε/2 by ring] at hf
    apply hf
    · filter_upwards with z
      rw [abs_of_nonneg (hng z)]
      exact max_le (sub_le_self _ (hU z)) (abs_nonneg _)
    · filter_upwards [hline'] with z hz
      have htr : 0 ≤ v_cTravel d t z := integral_nonneg fun _ => ENNReal.toReal_nonneg
      rw [abs_of_nonneg (hng z)]
      refine max_le ?_ (add_nonneg hδ.le (mul_nonneg hC.le htr))
      apply sub_le_iff_le_add'.mpr
      apply hz.trans
      apply add_le_add_left
      unfold U
      rw [add_mul, ← mul_assoc]
      exact add_le_add (mul_le_mul htime
        (Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (neg_le_neg hqp))
        (Real.rpow_nonneg (ang_pos _).le _) hb.le) le_rfl
  have hfd : fluxNorm3D (d t) ≤ fluxNorm3D U + fluxNorm3D g := by
    apply c_flux_dom hmU
    filter_upwards with z
    rw [abs_of_nonneg (hU z), abs_of_nonneg (hng z)]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  apply (hfd.trans (add_le_add hfU hfg)).trans
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

private lemma v_late_attenuation (hZ4 : ZhuGainLossZ4)
    {p a t c : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : v_IsMild3DSol p f)
    (hν : ∀ s ≥ a, ∀ᵐ x : Torus3 ∂volume, ∀ v, c ≤ nu (fun w => f s (x,w)) v) :
    ∀ᵐ z ∂volume, |v_attenuate f t z| ≤ Real.exp (-c * (t-a)) := by
  have ht := ha.trans hat
  have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 |
      c ≤ nuAt f (z.1, v_shift3D z.1 z.2)} :=
    measurableSet_le measurable_const
      ((meas_nuAt hf.meas).comp (measurable_fst.prodMk v_core_shift3D_meas))
  have hline : ∀ᵐ w : Torus3 × Vec3 ∂volume, ∀ᵐ s ∂volume.restrict (Icc a t),
      c ≤ nuAt f (s, v_shift3D s w) := by
    apply (Measure.ae_ae_comm hset).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply (v_c_shift_mp s).quasiMeasurePreserving.ae
      (p := fun z => c ≤ nuAt f (s,z))
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Vec3))).ae
      (hν s hs.1)] with z hz
    exact hz z.2
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hline,
    (v_c_shift_mp (-t)).quasiMeasurePreserving.ae
      (v_path_integrability hZ4 hp ht (v_c_global_on hf ht))] with z hz hi
  let g := fun s => nuAt f (s, v_shift3D s (v_shift3D (-t) z))
  have hint : IntegrableOn g (Icc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi.1
  have hsub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc ha le_rfl
  have hn : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s hs.1 _)
  unfold v_attenuate
  rw [abs_of_pos (Real.exp_pos _),neg_mul]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    c * (t-a) = ∫ _s in Icc a t, c := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hat), smul_eq_mul, mul_comm]
    _ ≤ ∫ s in Icc a t, g s :=
      setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) hz
    _ ≤ ∫ s in Icc (0:ℝ) t, g s := setIntegral_mono_set hint hn (Eventually.of_forall hsub)

lemma v_late_comparison (hZ4 : ZhuGainLossZ4)
    {p m θ A : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hfam : ∀ s : Stretch, @v_IsMild3DSol s p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0))
    (hA : 0 ≤ A) (hf0 : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ [sv : Stretch], ∀ t ≥ a, ∀ h : Torus3 × Vec3 → ℝ,
      (∀ z, 0 ≤ h z) → weightedSupENN3D p h ≤ ENNReal.ofReal A →
      weightedSupENN3D p (fun z => v_comparison f h t z - f t z) ≤ ENNReal.ofReal δ ∧
      weightedSupENN3D p (fun z => v_comparison f h t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal δ := by
  have hf := hfam speed
  obtain ⟨ρ,c,hρ,hc,hν⟩ := decay_frequency hp u hm hθ
  have hd := half_pos hδ
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (hconv.eventually (gt_mem_nhds (lt_min hρ hd))))
  have ha0 := (ha a le_rfl).1
  have hlo : ∀ s ≥ a, weightedSupENN3D p (fun z => f s z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (min ρ (δ/2)) := by
    intro s hs
    have hst := (ha s hs).1
    exact c_sup_le (c_diff_finite (by linarith) hm hθ
      (v_c_finite (v_c_global_on hf hst) ⟨hst,le_rfl⟩)) (ha s hs).2.le
  have hfreq := fun s (hs : a ≤ s) => hν (f s) (c_slice_meas hf.meas s)
    (hf.nonneg s (ha s hs).1)
    ((hlo s hs).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨T,hT,hsmall⟩ := c_exp_small (add_nonneg hA hA) hc hd
  refine ⟨a + T, by positivity, ?_⟩
  intro sv t ht h hn hb
  have hf := hfam sv
  have hat : a ≤ t := by linarith
  have ht0 := ha0.trans hat
  have hdiff : weightedSupENN3D p (fun z => v_comparison f h t z - f t z) ≤
      ENNReal.ofReal (δ/2) := by
    rw [← c_sup_congr (v_comparison_difference hZ4 hp ht0 (v_c_global_on hf ht0) hn t ⟨ht0,le_rfl⟩)]
    apply c_bound_of_ae
    have hi := c_ae_bound (add_nonneg hA hA) (c_sub_bound hA hA hb hf0)
    filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hi,
      v_late_attenuation hZ4 hp ha0 hat hf hfreq] with z hz hz'
    unfold v_perturbation
    rw [abs_mul, mul_comm |v_attenuate f t z|, ← mul_assoc]
    exact (mul_le_mul hz hz' (abs_nonneg _) (add_nonneg hA hA)).trans
      (hsmall (t-a) (by linarith)).le
  refine ⟨hdiff.trans (ENNReal.ofReal_le_ofReal (half_le_self hδ.le)), ?_⟩
  have hfm := (hlo t hat).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  simpa only [add_halves] using c_triangle hd.le hd.le hdiff hfm

lemma v_late_stage (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p q m θ A ε c ρ b : ℝ} {u : Vec3} (hp : 6 < p) (hq : 5 < q) (hqp : q < p-1)
    (hm : 0 < m) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hε : 0 < ε) (hc : 0 < c) (hρ : 0 < ρ) (hb : 0 < b)
    (hν : ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN3D p (fun z => g z - maxwellian m u θ z.2) ≤ ENNReal.ofReal ρ →
      ∀ᵐ x : Torus3 ∂volume, ∀ v : Vec3, c ≤ nu (fun w => g (x, w)) v)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hfam : ∀ s : Stretch, @v_IsMild3DSol s p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0))
    (hfA : ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    {h : ℕ → Torus3 × Vec3 → ℝ}
    (hmh : ∀ n, Measurable (h n)) (hnh : ∀ n z, 0 ≤ h n z)
    (hbh : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A) :
    ∃ a : ℝ, 0 < a ∧ ∀ [sv : Stretch],
    let k := fun n => v_comparison f (h n)
    ∀ n, ∀ t ≥ a,
      fluxNorm3D (fun z => k n t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal ε ∧
      ∀ᵐ z ∂volume, c ≤ nuAt (k n) (t,z) ∧
        |residual (k n) f (t,z)| ≤ c * (b * ang z.2 ^ (-q)) := by
  have hW := add_nonneg hA (add_nonneg hA hA)
  obtain ⟨K,hK,hflux⟩ := c_flux_constant hp
  obtain ⟨δ,hδ,hres⟩ := late_residual hZ4 hZ5 hp hq hqp hW (mul_pos hc hb)
  let d := min ρ (min (ε/K) (δ/K))
  have hd : 0 < d := lt_min hρ (lt_min (div_pos hε hK) (div_pos hδ hK))
  obtain ⟨a,ha,hclose⟩ := v_late_comparison hZ4 hp hm hθ hfam hconv hA (hfA 0 le_rfl) hd
  refine ⟨a,ha,?_⟩
  intro sv k n t ht
  have hf := hfam sv
  have ht0 := ha.le.trans ht
  obtain ⟨h1,h2⟩ := hclose t ht (h n) (hnh n) (hbh n)
  have hε' : K*d ≤ ε := (le_div_iff₀' hK).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ' : K*d ≤ δ := (le_div_iff₀' hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(hflux d hd.le _ h2).trans (ENNReal.ofReal_le_ofReal hε'),?_⟩
  have hkm : Measurable (Function.uncurry (k n)) := v_meas_comparison hf.meas (hmh n)
  have hkn : ∀ z, 0 ≤ k n t z := fun z => le_max_left _ _
  have hkb := v_comparison_bound (v_c_global_on hf ht0) ⟨ht0,le_rfl⟩ hA (hbh n)
    (fun s hs => hfA s hs.1)
  have hfb := (hfA t ht0).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (add_nonneg hA hA)))
  have hνt := hν (k n t) (c_slice_meas hkm t) hkn
    (h2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hrt := hres (k n) f t hkm hf.meas hkn (hf.nonneg t ht0) hkb hfb
    ((hflux d hd.le _ h1).trans (ENNReal.ofReal_le_ofReal hδ'))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Vec3))).ae hνt,
    hrt] with z hz hr
  exact ⟨hz z.2, by rw [← mul_assoc]; exact hr⟩

end BoltzmannRelaxation.PartII
