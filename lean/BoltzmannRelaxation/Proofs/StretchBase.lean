-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

lemma multiplier_ge (i : Fin 3) : 1 ≤ multiplier i := by
  unfold multiplier
  split
  · exact le_rfl
  · exact speed.ge

set_option maxHeartbeats 1200000

private lemma v_core_shift3D_meas :
    Measurable (fun z : ℝ × Torus3 × Vec3 => v_shift3D z.1 z.2) := by
  have hc : Continuous (fun r : ℝ => (r : Torus1)) := by
    exact continuous_quotient_mk'
  have hm := hc.measurable
  unfold v_shift3D
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i |>.comp measurable_snd.fst).add
      (hm.comp (by fun_prop))
  · exact measurable_snd.snd

private lemma v_core_shift3D_mp (t : ℝ) :
    MeasurePreserving (v_shift3D t) volume volume := by
  have hm : Measurable (v_shift3D t) :=
    v_core_shift3D_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (volume.prod volume) (v_shift3D t ⁻¹' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  let a : Torus3 := fun i => ((t * (multiplier i * v i) : ℝ) : Torus1)
  have hslice : MeasurableSet ((fun x : Torus3 => (x, v)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure Torus3) a).measure_preimage
    hslice.nullMeasurableSet

private lemma v_core_shift_integral3D (f : Torus3 × Vec3 → ℝ)
    (hf : Measurable f) (t : ℝ) :
    (∫ xv : Torus3 × Vec3, f (v_shift3D t xv)) = ∫ xv, f xv := by
  have h := integral_map (v_core_shift3D_mp t).measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := volume.map (v_shift3D t)))
  rw [(v_core_shift3D_mp t).map_eq] at h
  exact h.symm

private lemma v_core_stab_integrate
    (Y Z : ℝ × Torus3 × Vec3 → ℝ) (E : Vec3 → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hE : Measurable E) (hiE : Integrable E)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      |Y (s, xv)| ≤ E xv.2 ∧ |Z (s, xv)| ≤ E xv.2)
    (hvel : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x : Torus3 ∂volume,
      (∫ v : Vec3, Z (s, (x, v))) ≤ L * ∫ v : Vec3, Y (s, (x, v)))
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      Y (t, v_shift3D t xv) ≤ Y (0, xv) +
        ∫ s in (0 : ℝ)..t, Z (s, v_shift3D s xv)) :
    let F := fun t => ∫ xv : Torus3 × Vec3, Y (t, xv)
    (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, F t ≤ B) ∧
    (∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => L * F s) volume 0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, F t ≤ F 0 + ∫ s in (0 : ℝ)..t, L * F s) := by
  let F := fun t => ∫ xv : Torus3 × Vec3, Y (t, xv)
  let G := fun t => ∫ xv : Torus3 × Vec3, Z (t, xv)
  let B := ∫ xv : Torus3 × Vec3, E xv.2
  have hEi : Integrable (fun xv : Torus3 × Vec3 => E xv.2) :=
    hiE.comp_snd volume
  have hFm : Measurable F := core_meas_integral (fun s xv => Y (s, xv)) hY
  have hGm : Measurable G := core_meas_integral (fun s xv => Z (s, xv)) hZ
  have hYm : ∀ s : ℝ, Measurable (fun xv : Torus3 × Vec3 => Y (s, xv)) :=
    fun s => hY.comp (measurable_const.prodMk measurable_id)
  have hZm : ∀ s : ℝ, Measurable (fun xv : Torus3 × Vec3 => Z (s, xv)) :=
    fun s => hZ.comp (measurable_const.prodMk measurable_id)
  have hYi : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus3 × Vec3 => Y (s, xv)) := by
    intro s hs
    apply hEi.mono' (hYm s).aestronglyMeasurable
    filter_upwards [hb s hs] with xv hx
    rw [Real.norm_eq_abs]
    exact hx.1
  have hZi : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus3 × Vec3 => Z (s, xv)) := by
    intro s hs
    apply hEi.mono' (hZm s).aestronglyMeasurable
    filter_upwards [hb s hs] with xv hx
    rw [Real.norm_eq_abs]
    exact hx.2
  have hFb : ∀ s ∈ Icc (0 : ℝ) T, |F s| ≤ B := by
    intro s hs
    unfold F B
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae (hYi s hs).abs hEi
    filter_upwards [hb s hs] with xv hx
    exact hx.1
  have hGb : ∀ s ∈ Icc (0 : ℝ) T, |G s| ≤ B := by
    intro s hs
    unfold G B
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae (hZi s hs).abs hEi
    filter_upwards [hb s hs] with xv hx
    exact hx.2
  have hFi : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => L * F s) volume 0 t := by
    intro t ht
    apply core_time_int (F := fun s => L * F s) (K := L * B) (T := T)
      (measurable_const.mul hFm) _ le_rfl ht.1 ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (hFb s ⟨hs.1.le, hs.2⟩) hL
  have hGi : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable G volume 0 t := by
    intro t ht
    apply core_time_int (K := B) (T := T) hGm _ le_rfl ht.1 ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hGb s ⟨hs.1.le, hs.2⟩
  have hGF : ∀ s ∈ Icc (0 : ℝ) T, G s ≤ L * F s := by
    intro s hs
    have hi : Integrable (fun xv : Torus3 × Vec3 => Y (s, xv))
        (volume.prod volume) := hYi s hs
    have hj : Integrable (fun xv : Torus3 × Vec3 => Z (s, xv))
        (volume.prod volume) := hZi s hs
    change (∫ xv, Z (s, xv) ∂(volume.prod volume)) ≤
      L * ∫ xv, Y (s, xv) ∂(volume.prod volume)
    rw [integral_prod _ hj, integral_prod _ hi, ← integral_const_mul]
    have hi' : Integrable (fun x : Torus3 => ∫ v : Vec3, Y (s, (x, v))) := by
      first | exact hi.integral_prod_left | exact hi.integral_prod_right
    have hj' : Integrable (fun x : Torus3 => ∫ v : Vec3, Z (s, (x, v))) := by
      first | exact hj.integral_prod_left | exact hj.integral_prod_right
    exact integral_mono_ae hj' (hi'.const_mul L) (hvel s hs)
  refine ⟨⟨B, fun s hs => (le_abs_self _).trans (hFb s hs)⟩, hFi, ?_⟩
  intro t ht
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) t)
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let H := fun z : ℝ × Torus3 × Vec3 => Z (z.1, v_shift3D z.1 z.2)
  have hHm : Measurable H :=
    hZ.comp (measurable_fst.prodMk v_core_shift3D_meas)
  have hHi : Integrable H (μ.prod volume) := by
    apply (hEi.comp_snd μ).mono' hHm.aestronglyMeasurable
    have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 | ‖H z‖ ≤ E z.2.2} :=
      measurableSet_le hHm.norm (hE.comp measurable_snd.snd)
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hx := (v_core_shift3D_mp s).quasiMeasurePreserving.ae (hb s hs')
    filter_upwards [hx] with xv hxv
    rw [Real.norm_eq_abs]
    exact hxv.2
  have hiH : Integrable (fun xv : Torus3 × Vec3 => ∫ s, H (s, xv) ∂μ) := by
    first | exact hHi.integral_prod_left | exact hHi.integral_prod_right
  have hH : (∫ xv : Torus3 × Vec3, ∫ s, H (s, xv) ∂μ) =
      ∫ s in (0 : ℝ)..t, G s := by
    rw [← integral_prod_symm _ hHi, integral_prod _ hHi,
      intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards with s
    exact v_core_shift_integral3D _ (hZm s) s
  have hiY : Integrable (fun xv : Torus3 × Vec3 => Y (t, v_shift3D t xv)) := by
    apply hEi.mono' ((hYm t).comp (v_core_shift3D_mp t).measurable).aestronglyMeasurable
    have hx := (v_core_shift3D_mp t).quasiMeasurePreserving.ae (hb t ht)
    filter_upwards [hx] with xv hxv
    rw [Real.norm_eq_abs]
    exact hxv.1
  have hY0 := hYi 0 ⟨le_rfl, hT⟩
  have hpre : F t ≤ F 0 + ∫ s in (0 : ℝ)..t, G s := by
    unfold F
    rw [← v_core_shift_integral3D _ (hYm t) t, ← hH, ← integral_add hY0 hiH]
    apply integral_mono_ae hiY (hY0.add hiH)
    filter_upwards [hpath t ht] with xv hx
    rw [intervalIntegral.integral_of_le ht.1] at hx
    exact hx
  apply hpre.trans
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on ht.1 (hGi t ht) (hFi t ht)
  intro s hs
  exact hGF s ⟨hs.1, hs.2.trans ht.2⟩

private lemma v_core_stability_integral
    (hZ4 : ZhuGainLossZ4)
    (q : ℝ) (hq : 6 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ (T P : ℝ), 0 ≤ T → 0 ≤ P →
        ∀ (h k : ℝ → Torus3 × Vec3 → ℝ),
          Measurable (Function.uncurry h) → Measurable (Function.uncurry k) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv ∧ 0 ≤ k t xv) →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D q (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D q (k t) ≤ ENNReal.ofReal P) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (v_shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2 ∧
            k t (v_shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => k s ((v_shift3D s xv).1, u)) xv.2) →
          (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, core_distance3D h k t ≤ B) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            IntervalIntegrable (fun s => Cq * P * core_distance3D h k s) volume 0 t) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            core_distance3D h k t ≤ core_distance3D h k 0 +
              ∫ s in (0 : ℝ)..t, Cq * P * core_distance3D h k s) := by
  obtain ⟨Cq, hCq, hvel⟩ := core_stab_velocity q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb hm
  obtain ⟨K, hK, hsingle⟩ := core_stab_single hZ4 hq hP
  let d := fun z : ℝ × Torus3 × Vec3 => h z.1 z.2 - k z.1 z.2
  let D := fun z => core_stab_Q h z - core_stab_Q k z
  let r := fun z => (core_stab_nu h z + core_stab_nu k z) / 2
  let Y := fun z : ℝ × Torus3 × Vec3 => ang z.2.2 ^ 2 * |d z|
  let Z := fun z : ℝ × Torus3 × Vec3 =>
    ang z.2.2 ^ 2 * core_stab_inc (d z) (D z) (r z)
  let E := fun v : Vec3 => (2 * K) * ang v ^ (3 - q)
  have ha := core_ang_meas
  have hd : Measurable d := hh.sub hk
  have hQh := core_stab_Q_meas hh
  have hQk := core_stab_Q_meas hk
  have hnh := core_stab_nu_meas hh
  have hnk := core_stab_nu_meas hk
  have hD : Measurable D := hQh.sub hQk
  have hr : Measurable r := by unfold r; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have hZ : Measurable Z := by unfold Z core_stab_inc; fun_prop
  have hE : Measurable E := by unfold E; fun_prop
  have hiE : Integrable E := (core_int_stability_weight hq).const_mul (2 * K)
  have hslices : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x : Torus3 ∂volume,
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |h s (x, v)| ≤ P) ∧
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |k s (x, v)| ≤ P) := by
    intro s hs
    have hh' : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ q * |h s xv| ≤ P :=
      core_ofReal_bound hP (hb s hs).1
    have hk' : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ q * |k s xv| ≤ P :=
      core_ofReal_bound hP (hb s hs).2
    exact (Measure.ae_ae_of_ae_prod hh').and (Measure.ae_ae_of_ae_prod hk')
  have hsm : ∀ s : ℝ, ∀ x : Torus3,
      Measurable (fun v : Vec3 => h s (x, v)) ∧
      Measurable (fun v : Vec3 => k s (x, v)) := by
    intro s x
    exact ⟨hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
      hk.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))⟩
  let Good := fun z : ℝ × Torus3 × Vec3 =>
    |Y z| ≤ E z.2.2 ∧ |Z z| ≤ E z.2.2 ∧
    |core_stab_Q h z| ≤ K ∧ |core_stab_Q k z| ≤ K ∧
    0 ≤ r z ∧ r z ≤ K * ang z.2.2
  have hGood : MeasurableSet {z | Good z} := by
    unfold Good
    simp only [setOf_and, ← Real.norm_eq_abs]
    refine MeasurableSet.inter (measurableSet_le hY.norm (hE.comp measurable_snd.snd)) ?_
    refine MeasurableSet.inter (measurableSet_le hZ.norm (hE.comp measurable_snd.snd)) ?_
    refine MeasurableSet.inter (measurableSet_le hQh.norm measurable_const) ?_
    refine MeasurableSet.inter (measurableSet_le hQk.norm measurable_const) ?_
    exact (measurableSet_le measurable_const hr).inter
      (measurableSet_le hr (measurable_const.mul (ha.comp measurable_snd.snd)))
  have hgood : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume, Good (s, xv) := by
    intro s hs
    have hset : MeasurableSet {xv : Torus3 × Vec3 | Good (s, xv)} :=
      (measurable_const.prodMk measurable_id) hGood
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hslices s hs] with x hx
    let f := fun v : Vec3 => h s (x, v)
    let g := fun v : Vec3 => k s (x, v)
    have hf := hsingle f (hsm s x).1 (fun v => (hn s hs (x, v)).1) hx.1
    have hg := hsingle g (hsm s x).2 (fun v => (hn s hs (x, v)).2) hx.2
    filter_upwards [hf, hg] with v hv hw
    let z := (s, x, v)
    have hr0 : 0 ≤ r z := div_nonneg (add_nonneg hv.1 hw.1) (by norm_num)
    have hr1 : r z ≤ K * ang v := by
      change (nu f v + nu g v) / 2 ≤ K * ang v
      linarith only [hv.2.1, hw.2.1]
    have hsmall : ∀ a : ℝ, ang v ^ 2 * |a| ≤ K * ang v ^ (3 - q) → |a| ≤ K := by
      intro a ha'
      have hpow : ang v ^ (3 - q) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v)
          (show 3 - q ≤ (0 : ℝ) by linarith)
      have hsq : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
      exact (le_mul_of_one_le_left (abs_nonneg a) hsq).trans
        (ha'.trans (mul_le_of_le_one_right hK hpow))
    have hdiff : ∀ a b : ℝ,
        ang v ^ 2 * |a| ≤ K * ang v ^ (3 - q) →
        ang v ^ 2 * |b| ≤ K * ang v ^ (3 - q) →
        ang v ^ 2 * |a - b| ≤ E v := by
      intro a b ha' hb'
      apply (mul_le_mul_of_nonneg_left (abs_sub a b) (sq_nonneg (ang v))).trans
      rw [mul_add]
      unfold E
      linarith only [ha', hb']
    refine ⟨?_, ?_, hsmall _ hv.2.2.1, hsmall _ hw.2.2.1, hr0, hr1⟩
    · change |ang v ^ 2 * (|f v - g v|)| ≤ E v
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      exact hdiff _ _ hv.2.2.2 hw.2.2.2
    · change |ang v ^ 2 * core_stab_inc (d z) (D z) (r z)| ≤ E v
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (core_stab_inc_abs _ _ _ hr0)
        (sq_nonneg (ang v))).trans
      exact hdiff _ _ hv.2.2.1 hw.2.2.1
  apply v_core_stab_integrate Y Z E hY hZ hE hiE hT (mul_nonneg hCq.le hP)
  · intro s hs
    filter_upwards [hgood s hs] with xv hx
    exact ⟨hx.1, hx.2.1⟩
  · intro s hs
    filter_upwards [hslices s hs] with x hx
    exact hvel P hP _ _ (hsm s x).1 (hsm s x).2
      (fun v => (hn s hs (x, v)).1) (fun v => (hn s hs (x, v)).2) hx.1 hx.2
  · intro t ht
    have htime : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        ∀ᵐ xv : Torus3 × Vec3 ∂volume, Good (s, v_shift3D s xv) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (v_core_shift3D_mp s).quasiMeasurePreserving.ae
        (hgood s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hset : MeasurableSet
        {z : ℝ × Torus3 × Vec3 | Good (z.1, v_shift3D z.1 z.2)} :=
      (measurable_fst.prodMk v_core_shift3D_meas) hGood
    have hpaths : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
        ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), Good (s, v_shift3D s xv) :=
      (Measure.ae_ae_comm hset).mp htime
    filter_upwards [hm, hpaths] with xv he hx
    let A := fun s : ℝ => (s, v_shift3D s xv)
    have hA : Measurable A :=
      measurable_id.prodMk (v_core_shift3D_meas.comp
        (measurable_id.prodMk measurable_const))
    let y := fun s => d (A s)
    let U := fun s => core_stab_Q h (A s)
    let V := fun s => core_stab_Q k (A s)
    let R := fun s => r (A s)
    have hU : Measurable U := hQh.comp hA
    have hV : Measurable V := hQk.comp hA
    have hUb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |U s| ≤ K := by
      filter_upwards [hx] with s hs
      exact hs.2.2.1
    have hVb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |V s| ≤ K := by
      filter_upwards [hx] with s hs
      exact hs.2.2.2.1
    have hb' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        |U s - V s| ≤ 2 * K ∧ 0 ≤ R s ∧ R s ≤ K * ang xv.2 := by
      filter_upwards [hx, hUb, hVb] with s hs hu hv
      refine ⟨(abs_sub _ _).trans ?_, hs.2.2.2.2⟩
      linarith
    have he' : ∀ b ∈ Icc (0 : ℝ) t,
        y b = d (0, xv) + ∫ s in (0 : ℝ)..b, U s - V s := by
      intro b hb''
      have hi := core_time_int hU hUb le_rfl hb''.1 hb''.2
      have hj := core_time_int hV hVb le_rfl hb''.1 hb''.2
      rw [intervalIntegral.integral_sub hi hj]
      obtain ⟨heh, hek⟩ := he b ⟨hb''.1, hb''.2.trans ht.2⟩
      change h b (v_shift3D b xv) = h 0 xv + ∫ s in (0 : ℝ)..b, U s at heh
      change k b (v_shift3D b xv) = k 0 xv + ∫ s in (0 : ℝ)..b, V s at hek
      change h b (v_shift3D b xv) - k b (v_shift3D b xv) =
        h 0 xv - k 0 xv + _
      linarith only [heh, hek]
    have hpath := core_stab_path y (fun s => U s - V s) R (d (0, xv))
      ht.1 (show 0 ≤ 2 * K by positivity)
      (mul_nonneg hK (ang_pos xv.2).le) (hd.comp hA) (hU.sub hV) (hr.comp hA)
      hb' he'
    change ang xv.2 ^ 2 * |y t| ≤ ang xv.2 ^ 2 * |d (0, xv)| +
      ∫ s in (0 : ℝ)..t,
        ang xv.2 ^ 2 * core_stab_inc (y s) (U s - V s) (R s)
    rw [intervalIntegral.integral_const_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpath (sq_nonneg _)

theorem v_lem_L1stab
    (hZ4 : ZhuGainLossZ4)
    (q : ℝ) (hq : 6 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ (T P : ℝ), 0 ≤ T → 0 ≤ P →
        ∀ (h k : ℝ → Torus3 × Vec3 → ℝ),
          Measurable (Function.uncurry h) → Measurable (Function.uncurry k) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv ∧ 0 ≤ k t xv) →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D q (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D q (k t) ≤ ENNReal.ofReal P) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (v_shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2 ∧
            k t (v_shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => k s ((v_shift3D s xv).1, u)) xv.2) →
          ∀ t ∈ Icc (0 : ℝ) T,
            (∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h t xv - k t xv|) ≤
              Real.exp (Cq * P * t) *
                (∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h 0 xv - k 0 xv|) := by
  obtain ⟨Cq, hCq, hstep⟩ := v_core_stability_integral hZ4 q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb hm
  obtain ⟨hbd, hi, hs⟩ := hstep T P hT hP h k hh hk hn hb hm
  exact core_gronwall (core_distance3D h k) T (Cq * P) hT
    (mul_nonneg hCq.le hP) (fun t _ => core_distance3D_nonneg h k t) hbd hi hs

private lemma v_c_finite {p T : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : v_IsMild3DSolOn p T h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    weightedSupENN3D p (h t) ≠ ⊤ := by
  obtain ⟨M, _, hM⟩ := hh.bounded
  exact ne_of_lt (lt_of_le_of_lt (hM t ht) ENNReal.ofReal_lt_top)

private lemma v_c_restrict {p T S : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : v_IsMild3DSolOn p T h) (hST : S ≤ T) :
    v_IsMild3DSolOn p S h := by
  have hi : Icc (0 : ℝ) S ⊆ Icc 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans hST⟩
  refine ⟨hh.meas, fun t ht => hh.nonneg t (hi ht), ?_, ?_⟩
  · obtain ⟨M, hM, hb⟩ := hh.bounded
    exact ⟨M, hM, fun t ht => hb t (hi ht)⟩
  · filter_upwards [hh.mild_eq] with z hz
    exact fun t ht => hz t (hi ht)

private lemma v_c_global_on {p T : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : v_IsMild3DSol p h) (hT : 0 ≤ T) :
    v_IsMild3DSolOn p T h := by
  refine ⟨hh.meas, fun t ht => hh.nonneg t ht.1, hh.bounded_on_Icc T hT, ?_⟩
  filter_upwards [hh.mild_eq] with z hz
  exact fun t ht => hz t ht.1

private lemma v_c_local_unique (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {h k : ℝ → CPhase → ℝ}
    (hh : v_IsMild3DSolOn p T h) (hk : v_IsMild3DSolOn p T k)
    (he : h 0 = k 0) :
    ∀ t ∈ Icc (0 : ℝ) T, h t =ᵐ[volume] k t := by
  obtain ⟨A, hA, ha⟩ := hh.bounded
  obtain ⟨B, hB, hb⟩ := hk.bounded
  obtain ⟨C, _, hC⟩ := v_lem_L1stab hZ4 p hp
  have hP : 0 ≤ A + B := add_nonneg hA hB
  have hs := hC T (A + B) hT hP h k hh.meas hk.meas
    (fun t ht z => ⟨hh.nonneg t ht z, hk.nonneg t ht z⟩)
    (fun t ht => ⟨(ha t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hb t ht).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩)
    (by
      filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
      exact fun t ht => ⟨(hz t ht).2, (hz' t ht).2⟩)
  intro t ht
  have hs' := hs t ht
  rw [he] at hs'
  simp only [sub_self, abs_zero, mul_zero, integral_zero] at hs'
  have hi := c_weight_integrable hp hP
    ((c_slice_meas hh.meas t).sub (c_slice_meas hk.meas t))
    (c_sub_bound hA hB (ha t ht) (hb t ht))
  have hn : ∀ᵐ z : CPhase ∂volume, 0 ≤ ang z.2 ^ 2 * |h t z - k t z| :=
    ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hs' (integral_nonneg_of_ae hn))
  filter_upwards [hz] with z hz'
  have hv : 0 < ang z.2 ^ 2 := pow_pos (ang_pos _) _
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp hz').resolve_left hv.ne'))

private lemma v_c_shift_cont :
    Continuous (fun z : ℝ × CPhase => v_shift3D z.1 z.2) := by
  unfold v_shift3D
  fun_prop

private lemma v_c_shift_add (a b : ℝ) (z : CPhase) :
    v_shift3D b (v_shift3D a z) = v_shift3D (a + b) z := by
  apply Prod.ext
  · funext i
    simp [v_shift3D, add_mul, add_assoc]
  · rfl

private lemma v_c_shift_zero (z : CPhase) : v_shift3D 0 z = z := by
  apply Prod.ext
  · funext i
    simp [v_shift3D]
  · rfl

private lemma v_c_shift_sub (a t : ℝ) (z : CPhase) :
    v_shift3D (t - a) (v_shift3D a z) = v_shift3D t z := by
  rw [v_c_shift_add, show a + (t - a) = t by ring]

private lemma v_c_shift_mp (a : ℝ) :
    MeasurePreserving (v_shift3D a) (volume : Measure CPhase) volume := by
  have hm : Measurable (v_shift3D a) :=
    v_c_shift_cont.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change ((volume : Measure Torus3).prod (volume : Measure Vec3))
      (v_shift3D a ⁻¹' S) =
    ((volume : Measure Torus3).prod (volume : Measure Vec3)) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  let w : Torus3 := fun i => ((a * (multiplier i * v i) : ℝ) : Torus1)
  let U : Set Torus3 := (fun x : Torus3 => (x, v)) ⁻¹' S
  have hU : MeasurableSet U :=
    (measurable_id.prodMk measurable_const) hS
  have hmp : MeasurePreserving (fun x : Torus3 => x + w) volume volume :=
    measurePreserving_add_right volume w
  change volume ((fun x : Torus3 => x + w) ⁻¹' U) = volume U
  rw [← Measure.map_apply hmp.measurable hU, hmp.map_eq]

private lemma v_c_good_lines {p a b M : ℝ} {h : ℝ → CPhase → ℝ}
    (hm : Measurable (Function.uncurry h))
    (hb : ∀ s ∈ Icc a b, weightedSupENN3D p (h s) ≤ ENNReal.ofReal M) :
    ∀ᵐ z : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc a b),
      weightedSupENNVel p (fun v => h s ((v_shift3D s z).1, v)) ≤ ENNReal.ofReal M ∧
      cMoment h s (v_shift3D s z).1 ≤ fluxNorm3D (h s) := by
  let G := {z : ℝ × Torus3 |
    weightedSupENNVel p (fun v => h z.1 (z.2, v)) ≤ ENNReal.ofReal M ∧
    cMoment h z.1 z.2 ≤ fluxNorm3D (h z.1)}
  have hG : MeasurableSet G :=
    (measurableSet_le (c_vel_meas hm p) measurable_const).inter
      (measurableSet_le (c_moment_meas hm) ((c_flux_meas hm).comp measurable_fst))
  have hgood : ∀ s ∈ Icc a b, ∀ᵐ x : Torus3 ∂volume, (s, x) ∈ G := by
    intro s hs
    have hd := c_ae_sup
      (fun z : CPhase => ENNReal.ofReal (ang z.2 ^ p * |h s z|))
      ((volume : Measure Torus3).prod (volume : Measure Vec3))
    filter_upwards [Measure.ae_ae_of_ae_prod hd,
      c_ae_sup (cMoment h s) volume] with x hx hx'
    refine ⟨?_, hx'⟩
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hx] with v hv
    exact hv.trans (hb s hs)
  let S := {z : CPhase × ℝ | (z.2, (v_shift3D z.2 z.1).1) ∈ G}
  have hS : MeasurableSet S := by
    have hf : Measurable (fun z : CPhase × ℝ => (z.2, (v_shift3D z.2 z.1).1)) :=
      measurable_snd.prodMk
        ((v_c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)).fst)
    exact hf hG
  have hall : ∀ᵐ z ∂(volume : Measure CPhase).prod (volume.restrict (Icc a b)),
      z ∈ S := by
    apply c_sections hS
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hx : ∀ᵐ z : CPhase ∂volume, (s, z.1) ∈ G := by
      let U := {z : CPhase | (s, z.1) ∈ G}
      have hU : MeasurableSet U :=
        (measurable_const.prodMk measurable_fst) hG
      have hu : ∀ᵐ z ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
          z ∈ U :=
        c_sections hU (ae_of_all _ fun _ => hgood s hs)
      exact hu
    exact (v_c_shift_mp s).quasiMeasurePreserving.ae hx
  exact Measure.ae_ae_of_ae_prod hall

end BoltzmannRelaxation.PartII
