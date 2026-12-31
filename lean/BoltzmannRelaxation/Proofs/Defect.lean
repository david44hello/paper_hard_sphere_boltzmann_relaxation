-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/- Section 8, fact (d). Keep the gain and loss cancellation from Lemma 4.1
   in the velocity integral. Only the path inequality incurs a new cost. -/

private lemma defect_gronwall
    (F : ℝ → ℝ) (T K D : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t)
    (hb : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, F t ≤ B)
    (hi : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => K * F s) volume 0 t)
    (hs : ∀ t ∈ Icc (0 : ℝ) T,
      F t ≤ D + ∫ s in (0 : ℝ)..t, K * F s) :
    ∀ t ∈ Icc (0 : ℝ) T, F t ≤ Real.exp (K * t) * D := by
  let G := fun s : ℝ => F s / Real.exp (K * s)
  let S := G '' Icc (0 : ℝ) T
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hne : S.Nonempty := ⟨G 0, 0, h0, rfl⟩
  obtain ⟨B, hB⟩ := hb
  have hbd : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs', rfl⟩
    have hge : 1 ≤ Real.exp (K * s) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hK hs'.1)
    exact (div_le_self (hn s hs') hge).trans (hB s hs')
  let A := sSup S
  have hG : ∀ s ∈ Icc (0 : ℝ) T, G s ≤ A := by
    intro s hs'
    exact le_csSup hbd ⟨s, hs', rfl⟩
  have hF : ∀ s ∈ Icc (0 : ℝ) T, F s ≤ A * Real.exp (K * s) := by
    intro s hs'
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hG s hs')
  have haux : ∀ t ∈ Icc (0 : ℝ) T,
      F t ≤ D + (A * Real.exp (K * t) - A) := by
    intro t ht
    have hd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => A * Real.exp (K * s))
        (K * (A * Real.exp (K * x))) x := by
      intro x
      have hd' := (((hasDerivAt_id' x).const_mul K).exp).const_mul A
      convert hd' using 1 <;> ring
    have hc : Continuous (fun s : ℝ => K * (A * Real.exp (K * s))) := by
      fun_prop
    have hj := hc.intervalIntegrable (μ := volume) 0 t
    have he : (∫ s in (0 : ℝ)..t, K * (A * Real.exp (K * s))) =
        A * Real.exp (K * t) - A := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hj]
      simp
    apply (hs t ht).trans
    apply add_le_add_right
    rw [← he]
    apply intervalIntegral.integral_mono_on ht.1 (hi t ht) hj
    intro s hs'
    exact mul_le_mul_of_nonneg_left
      (hF s ⟨hs'.1, hs'.2.trans ht.2⟩) hK
  have hA : A ≤ D := by
    by_contra! hlt
    let δ := (A - D) / Real.exp (K * T)
    have hd : 0 < δ := div_pos (sub_pos.mpr hlt) (Real.exp_pos _)
    have hb' : A ≤ A - δ := by
      apply csSup_le hne
      rintro _ ⟨s, hs', rfl⟩
      apply (div_le_iff₀ (Real.exp_pos _)).2
      have hmono : Real.exp (K * s) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2 hK)
      have hδ : δ * Real.exp (K * s) ≤ A - D := by
        calc
          δ * Real.exp (K * s) ≤ δ * Real.exp (K * T) :=
            mul_le_mul_of_nonneg_left hmono hd.le
          _ = A - D := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      nlinarith [haux s hs']
    linarith
  intro t ht
  rw [mul_comm]
  exact (hF t ht).trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)

private lemma defect_integrate
    (Y Z : ℝ × Torus3 × Vec3 → ℝ) (E : Vec3 → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hE : Measurable E) (hiE : Integrable E)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      |Y (s, xv)| ≤ E xv.2 ∧ |Z (s, xv)| ≤ E xv.2)
    (hvel : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x : Torus3 ∂volume,
      (∫ v : Vec3, Z (s, (x, v))) ≤ L * ∫ v : Vec3, Y (s, (x, v)))
    (J : Torus3 × Vec3 → ℝ) (hiJ : Integrable J)
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      Y (t, shift3D t xv) ≤ Y (0, xv) + J xv +
        ∫ s in (0 : ℝ)..t, Z (s, shift3D s xv)) :
    let F := fun t => ∫ xv : Torus3 × Vec3, Y (t, xv)
    (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, F t ≤ B) ∧
    (∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => L * F s) volume 0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, F t ≤ F 0 + (∫ z, J z) + ∫ s in (0 : ℝ)..t, L * F s) := by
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
  let H := fun z : ℝ × Torus3 × Vec3 => Z (z.1, shift3D z.1 z.2)
  have hHm : Measurable H :=
    hZ.comp (measurable_fst.prodMk core_shift3D_meas)
  have hHi : Integrable H (μ.prod volume) := by
    apply (hEi.comp_snd μ).mono' hHm.aestronglyMeasurable
    have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 | ‖H z‖ ≤ E z.2.2} :=
      measurableSet_le hHm.norm (hE.comp measurable_snd.snd)
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hx := (core_shift3D_mp s).quasiMeasurePreserving.ae (hb s hs')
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
    exact core_shift_integral3D _ (hZm s) s
  have hiY : Integrable (fun xv : Torus3 × Vec3 => Y (t, shift3D t xv)) := by
    apply hEi.mono' ((hYm t).comp (core_shift3D_mp t).measurable).aestronglyMeasurable
    have hx := (core_shift3D_mp t).quasiMeasurePreserving.ae (hb t ht)
    filter_upwards [hx] with xv hxv
    rw [Real.norm_eq_abs]
    exact hxv.1
  have hY0 := hYi 0 ⟨le_rfl, hT⟩
  have hpre : F t ≤ F 0 + (∫ z, J z) + ∫ s in (0 : ℝ)..t, G s := by
    unfold F
    have hi0 : Integrable (fun xv : Torus3 × Vec3 => Y (0, xv) + J xv) volume :=
      hY0.add hiJ
    rw [← core_shift_integral3D _ (hYm t) t, ← hH, ← integral_add hY0 hiJ,
      ← integral_add hi0 hiH]
    apply integral_mono_ae hiY ((hY0.add hiJ).add hiH)
    filter_upwards [hpath t ht] with xv hx
    rw [intervalIntegral.integral_of_le ht.1] at hx
    exact hx
  apply hpre.trans
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on ht.1 (hGi t ht) (hFi t ht)
  intro s hs
  exact hGF s ⟨hs.1, hs.2.trans ht.2⟩

private lemma defect_integral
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
          ∀ (N : ℝ × Torus3 × Vec3 → ℝ) (J : Torus3 × Vec3 → ℝ) (B : ℝ),
          Measurable N → Integrable J → 0 ≤ B →
          (∀ᵐ z ∂volume,
            (∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), |N (s, shift3D s z)| ≤ B) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              ang z.2 ^ 2 * (∫ s in (0 : ℝ)..t, |N (s, shift3D s z)|) ≤ J z) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2 ∧
            k t (shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, (Q (fun u => k s ((shift3D s xv).1, u)) xv.2 - N (s, shift3D s xv))) →
          (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, core_distance3D h k t ≤ B) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            IntervalIntegrable (fun s => Cq * P * core_distance3D h k s) volume 0 t) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            core_distance3D h k t ≤ core_distance3D h k 0 + (∫ z, J z) +
              ∫ s in (0 : ℝ)..t, Cq * P * core_distance3D h k s) := by
  obtain ⟨Cq, hCq, hvel⟩ := core_stab_velocity q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb N J B hN hJ hB hcost hm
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
  refine defect_integrate Y Z E hY hZ hE hiE hT (mul_nonneg hCq.le hP) ?_ ?_ J hJ ?_
  · intro s hs
    filter_upwards [hgood s hs] with xv hx
    exact ⟨hx.1, hx.2.1⟩
  · intro s hs
    filter_upwards [hslices s hs] with x hx
    exact hvel P hP _ _ (hsm s x).1 (hsm s x).2
      (fun v => (hn s hs (x, v)).1) (fun v => (hn s hs (x, v)).2) hx.1 hx.2
  · intro t ht
    have htime : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        ∀ᵐ xv : Torus3 × Vec3 ∂volume, Good (s, shift3D s xv) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (core_shift3D_mp s).quasiMeasurePreserving.ae
        (hgood s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hset : MeasurableSet
        {z : ℝ × Torus3 × Vec3 | Good (z.1, shift3D z.1 z.2)} :=
      (measurable_fst.prodMk core_shift3D_meas) hGood
    have hpaths : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
        ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), Good (s, shift3D s xv) :=
      (Measure.ae_ae_comm hset).mp htime
    filter_upwards [hm, hpaths, hcost] with xv he hx hj
    let A := fun s : ℝ => (s, shift3D s xv)
    have hA : Measurable A :=
      measurable_id.prodMk (core_shift3D_meas.comp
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
    let L := fun s => N (A s)
    have hL : Measurable L := hN.comp hA
    have hLb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |L s| ≤ B :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hj.1
    have hb' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        |U s - V s + L s| ≤ 2 * K + B ∧ 0 ≤ R s ∧ R s ≤ K * ang xv.2 := by
      filter_upwards [hx, hUb, hVb, hLb] with s hs hu hv hl
      refine ⟨(abs_add_le _ _).trans (add_le_add ?_ hl), hs.2.2.2.2⟩
      exact (abs_sub _ _).trans (by linarith)
    have he' : ∀ b ∈ Icc (0 : ℝ) t,
        y b = d (0, xv) + ∫ s in (0 : ℝ)..b, U s - V s + L s := by
      intro b hb''
      have hi := core_time_int hU hUb le_rfl hb''.1 hb''.2
      have hj' := core_time_int hV hVb le_rfl hb''.1 hb''.2
      have hl := core_time_int hL hLb le_rfl hb''.1 hb''.2
      rw [intervalIntegral.integral_add (hi.sub hj') hl, intervalIntegral.integral_sub hi hj']
      obtain ⟨heh, hek⟩ := he b ⟨hb''.1, hb''.2.trans ht.2⟩
      change h b (shift3D b xv) = h 0 xv + ∫ s in (0 : ℝ)..b, U s at heh
      change k b (shift3D b xv) = k 0 xv + ∫ s in (0 : ℝ)..b, V s - L s at hek
      rw [intervalIntegral.integral_sub hj' hl] at hek
      change h b (shift3D b xv) - k b (shift3D b xv) =
        h 0 xv - k 0 xv + _
      linarith only [heh, hek]
    have hpath := core_stab_path y (fun s => U s - V s + L s) R (d (0, xv))
      ht.1 (show 0 ≤ 2 * K + B by positivity)
      (mul_nonneg hK (ang_pos xv.2).le) (hd.comp hA) ((hU.sub hV).add hL) (hr.comp hA)
      hb' he'
    let I := fun s => core_stab_inc (y s) (U s - V s) (R s)
    let I' := fun s => core_stab_inc (y s) (U s - V s + L s) (R s)
    have hy : Measurable y := hd.comp hA
    have hR : Measurable R := hr.comp hA
    have hi : Measurable I := by unfold I core_stab_inc; fun_prop
    have hi' : Measurable I' := by unfold I' core_stab_inc; fun_prop
    have hi₁ : IntervalIntegrable I volume 0 t := by
      apply core_time_int (K := 2*K) hi _ le_rfl ht.1 le_rfl
      filter_upwards [hb', hUb, hVb] with s hs hu hv
      exact (core_stab_inc_abs _ _ _ hs.2.1).trans ((abs_sub _ _).trans (by linarith))
    have hi₂ : IntervalIntegrable I' volume 0 t := by
      apply core_time_int (K := 2*K+B) hi' _ le_rfl ht.1 le_rfl
      filter_upwards [hb'] with s hs
      exact (core_stab_inc_abs _ _ _ hs.2.1).trans hs.1
    have hi₃ := (core_time_int hL hLb le_rfl ht.1 le_rfl).abs
    have hle : (∫ s in (0 : ℝ)..t, I' s) ≤
        (∫ s in (0 : ℝ)..t, I s) + ∫ s in (0 : ℝ)..t, |L s| := by
      rw [← intervalIntegral.integral_add hi₁ hi₃]
      apply intervalIntegral.integral_mono_on ht.1 hi₂ (hi₁.add hi₃)
      intro s _
      unfold I I' core_stab_inc
      rw [add_right_comm (U s - V s) (L s)]
      linarith only [abs_add_le (U s - V s + R s * y s) (L s)]
    change ang xv.2 ^ 2 * |y t| ≤ ang xv.2 ^ 2 * |d (0, xv)| + J xv +
      ∫ s in (0 : ℝ)..t, ang xv.2 ^ 2 * I s
    rw [intervalIntegral.integral_const_mul]
    have hjt : ang xv.2 ^ 2 * (∫ s in (0 : ℝ)..t, |L s|) ≤ J xv := hj.2 t ht
    have hy' : |y t| ≤ |d (0,xv)| + (∫ s in (0 : ℝ)..t, I s) +
        (∫ s in (0 : ℝ)..t, |L s|) :=
      hpath.trans (by rw [add_assoc]; exact add_le_add_right hle _)
    linarith only [mul_le_mul_of_nonneg_left hy' (sq_nonneg (ang xv.2)), hjt]

/-- Weighted stability with an integrable error along each characteristic. -/
theorem defect_stability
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
          ∀ (N : ℝ × Torus3 × Vec3 → ℝ) (J : Torus3 × Vec3 → ℝ) (B : ℝ),
          Measurable N → Integrable J → 0 ≤ B →
          (∀ᵐ z ∂volume,
            (∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), |N (s, shift3D s z)| ≤ B) ∧
            ∀ t ∈ Icc (0 : ℝ) T,
              ang z.2 ^ 2 * (∫ s in (0 : ℝ)..t, |N (s, shift3D s z)|) ≤ J z) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2 ∧
            k t (shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, (Q (fun u => k s ((shift3D s xv).1, u)) xv.2 - N (s, shift3D s xv))) →
          ∀ t ∈ Icc (0 : ℝ) T,
            (∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h t xv - k t xv|) ≤
              Real.exp (Cq * P * t) *
                ((∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h 0 xv - k 0 xv|) + ∫ z, J z) := by
  obtain ⟨Cq, hCq, hstep⟩ := defect_integral hZ4 q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb N J B hN hJ hB hcost hm
  obtain ⟨hbd, hi, hs⟩ := hstep T P hT hP h k hh hk hn hb N J B hN hJ hB hcost hm
  exact defect_gronwall (core_distance3D h k) T (Cq * P) (core_distance3D h k 0 + ∫ z, J z) hT
    (mul_nonneg hCq.le hP) (fun t _ => core_distance3D_nonneg h k t) hbd hi hs


end BoltzmannRelaxation.PartII
