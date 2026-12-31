-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

set_option maxHeartbeats 1700000

private lemma v_c_lift_sol {p T : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : IsMildPlanarSol p f) (hT : 0 ≤ T) :
    v_IsMild3DSolOn p T (fun t => liftPlanar (f t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.meas.comp
      (measurable_fst.prodMk (c_projection.measurable.comp measurable_snd))
  · intro t ht z
    exact hf.nonneg t ht.1 (z.1 0, z.2)
  · obtain ⟨M, hM, hb⟩ := hf.bounded_on_Icc T hT
    exact ⟨M, hM, fun t ht => c_lift_bound (hb t ht)⟩
  · filter_upwards [c_projection.quasiMeasurePreserving.ae hf.mild_eq] with z hz
    intro t ht
    simpa only [liftPlanar, v_shift3D, multiplier, if_true,one_mul,shift1D] using hz t ht.1

private noncomputable def v_cPathDiff (h k : ℝ → CPhase → ℝ)
    (w : CPhase) (s : ℝ) : ℝ :=
  h s (v_shift3D s w) - k s (v_shift3D s w)

private noncomputable def v_cPathSource (h k : ℝ → CPhase → ℝ)
    (w : CPhase) (s : ℝ) : ℝ :=
  Q (fun u => h s ((v_shift3D s w).1, u)) w.2 -
    Q (fun u => k s ((v_shift3D s w).1, u)) w.2

private noncomputable def v_cTravel (d : ℝ → CPhase → ℝ) (t : ℝ) (z : CPhase) : ℝ :=
  ∫ s in Icc (0 : ℝ) t, (cMoment d s (v_shift3D s (v_shift3D (-t) z)).1).toReal

private lemma v_c_point_lines {p A t : ℝ} {h : ℝ → CPhase → ℝ}
    (hA : 0 ≤ A) (hm : Measurable (Function.uncurry h))
    (hb : ∀ s ∈ Icc (0 : ℝ) t, weightedSupENN3D p (h s) ≤ ENNReal.ofReal A) :
    ∀ᵐ z : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      ang z.2 ^ p * h s (v_shift3D s z) ≤ A := by
  let S := {y : CPhase × ℝ | ang y.1.2 ^ p * h y.2 (v_shift3D y.2 y.1) ≤ A}
  have hshift : Measurable (fun y : CPhase × ℝ => v_shift3D y.2 y.1) :=
    v_c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hval : Measurable (fun y : CPhase × ℝ => h y.2 (v_shift3D y.2 y.1)) :=
    hm.comp (measurable_snd.prodMk hshift)
  have ha : Measurable (fun y : CPhase × ℝ => ang y.1.2 ^ p) := by
    unfold ang angR
    fun_prop
  have hS : MeasurableSet S := measurableSet_le (ha.mul hval) measurable_const
  have h : ∀ᵐ y ∂(volume : Measure CPhase).prod (volume.restrict (Icc (0 : ℝ) t)),
      y ∈ S := by
    apply c_sections hS
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    filter_upwards [(v_c_shift_mp s).quasiMeasurePreserving.ae
      (c_ae_bound hA (hb s hs))] with z hz
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (Real.rpow_nonneg (ang_pos z.2).le p)).trans hz
  exact Measure.ae_ae_of_ae_prod h

private def v_cDrift (a : ℝ) (v : Vec3) : Torus3 :=
  fun i => ((a * (multiplier i * v i) : ℝ) : Torus1)

private lemma v_c_drift_add (a : ℝ) (v w : Vec3) :
    v_cDrift a (v + w) = v_cDrift a v + v_cDrift a w := by
  funext i
  simp [v_cDrift, mul_add]

private lemma v_c_drift_shift (s t : ℝ) (x : Torus3) (v : Vec3) :
    (v_shift3D s (v_shift3D (-t) (x, v))).1 = x + v_cDrift (s - t) v := by
  rw [v_c_shift_add, show -t + s = s - t by ring]
  rfl

private lemma v_c_drift_preimage {a κ : ℝ} (hκ : 0 < κ) (ha : a ≤ -κ)
    (y : Torus3) :
    ∃ w : Vec3, ‖w‖ ≤ 2 / κ ∧ v_cDrift a w = y := by
  let E := AddCircle.equivIoc (1 : ℝ) 0
  let u : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => (E (y i)).1)
  have hu : ∀ i : Fin 3, 0 < u i ∧ u i ≤ 1 := by
    intro i
    have hi := (E (y i)).2
    change 0 < (E (y i)).1 ∧ (E (y i)).1 ≤ 1
    exact ⟨hi.1, by simpa only [zero_add] using hi.2⟩
  have hu2 : ∀ i : Fin 3, (u i) ^ 2 ≤ 1 := by
    intro i
    nlinarith [(hu i).1, (hu i).2]
  have hun : ‖u‖ ≤ 2 := by
    nlinarith [norm_sq_vec3 u, hu2 0, hu2 1, hu2 2, norm_nonneg u]
  have ha0 : a ≠ 0 := by linarith
  have hab : κ ≤ |a| := by linarith [neg_le_abs a]
  refine ⟨a⁻¹ • ((EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => u i / multiplier i)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
    apply (div_le_div_iff₀ (abs_pos.mpr ha0) hκ).mpr
    let b := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => u i / multiplier i)
    have hb (i : Fin 3) : b i ^ 2 ≤ 1 := by
      change (u i / multiplier i)^2 ≤ 1
      have hp := zero_lt_one.trans_le (multiplier_ge i)
      have h1 : u i / multiplier i ≤ 1 := (div_le_one hp).mpr ((hu i).2.trans (multiplier_ge i))
      nlinarith [div_nonneg (hu i).1.le hp.le]
    have hbn : ‖b‖ ≤ 2 := by nlinarith [norm_sq_vec3 b,hb 0,hb 1,hb 2,norm_nonneg b]
    change ‖b‖ * κ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hbn hκ.le]
  · funext i
    have he : ((u i : ℝ) : Torus1) = y i := by
      exact E.symm_apply_apply (y i)
    have hp := zero_lt_one.trans_le (multiplier_ge i)
    change ((a * (multiplier i * (a⁻¹ * (u i / multiplier i))) : ℝ) : Torus1) = _
    rw [show a * (multiplier i * (a⁻¹ * (u i / multiplier i))) = u i by field_simp,he]

private lemma v_c_drift_translate {R κ a : ℝ}
    (hκ : 0 < κ) (ha : a ≤ -κ)
    (x y : Torus3) {f : Torus3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + v_cDrift a v)) ≤
      ∫⁻ v in Metric.closedBall (0 : Vec3) (R + 2 / κ),
        f (y + v_cDrift a v) := by
  obtain ⟨w, hw, he⟩ := v_c_drift_preimage hκ ha (x - y)
  let S := Metric.closedBall (0 : Vec3) R
  let U := Metric.closedBall (0 : Vec3) (R + 2 / κ)
  let F := U.indicator (fun v => f (y + v_cDrift a v))
  have hm : Measurable F := by
    apply Measurable.indicator _ measurableSet_closedBall
    apply hf.comp
    unfold v_cDrift
    fun_prop
  have hmp : MeasurePreserving (fun v : Vec3 => v + w) volume volume :=
    measurePreserving_add_right volume w
  have htrans : (∫⁻ v : Vec3, F (v + w)) = ∫⁻ v : Vec3, F v := by
    rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
  rw [← lintegral_indicator measurableSet_closedBall,
    ← lintegral_indicator measurableSet_closedBall]
  change (∫⁻ v : Vec3, S.indicator (fun u => f (x + v_cDrift a u)) v) ≤
    ∫⁻ v : Vec3, F v
  rw [← htrans]
  apply lintegral_mono
  intro v
  change S.indicator (fun u => f (x + v_cDrift a u)) v ≤ F (v + w)
  by_cases hv : v ∈ S
  · have hv' : ‖v‖ ≤ R := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using hv
    have hmem : v + w ∈ U := by
      simp only [U, Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hv' hw)
    have he' : y + v_cDrift a (v + w) = x + v_cDrift a v := by
      rw [v_c_drift_add, he]
      abel
    unfold F
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hmem, he']
  · rw [Set.indicator_of_notMem hv]
    exact bot_le

private lemma v_c_drift_average (R : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ [sv : Stretch], ∀ a : ℝ, a ≤ -κ →
      ∀ x : Torus3, ∀ f : Torus3 → ℝ≥0∞, Measurable f →
        (∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + v_cDrift a v)) ≤
          ENNReal.ofReal V * ∫⁻ y : Torus3, f y := by
  let U := Metric.closedBall (0 : Vec3) (R + 2 / κ)
  have hU : (volume : Measure Vec3) U ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) (R + 2 / κ)).measure_lt_top.ne
  refine ⟨((volume : Measure Vec3) U).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro sv a ha x f hf
  let J := ∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + v_cDrift a v)
  have hm : Measurable (Function.uncurry
      (fun (y : Torus3) (v : Vec3) => f (y + v_cDrift a v))) := by
    apply hf.comp
    unfold v_cDrift
    fun_prop
  have he : ∀ v : Vec3, (∫⁻ y : Torus3, f (y + v_cDrift a v)) =
      ∫⁻ y : Torus3, f y := by
    intro v
    have hmp : MeasurePreserving (fun y : Torus3 => y + v_cDrift a v)
        volume volume := measurePreserving_add_right volume _
    rw [← lintegral_map hf hmp.measurable, hmp.map_eq]
  calc
    J = ∫⁻ _y : Torus3, J := by
      rw [lintegral_const, c_torus_volume, mul_one]
    _ ≤ ∫⁻ y : Torus3, ∫⁻ v in U, f (y + v_cDrift a v) := by
      apply lintegral_mono
      intro y
      exact v_c_drift_translate hκ ha x y hf
    _ = ∫⁻ v in U, ∫⁻ y : Torus3, f (y + v_cDrift a v) :=
      c_swap_lintegral volume (volume.restrict U)
        (fun y v => f (y + v_cDrift a v)) hm
    _ = _ := by
      simp_rw [he]
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_toReal hU, mul_comm]

private noncomputable def v_cEarly (d : ℝ → CPhase → ℝ)
    (t κ : ℝ) (z : CPhase) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) (t - κ),
    cMoment d s (z.1 + v_cDrift (s - t) z.2)

private lemma v_c_early_average {p A t2 κ : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (ht2 : 0 < t2) (hκ : 0 < κ)
    (R : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ [sv : Stretch], ∀ t D : ℝ, 0 ≤ t → t ≤ t2 → 0 ≤ D →
      ∀ d : ℝ → CPhase → ℝ, Measurable (Function.uncurry d) →
        (∀ s ∈ Icc (0 : ℝ) t,
          weightedSupENN3D p (d s) ≤ ENNReal.ofReal A) →
        (∀ s ∈ Icc (0 : ℝ) t,
          (∫ z : CPhase, ang z.2 ^ 2 * |d s z|) ≤ D) →
        ∀ x : Torus3,
          (∫⁻ v in Metric.closedBall (0 : Vec3) R, v_cEarly d t κ (x, v)) ≤
            ENNReal.ofReal (V * D) := by
  obtain ⟨B, hB, hball⟩ := v_c_drift_average R hκ
  refine ⟨B * t2, mul_nonneg hB ht2.le, ?_⟩
  intro sv t D ht htt hD d hm hb hd x
  let S := Metric.closedBall (0 : Vec3) R
  let I := Icc (0 : ℝ) (t - κ)
  let F := fun (v : Vec3) (s : ℝ) =>
    cMoment d s (x + v_cDrift (s - t) v)
  have hF : Measurable (Function.uncurry F) := by
    have hmap : Measurable (fun z : Vec3 × ℝ =>
        (z.2, x + v_cDrift (z.2 - t) z.1)) := by
      unfold v_cDrift
      fun_prop
    exact (c_moment_meas hm).comp hmap
  have htime : (volume : Measure ℝ) I ≤ ENNReal.ofReal t2 := by
    unfold I
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ v in S, v_cEarly d t κ (x, v)) =
        ∫⁻ s in I, ∫⁻ v in S, F v s :=
      c_swap_lintegral (volume.restrict S) (volume.restrict I) F hF
    _ ≤ ∫⁻ _s in I, ENNReal.ofReal B * ENNReal.ofReal D := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)]
        with s hs
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
      have hm' : Measurable (cMoment d s) :=
        (c_moment_meas hm).comp (measurable_const.prodMk measurable_id)
      exact (hball (s - t) (by linarith [hs.2]) x _ hm').trans
        (mul_le_mul_right (c_moment_mass hp hA hm s (hb s hs') (hd s hs')) _)
    _ ≤ ENNReal.ofReal (B * t2 * D) := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_mul (mul_nonneg hB ht2.le), ENNReal.ofReal_mul hB]
      exact (mul_le_mul_right htime _).trans (le_of_eq (by ac_rfl))

private lemma v_c_travel_early {p A t κ b : ℝ}
    (ht : 0 ≤ t) (hκ : 0 < κ) (hb : 0 ≤ b)
    {d : ℝ → CPhase → ℝ} (hm : Measurable (Function.uncurry d))
    (hbd : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal A)
    (hf : ∀ s ∈ Icc (0 : ℝ) t,
      fluxNorm3D (d s) ≤ ENNReal.ofReal b) :
    ∀ᵐ z : CPhase ∂volume, ENNReal.ofReal (v_cTravel d t z) ≤
      ENNReal.ofReal (b * κ) + v_cEarly d t κ z := by
  have hg := v_c_good_lines hm hbd
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hg] with z hz
  let w := v_shift3D (-t) z
  let f := fun s => (cMoment d s (v_shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hmap : Measurable (fun s : ℝ => (s, (v_shift3D s w).1)) :=
      measurable_id.prodMk
        (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
    exact ((c_moment_meas hm).comp hmap).ennreal_toReal
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Icc] with s hs hs'
    have h := hs.2.trans (hf s hs')
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (le_of_eq (ENNReal.toReal_ofReal hb))
  have hi := (c_travel_integral ht hb hfm hfn hfb).1
  refine c_travel_cut (F := fun s => cMoment d s
    (z.1 + v_cDrift (s - t) z.2)) hκ hb hi hfn hfb ?_
  intro s
  have he : (v_shift3D s (v_shift3D (-t) z)).1 = z.1 + v_cDrift (s - t) z.2 :=
    v_c_drift_shift s t z.1 z.2
  rw [he]
  exact ENNReal.ofReal_toReal_le

private lemma v_c_spatial_average {p A t2 ε : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (ht2 : 0 < t2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 < B ∧ ∀ [sv : Stretch],
      ∀ (t D : ℝ), 0 ≤ t → t ≤ t2 → 0 ≤ D →
        ∀ d : ℝ → CPhase → ℝ, Measurable (Function.uncurry d) →
          (∀ s ∈ Icc (0 : ℝ) t,
            weightedSupENN3D p (d s) ≤ ENNReal.ofReal A) →
          (∀ s ∈ Icc (0 : ℝ) t,
            (∫ z : CPhase, ang z.2 ^ 2 * |d s z|) ≤ D) →
          ∀ g : CPhase → ℝ,
            (∀ᵐ z : CPhase ∂volume, |g z| ≤ |d t z|) →
            (∀ᵐ z : CPhase ∂volume, |g z| ≤ δ + L * v_cTravel d t z) →
            fluxNorm3D g ≤ ENNReal.ofReal (ε + B * D) := by
  let J := ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)
  have hJ : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  let e := ε / (2 * (J + 1))
  have he : 0 < e := by unfold e; positivity
  have heq : e * (2 * (J + 1)) = ε := by
    unfold e
    field_simp
  have heJ : e * J ≤ ε / 2 := by nlinarith
  let R := A / e + 1
  have hR : 0 < R := by unfold R; positivity
  have hRA : A / e ≤ R := by unfold R; linarith
  let H := R + 1
  have hH : 0 < H := by unfold H; positivity
  let S := Metric.closedBall (0 : Vec3) R
  let V := (volume : Measure Vec3).real S
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let δ := ε / (4 * H * (V + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδeq : δ * (4 * H * (V + 1)) = ε := by
    unfold δ
    field_simp
  have hδV : H * (δ + δ) * V ≤ ε / 2 := by
    nlinarith only [hδeq, mul_pos hH hδ]
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  let b := K * A
  have hb : 0 ≤ b := mul_nonneg hK.le hA
  refine ⟨δ, hδ, ?_⟩
  intro L hL
  let κ := δ / (L * (b + 1))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκeq : κ * (L * (b + 1)) = δ := by
    unfold κ
    field_simp
  have hsmall : L * (b * κ) ≤ δ := by
    nlinarith only [hκeq, mul_pos hL hκ]
  obtain ⟨U, hU, havg⟩ := v_c_early_average hp hA ht2 hκ R
  refine ⟨H * L * U + 1, by positivity, ?_⟩
  intro sv t D ht htt hD d hm hbd hd g hgd hgt
  have hf : ∀ s ∈ Icc (0 : ℝ) t,
      fluxNorm3D (d s) ≤ ENNReal.ofReal b :=
    fun s hs => hflux A hA _ (hbd s hs)
  have hcut := v_c_travel_early ht hκ hb hm hbd hf
  have hdom := c_weight_dom hA (hbd t ⟨ht, le_rfl⟩)
  have hpoint : ∀ᵐ z : CPhase
      ∂((volume : Measure Torus3).prod (volume : Measure Vec3)),
      (R < ‖z.2‖ →
        ang z.2 * |g z| ≤ e * ang z.2 ^ ((2 : ℝ) - p)) ∧
      (‖z.2‖ ≤ R → ENNReal.ofReal (ang z.2 * |g z|) ≤
        ENNReal.ofReal (H * (δ + δ)) +
          ENNReal.ofReal (H * L) * v_cEarly d t κ z) := by
    filter_upwards [hgd, hgt, hcut, hdom] with z hz hz' hc hw
    constructor
    · intro hv
      exact c_spatial_tail he hRA z.2 hv hz hw
    · intro hv
      have hav : ang z.2 ≤ H := by
        have hbr : ang z.2 ≤ 1 + ‖z.2‖ := by
          nlinarith [ang_sq z.2, norm_nonneg z.2]
        unfold H
        linarith
      have hn : 0 ≤ v_cTravel d t z :=
        integral_nonneg fun _ => ENNReal.toReal_nonneg
      exact c_spatial_inner hH.le hδ hL hb hκ hsmall z.2 hav hn hz' hc
  unfold fluxNorm3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hpoint] with x hx
  have hball := havg t D ht htt hD d hm hbd hd x
  have hi := c_spatial_integrate (R := R) hp he
    (mul_nonneg hH.le (add_nonneg hδ.le hδ.le)) (mul_nonneg hH.le hL.le)
    (mul_nonneg hU hD) (fun v => g (x, v))
    (fun v => v_cEarly d t κ (x, v)) hball hx
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  change e * J + (H * (δ + δ) * V + H * L * (U * D)) ≤
    ε + (H * L * U + 1) * D
  nlinarith only [heJ, hδV, hD]

private lemma v_c_join_mild {p a b : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : v_IsMild3DSolOn p a h) (hk : v_IsMild3DSolOn p b k)
    (he : k 0 = h a) :
    ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) (a + b),
      IntervalIntegrable
        (fun s => Q (fun u => cJoin a h k s ((v_shift3D s z).1, u)) z.2) volume 0 t ∧
      cJoin a h k t (v_shift3D t z) =
        cJoin a h k 0 z +
          ∫ s in (0 : ℝ)..t, Q (fun u => cJoin a h k s ((v_shift3D s z).1, u)) z.2 := by
  filter_upwards [hh.mild_eq, (v_c_shift_mp a).quasiMeasurePreserving.ae hk.mild_eq]
    with z hz hz'
  let J := fun s => Q (fun u => cJoin a h k s ((v_shift3D s z).1, u)) z.2
  let H := fun s => Q (fun u => h s ((v_shift3D s z).1, u)) z.2
  let K := fun r => Q (fun u => k r ((v_shift3D r (v_shift3D a z)).1, u)) z.2
  have hleft : ∀ t ∈ Icc (0 : ℝ) a,
      IntervalIntegrable J volume 0 t ∧
      cJoin a h k t (v_shift3D t z) = cJoin a h k 0 z + ∫ s in (0 : ℝ)..t, J s := by
    intro t ht
    have heq : EqOn H J (Icc 0 t) := by
      intro s hs
      unfold H J
      rw [c_join_left (hs.2.trans ht.2)]
    obtain ⟨hi, hi'⟩ := c_interval_congr ht.1 (hz t ht).1 heq
    refine ⟨hi, ?_⟩
    rw [c_join_left ht.2, c_join_left ha, hi']
    exact (hz t ht).2
  intro t ht
  change IntervalIntegrable J volume 0 t ∧
    cJoin a h k t (v_shift3D t z) = cJoin a h k 0 z + ∫ s in (0 : ℝ)..t, J s
  rcases le_total t a with hta | hat
  · exact hleft t ⟨ht.1, hta⟩
  have hr : t - a ∈ Icc (0 : ℝ) b :=
    ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩
  have hik : IntervalIntegrable K volume 0 (t - a) := (hz' (t - a) hr).1
  have hik' : IntervalIntegrable (fun s => K (s - a)) volume a t := by
    simpa only [zero_add, sub_add_cancel] using hik.comp_sub_right a
  have heq : EqOn (fun s => K (s - a)) J (Icc a t) := by
    intro s hs
    change K (s - a) = J s
    unfold K J
    rw [v_c_shift_sub, c_join_right he hs.1]
  obtain ⟨hir, hir'⟩ := c_interval_congr hat hik' heq
  rw [intervalIntegral.integral_comp_sub_right, sub_self] at hir'
  obtain ⟨hil, hil'⟩ := hleft a ⟨ha, le_rfl⟩
  refine ⟨hil.trans hir, ?_⟩
  have hkr : k (t - a) (v_shift3D (t - a) (v_shift3D a z)) =
      k 0 (v_shift3D a z) + ∫ r in (0 : ℝ)..t - a, K r :=
    (hz' (t - a) hr).2
  rw [v_c_shift_sub, he] at hkr
  rw [c_join_left le_rfl] at hil'
  rw [c_join_right he hat, hkr, hil',
    ← intervalIntegral.integral_add_adjacent_intervals hil hir, hir', add_assoc]

private lemma v_c_join_on {p a b : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : v_IsMild3DSolOn p a h) (hk : v_IsMild3DSolOn p b k)
    (he : k 0 = h a) :
    v_IsMild3DSolOn p (a + b) (cJoin a h k) := by
  refine ⟨c_join_meas hh.meas hk.meas, ?_, ?_, v_c_join_mild ha hb hh hk he⟩
  · intro t ht z
    rcases le_total t a with hta | hat
    · rw [c_join_left hta]
      exact hh.nonneg t ⟨ht.1, hta⟩ z
    · rw [c_join_right he hat]
      exact hk.nonneg (t - a) ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩ z
  · obtain ⟨A, hA, hAb⟩ := hh.bounded
    obtain ⟨B, hB, hBb⟩ := hk.bounded
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro t ht
    rcases le_total t a with hta | hat
    · rw [c_join_left hta]
      exact (hAb t ⟨ht.1, hta⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [c_join_right he hat]
      exact (hBb (t - a) ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end BoltzmannRelaxation.PartII
