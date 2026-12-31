-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.LineDecay
public import BoltzmannRelaxation.Proofs.LossLines
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma loss_switch {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {F G : Vec3 → ℝ} (hf : CVelProfile p A F) (hg : CVelProfile p A G)
    (v : Vec3) : nu G v - nu F v ≤
      2 * ang v * ∫ w : Vec3, ang w * |F w - G w| := by
  have hd := c_vel_profile_diff hA hf hg
  have hi := c_velocity_integrable hp hA hd.1 hd.2.2
  let J := ∫ w : Vec3, ang w * |F w - G w|
  have hdnu : nu G v - nu F v ≤ 2 * ang v * J := by
    unfold nu J
    rw [← integral_sub (c_frequency_integrable hp hA hg v)
      (c_frequency_integrable hp hA hf v), ← integral_const_mul]
    apply integral_mono
      ((c_frequency_integrable hp hA hg v).sub (c_frequency_integrable hp hA hf v))
      (hi.const_mul (2 * ang v))
    intro w
    change ‖v - w‖ * G w - ‖v - w‖ * F w ≤
      2 * ang v * (ang w * |F w - G w|)
    rw [← mul_sub, ← mul_assoc]
    have hab : G w - F w ≤ |F w - G w| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (c_frequency_distance v w) (abs_nonneg _))
  exact hdnu

private lemma source_gap (hZ5 : ZhuCarlemanZ5)
    {p P ε : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ F G : Vec3 → ℝ, CVelProfile p P F → CVelProfile p P G →
      ∀ v, ang v ^ p * F v ≤ P →
        |Q F v - Q G v + nu G v * (F v - G v)| ≤
          ε + C * ∫ w : Vec3, ang w * |F w - G w| := by
  obtain ⟨C, hC, hg⟩ := c_gain_difference hZ5 hp hP he
  refine ⟨C + 2 * P, by positivity, ?_⟩
  intro F G hF hG v hv
  let J := ∫ w : Vec3, ang w * |F w - G w|
  have hJ : 0 ≤ J := integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)
  have hv' : ang v * F v ≤ P := by
    have h : ang v ≤ ang v ^ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show (1 : ℝ) ≤ p by linarith)
    exact (mul_le_mul_of_nonneg_right h (hF.2.1 v)).trans hv
  have heq : (∫ w, ang w * |G w - F w|) = J := by
    apply integral_congr_ae
    filter_upwards with w
    rw [abs_sub_comm]
  have ha := hg F G hF hG v
  have hb := hg G F hG hF v
  have hc := loss_switch hp hP hF hG v
  have hd := loss_switch hp hP hG hF v
  rw [heq] at hb hd
  have hx := mul_le_mul_of_nonneg_right hv' hJ
  have hy := mul_le_mul_of_nonneg_right hc (hF.2.1 v)
  have hz := mul_le_mul_of_nonneg_right hd (hF.2.1 v)
  unfold Q
  dsimp [J] at *
  exact abs_le.mpr ⟨by linarith only [hb,hx,hz], by linarith only [ha,hx,hy]⟩

/-- Estimate the difference using the loss of the reference solution k. -/
private lemma spatial_difference (hZ5 : ZhuCarlemanZ5)
    {P T ε : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ∀ h k : ℝ → CPhase → ℝ,
        IsMild3DSolOn 14 t h → IsMild3DSolOn 14 t k →
        (∀ s ∈ Icc (0 : ℝ) t, weightedSupENN3D 14 (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D 14 (k s) ≤ ENNReal.ofReal P) →
        (∀ s ∈ Icc (0 : ℝ) t, fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
        ∀ R c : ℝ, 0 ≤ R → 0 < c →
        (∀ᵐ w ∂volume, IntervalIntegrable (nuChar k w) volume 0 t ∧
          (R ≤ t → ∀ᵐ s ∂volume.restrict (Icc R t), c ≤ nuChar k w s)) →
        ∀ᵐ z ∂volume, |h t z - k t z| ≤ Real.exp (-c * (t - R)) *
          |h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)| + ε := by
  let e := ε / (2 * T)
  have he : 0 < e := by unfold e; positivity
  have hp : (6 : ℝ) < 14 := by norm_num
  obtain ⟨C, hC, hsrc⟩ := source_gap hZ5 hp hP he
  let b := e / C
  have hb' : 0 < b := by unfold b; positivity
  refine ⟨b, hb', ?_⟩
  intro t ht h k hh hk hb hflux R c hR hc hn
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) t := Set.Subset.rfl
  let d := fun s y => h s y - k s y
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hhb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).1
  have hkb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).2
  have hdb : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D 14 (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hhb s hs) (hkb s hs)
  have hgood := (c_good_lines hh.meas hhb).and
    ((c_good_lines hk.meas hkb).and ((c_good_lines hd hdb).and
      ((c_point_lines hP hh.meas hhb).and (c_point_lines hP hk.meas hkb))))


  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hgood,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hn,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hh.mild_eq,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hk.mild_eq] with z hz hnz hhz hkz
  let w := shift3D (-t) z
  let f := fun s => (cMoment d s (shift3D s w).1).toReal
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b := by
    filter_upwards [hz.2.2.1, ae_restrict_mem measurableSet_Icc] with s hs hs'
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs.2.trans (hflux s hs'))).trans
      (le_of_eq (ENNReal.toReal_ofReal hb'.le))
  have hboth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      |cPathSource h k w s + nuChar k w s * cPathDiff h k w s| ≤ e + C * b := by
    filter_upwards [hfb, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2,
      ae_restrict_mem measurableSet_Icc] with s hsmall hs hs' hd' hv hv' hst
    let x := (shift3D s w).1
    let F := fun u => h s (x, u)
    let G := fun u => k s (x, u)
    have hf : CVelProfile 14 P F :=
      ⟨(c_slice_meas hh.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hh.nonneg s (hsub hst) (x, u), hs.1⟩
    have hg : CVelProfile 14 P G :=
      ⟨(c_slice_meas hk.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hk.nonneg s (hsub hst) (x, u), hs'.1⟩
    have hfe : f s = ∫ u : Vec3, ang u * |F u - G u| :=
      c_moment_real (d := d) (x := x) hp (add_nonneg hP hP)
        (c_slice_meas hd s) hd'.1
    apply (hsrc F G hf hg w.2 hv).trans
    rw [← hfe]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsmall hC.le) _
  have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht.1,le_rfl⟩
  have heq : ∀ s ∈ Icc (0 : ℝ) t, cPathDiff h k w s =
      cPathDiff h k w 0 + ∫ a in (0 : ℝ)..s, cPathSource h k w a := by
    intro s hs
    unfold cPathDiff cPathSource
    rw [shift3D_zero, intervalIntegral.integral_sub (hhz s hs).1 (hkz s hs).1]
    dsimp [w]
    rw [(hhz s hs).2, (hkz s hs).2]
    ring
  have hnn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ nuChar k w s := fun s hs =>
    integral_nonneg fun v => mul_nonneg (norm_nonneg _) (hk.nonneg s hs _)
  have h := line_decay ht.1 hR hc (by positivity) hnn hnz.1 hnz.2
    ((hhz t ht').1.sub (hkz t ht').1) heq hboth
  unfold cPathDiff at h
  rw [shift3D_zero, show shift3D t w = z by unfold w; rw [shift3D_add, neg_add_cancel, shift3D_zero]] at h
  refine h.trans (add_le_add le_rfl ?_)
  calc (e + C * b) * t ≤ (e + C * b) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
       _ = ε := by unfold b e; field_simp; ring

end BoltzmannRelaxation.PartII
