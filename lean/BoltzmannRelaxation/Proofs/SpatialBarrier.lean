-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartG
public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma ae_slice_weightedSupENNVel_le {p M : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hg : weightedSupENN3D p g ≤ ENNReal.ofReal M) :
    ∀ᵐ x : Torus3 ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ xv : Torus3 × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang xv.2 ^ p * |g xv|) ≤ ENNReal.ofReal M := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
      (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))] with xv hxv
    exact le_trans hxv hg
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

lemma shift3D_measurePreserving (s : ℝ) :
    MeasurePreserving (shift3D s) (volume : Measure (Torus3 × Vec3)) volume := c_shift_mp s
lemma shift3D_add (a b : ℝ) (z : Torus3 × Vec3) :
    shift3D b (shift3D a z) = shift3D (a + b) z := c_shift_add a b z
lemma shift3D_zero (z : Torus3 × Vec3) : shift3D 0 z = z := c_shift_zero z
lemma measurable_shift3D : Measurable (fun q : ℝ × (Torus3 × Vec3) => shift3D q.1 q.2) :=
  c_shift_cont.measurable

/-- Characteristic shift `shift3D s` packaged as a `MeasurableEquiv`. -/
noncomputable def shift3DEquiv (s : ℝ) : (Torus3 × Vec3) ≃ᵐ (Torus3 × Vec3) where
  toFun := shift3D s
  invFun := shift3D (-s)
  left_inv := fun xv => by rw [shift3D_add, add_neg_cancel, shift3D_zero]
  right_inv := fun xv => by rw [shift3D_add, neg_add_cancel, shift3D_zero]
  measurable_toFun := (shift3D_measurePreserving s).measurable
  measurable_invFun := (shift3D_measurePreserving (-s)).measurable


lemma measurable_slice_vel {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (s : ℝ) (x : Torus3) :
    Measurable (fun w : Vec3 => f s (x, w)) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
lemma measurable_shift3D_x (xv : Torus3 × Vec3) : Measurable (fun s : ℝ => (shift3D s xv).1) :=
  (measurable_fst.comp measurable_shift3D).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `nu` evaluated along a measurable spatial function `g : ℝ → 𝕋 × ℝ³ → ℝ`. -/
lemma measurable_nu_spatial {g : ℝ → Torus3 × Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Torus3 × Vec3 => nu (fun w => g q.1 (q.2.1, w)) q.2.2) := by
  unfold nu
  have hm : Measurable (fun p : (ℝ × Torus3 × Vec3) × Vec3 =>
      ‖p.1.2.2 - p.2‖ * g p.1.1 (p.1.2.1, p.2)) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).norm.mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `Qplus` evaluated along two measurable spatial functions. -/
lemma measurable_Qplus_spatial {g h : ℝ → Torus3 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Torus3 × Vec3 =>
      Qplus (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold Qplus
  let v_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 =>
      ‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p)))) :=
    (hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

lemma ae_time_of_forall_ae_space {a t : ℝ} (P : ℝ × (Torus3 × Vec3) → Prop)
    (hmeas : MeasurableSet {p : ℝ × (Torus3 × Vec3) | P p})
    (h : ∀ s ∈ Icc a t, ∀ᵐ xv : Torus3 × Vec3 ∂volume, P (s, xv)) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), P (s, xv) := by
  let μI : Measure ℝ := volume.restrict (Icc a t)
  let S : Set (ℝ × (Torus3 × Vec3)) := {p | ¬ P p}
  have hS : MeasurableSet S := hmeas.compl
  let indS : ℝ × (Torus3 × Vec3) → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_meas : Measurable indS := measurable_const.indicator hS
  have hprod_zero : ∫⁻ p : ℝ × (Torus3 × Vec3), indS p ∂(μI.prod volume) = 0 := by
    rw [MeasureTheory.lintegral_prod indS hind_meas.aemeasurable]
    rw [lintegral_eq_zero_iff (hind_meas.lintegral_prod_right' (ν := volume))]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change ∫⁻ xv : Torus3 × Vec3, indS (s, xv) = 0
    have hm_s : Measurable (fun xv : Torus3 × Vec3 => indS (s, xv)) :=
      hind_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_eq_zero_iff hm_s]
    filter_upwards [h s hs] with xv hxv
    have hnot : (s, xv) ∉ S := fun hbad => hbad hxv
    simp [indS, Set.indicator_of_notMem hnot]
  have hswap : ∫⁻ xv : Torus3 × Vec3, ∫⁻ s : ℝ, indS (s, xv) ∂μI = 0 := by
    rw [← MeasureTheory.lintegral_prod_symm indS hind_meas.aemeasurable]
    exact hprod_zero
  have hm_out : Measurable (fun xv : Torus3 × Vec3 => ∫⁻ s : ℝ, indS (s, xv) ∂μI) :=
    (hind_meas.comp measurable_swap).lintegral_prod_right' (ν := μI)
  have hae_int : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∫⁻ s : ℝ, indS (s, xv) ∂μI = 0 := by
    have h0 := (lintegral_eq_zero_iff hm_out).mp hswap
    filter_upwards [h0] with xv hxv
    exact hxv
  filter_upwards [hae_int] with xv hxv
  rw [ae_iff]
  have hSx : MeasurableSet {s : ℝ | ¬ P (s, xv)} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have hvol : μI {s : ℝ | ¬ P (s, xv)} = ∫⁻ s : ℝ, indS (s, xv) ∂μI := by
    rw [← lintegral_indicator_one hSx]
    refine lintegral_congr fun s => ?_
    by_cases hs : P (s, xv)
    · have h1 : s ∉ {s : ℝ | ¬ P (s, xv)} := fun hb => hb hs
      have h2 : (s, xv) ∉ S := fun hb => hb hs
      simp [indS, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : s ∈ {s : ℝ | ¬ P (s, xv)} := hs
      have h2 : (s, xv) ∈ S := hs
      simp [indS, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  exact hvol.trans hxv
lemma ae_char_slice_mbar {p a t mbar : ℝ} (_hp : 6 < p) (ha : 0 ≤ a) (_hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hsol : IsMild3DSol p f)
    (hbd : ∀ s ∈ Icc a t, weightedSupENN3D p (f s) ≤ ENNReal.ofReal mbar) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      (∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        ang xv.2 ^ p * f s (shift3D s xv) ≤ mbar) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        weightedSupENNVel p (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal mbar) := by
  have h1 : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      ang xv.2 ^ p * f s (shift3D s xv) ≤ mbar := by
    refine ae_time_of_forall_ae_space
      (fun q : ℝ × (Torus3 × Vec3) => ang q.2.2 ^ p * f q.1 (shift3D q.1 q.2) ≤ mbar) ?_ ?_
    · have hm : Measurable (fun q : ℝ × (Torus3 × Vec3) =>
          ang q.2.2 ^ p * f q.1 (shift3D q.1 q.2)) :=
        ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const p).mul
          (hsol.meas.comp (measurable_fst.prodMk measurable_shift3D))
      exact measurableSet_le hm measurable_const
    · intro s hs
      have hs0 : 0 ≤ s := le_trans ha hs.1
      have hfs_ae : ∀ᵐ yw : Torus3 × Vec3 ∂volume, ang yw.2 ^ p * f s yw ≤ mbar := by
        filter_upwards [ae_le_essSup (f := fun yw : Torus3 × Vec3 => ENNReal.ofReal (ang yw.2 ^ p * |f s yw|)) (μ := volume)]
          with yw hyw
        rw [abs_of_nonneg (hsol.nonneg s hs0 yw)] at hyw
        exact (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hyw (hbd s hs))
      filter_upwards [(shift3D_measurePreserving s).quasiMeasurePreserving.ae hfs_ae] with xv hxv
      simpa [shift3D] using hxv
  have h2 : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal mbar := by
    let Sbad : Set ((ℝ × (Torus3 × Vec3)) × Vec3) :=
      {r | mbar < ang r.2 ^ p * |f r.1.1 ((shift3D r.1.1 r.1.2).1, r.2)|}
    have hS_meas : MeasurableSet Sbad := by
      have hm : Measurable (fun r : (ℝ × (Torus3 × Vec3)) × Vec3 =>
          ang r.2 ^ p * |f r.1.1 ((shift3D r.1.1 r.1.2).1, r.2)|) :=
        ((measurable_ang.comp measurable_snd).pow_const p).mul
          (continuous_abs.measurable.comp (hsol.meas.comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_fst.comp (measurable_shift3D.comp measurable_fst)).prodMk measurable_snd))))
      exact measurableSet_lt measurable_const hm
    let badVol : ℝ × (Torus3 × Vec3) → ℝ≥0∞ := fun q =>
      ∫⁻ w : Vec3, Sbad.indicator (fun _ => (1 : ℝ≥0∞)) (q, w)
    have hbad_meas : Measurable badVol :=
      (measurable_const.indicator hS_meas).lintegral_prod_right' (ν := volume)
    have hiff : ∀ q : ℝ × (Torus3 × Vec3),
        weightedSupENNVel p (fun w => f q.1 ((shift3D q.1 q.2).1, w)) ≤ ENNReal.ofReal mbar ↔
        badVol q = 0 := by
      intro q
      let Sx : Set Vec3 := {w : Vec3 | mbar < ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|}
      have hSx_m : MeasurableSet Sx :=
        measurableSet_lt measurable_const
          ((measurable_ang.pow_const p).mul
            (continuous_abs.measurable.comp (measurable_slice_vel hsol.meas q.1 (shift3D q.1 q.2).1)))
      have hvol_eq : (volume : Measure Vec3) Sx = badVol q := by
        rw [← lintegral_indicator_one hSx_m]
        refine lintegral_congr fun w => ?_
        by_cases hw : mbar < ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|
        · simp only [Set.indicator, Sx, Sbad, Set.mem_ofPred_eq, hw, ite_true]; rfl
        · simp only [Set.indicator, Sx, Sbad, Set.mem_ofPred_eq, hw, ite_false]
      rw [← hvol_eq]
      constructor
      · intro hle
        have hae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)| ≤ mbar := by
          filter_upwards [ae_le_essSup (f := fun w : Vec3 =>
              ENNReal.ofReal (ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|)) (μ := volume)] with w hw
          exact (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hw hle)
        rw [ae_iff] at hae
        have heq : Sx = {w : Vec3 | ¬ ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)| ≤ mbar} := by
          ext w; simp [Sx, not_le]
        rwa [heq]
      · intro hzero
        refine essSup_le_of_ae_le _ ?_
        change ∀ᵐ w : Vec3 ∂volume, ENNReal.ofReal (ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|) ≤
          ENNReal.ofReal mbar
        rw [ae_iff]
        have hsub : {w : Vec3 | ¬ ENNReal.ofReal (ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|) ≤
            ENNReal.ofReal mbar} ⊆ Sx := by
          intro w hw
          simp only [Set.mem_ofPred_eq, not_le] at hw
          change mbar < ang w ^ p * |f q.1 ((shift3D q.1 q.2).1, w)|
          by_contra hle
          exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hle)) hw
        exact measure_mono_null hsub hzero
    have hae_bad : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        badVol (s, xv) = 0 := by
      refine ae_time_of_forall_ae_space (fun q => badVol q = 0)
        (measurableSet_eq_fun hbad_meas measurable_const) ?_
      intro s hs
      have hslice : ∀ᵐ y : Torus3 ∂volume,
          weightedSupENNVel p (fun w => f s (y, w)) ≤ ENNReal.ofReal mbar :=
        ae_slice_weightedSupENNVel_le (hbd s hs)
      have hprod : ∀ᵐ yw : Torus3 × Vec3 ∂volume,
          weightedSupENNVel p (fun w => f s (yw.1, w)) ≤ ENNReal.ofReal mbar := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_fst.ae hslice
      filter_upwards [(shift3D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
      exact (hiff (s, xv)).mp hxv
    filter_upwards [hae_bad] with xv hxv
    filter_upwards [hxv] with s hs
    exact (hiff (s, xv)).mpr hs
  exact h1.and h2
lemma measurable_nu_along_char {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (xv : Torus3 × Vec3) :
    Measurable (fun s : ℝ => nu (fun w => f s ((shift3D s xv).1, w)) xv.2) := by
  unfold nu
  have hm : Measurable (fun p : ℝ × Vec3 => ‖xv.2 - p.2‖ * f p.1 ((shift3D p.1 xv).1, p.2)) :=
    ((measurable_const (a := xv.2)).sub measurable_snd).norm.mul
      (hf.comp (measurable_fst.prodMk (((measurable_shift3D_x xv).comp measurable_fst).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Helper: `IntervalIntegrable` for `N(s) = ν_f` and `N(s) * y(s)` along a characteristic. -/
lemma char_nu_intervalIntegrable {p a t mbar : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hsol : IsMild3DSol p f) {xv : Torus3 × Vec3}
    (hy_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), ang xv.2 ^ p * f s (shift3D s xv) ≤ mbar)
    (hslice_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal mbar) :
    IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2) volume a t ∧
    IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift3D s xv))) volume a t := by
  have hm_sh : Measurable (fun s : ℝ => shift3D s xv) :=
    measurable_shift3D.comp (measurable_id.prodMk (measurable_const (a := xv)))
  have hN_meas : Measurable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2) :=
    measurable_nu_along_char hsol.meas xv
  have hy_meas : Measurable (fun s => ang xv.2 ^ p * f s (shift3D s xv)) :=
    measurable_const.mul (hsol.meas.comp (measurable_id.prodMk hm_sh))
  have hdom_w : Integrable (fun w : Vec3 => (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul _
  have hCN_ex : ∃ CN : ℝ, 0 ≤ CN ∧
      ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
        0 ≤ nu (fun w => f s ((shift3D s xv).1, w)) xv.2 ∧
        nu (fun w => f s ((shift3D s xv).1, w)) xv.2 ≤ CN := by
    refine ⟨|∫ w : Vec3, (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1))|, abs_nonneg _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hslice_ae] with s hs hsm
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hfs_meas : Measurable (fun w => f s ((shift3D s xv).1, w)) :=
      measurable_slice_vel hsol.meas s (shift3D s xv).1
    have hpt_ae : ∀ᵐ w : Vec3 ∂volume,
        ‖xv.2 - w‖ * f s ((shift3D s xv).1, w) ≤ (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |f s ((shift3D s xv).1, w)|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hsol.nonneg s hs0 _)] at hw
      have h1 : ang w ^ p * f s ((shift3D s xv).1, w) ≤ mbar :=
        (ENNReal.ofReal_le_ofReal_iff hmbar).mp (le_trans hw hsm)
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      have hfw : f s ((shift3D s xv).1, w) ≤ mbar * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
        rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
      calc ‖xv.2 - w‖ * f s ((shift3D s xv).1, w)
          ≤ (2 * ang xv.2 * ang w) * (mbar * ang w ^ (-p)) :=
            mul_le_mul (norm_sub_le_two_ang_mul xv.2 w) hfw (hsol.nonneg s hs0 _)
              (by have := ang_pos xv.2; have := ang_pos w; positivity)
        _ = (2 * ang xv.2 * mbar) * (ang w * ang w ^ (-p)) := by ring
        _ = (2 * ang xv.2 * mbar) * ang w ^ (-(p - 1)) := by rw [hang_w]
    have hint_w : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * f s ((shift3D s xv).1, w)) volume := by
      refine hdom_w.mono' (((measurable_const (a := xv.2)).sub measurable_id).norm.mul hfs_meas).aestronglyMeasurable ?_
      filter_upwards [hpt_ae] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))]; exact hw
    exact ⟨integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _),
      le_trans (integral_mono_ae hint_w hdom_w hpt_ae) (le_abs_self _)⟩
  obtain ⟨CN, hCN_nn, hN_ae_bd⟩ := hCN_ex
  have hN_int : IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := CN) (hs := measure_Icc_lt_top.ne)).mono'
      hN_meas.aestronglyMeasurable ?_
    filter_upwards [hN_ae_bd] with s ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]; exact hle
  have hNy_int : IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift3D s xv))) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine (integrableOn_const (C := CN * mbar) (hs := measure_Icc_lt_top.ne)).mono'
      (hN_meas.mul hy_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hN_ae_bd, hy_ae] with s hs ⟨hN0, hNle⟩ hyle
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hy0 : 0 ≤ ang xv.2 ^ p * f s (shift3D s xv) :=
      mul_nonneg (Real.rpow_nonneg (ang_pos xv.2).le p) (hsol.nonneg s hs0 _)
    rw [Real.norm_of_nonneg (mul_nonneg hN0 hy0)]
    exact mul_le_mul hNle hyle hy0 hCN_nn
  exact ⟨hN_int, hNy_int⟩

/-- Shared `IntervalIntegrable` facts along a characteristic `xv` whose slices satisfy
`weightedSupENNVel p ≤ ENNReal.ofReal mbar` for a.e. `s ∈ Icc a t`. -/
lemma char_intervalIntegrable_of_mbar {p a t mbar : ℝ} (hp : 6 < p) (ha : 0 ≤ a) (hat : a ≤ t)
    (hmbar : 0 ≤ mbar) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hsol : IsMild3DSol p f) {xv : Torus3 × Vec3}
    (hmild : ∀ s ≥ 0, IntervalIntegrable (fun τ => Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2) volume 0 s ∧
      f s (shift3D s xv) = f 0 xv + ∫ τ in (0 : ℝ)..s, Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2)
    (hy_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t), ang xv.2 ^ p * f s (shift3D s xv) ≤ mbar)
    (hslice_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc a t),
      weightedSupENNVel p (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal mbar) :
    IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2) volume a t ∧
    IntervalIntegrable (fun s => nu (fun w => f s ((shift3D s xv).1, w)) xv.2 *
      (ang xv.2 ^ p * f s (shift3D s xv))) volume a t ∧
    IntervalIntegrable (fun s => ang xv.2 ^ p * Qplus (fun w => f s ((shift3D s xv).1, w))
      (fun w => f s ((shift3D s xv).1, w)) xv.2) volume a t ∧
    (∀ s ∈ Icc a t, ang xv.2 ^ p * f s (shift3D s xv) =
      ang xv.2 ^ p * f a (shift3D a xv) +
      ∫ τ in a..s, (ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
        (fun w => f τ ((shift3D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv)))) := by
  have ht0 : 0 ≤ t := le_trans ha hat
  obtain ⟨hN_int, hNy_int⟩ := char_nu_intervalIntegrable hp ha hat hmbar hsol hy_ae hslice_ae
  have hQ_0t : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2) volume 0 t :=
    (hmild t ht0).1
  have hQ_at : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2) volume a t :=
    hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le hat]; exact Icc_subset_Icc_left ha)
  have hPNy_eq : (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
        (fun w => f τ ((shift3D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv))) =
      fun τ => ang xv.2 ^ p * Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2 := by
    ext τ; unfold Q; dsimp only
    have hsh : ((shift3D τ xv).1, xv.2) = shift3D τ xv := rfl
    rw [hsh]; ring
  have hPNy_int : IntervalIntegrable (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
        (fun w => f τ ((shift3D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv))) volume a t := by
    rw [hPNy_eq]; exact hQ_at.const_mul _
  have hP_int : IntervalIntegrable (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
      (fun w => f τ ((shift3D τ xv).1, w)) xv.2) volume a t := by
    have heq : (fun τ => ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
          (fun w => f τ ((shift3D τ xv).1, w)) xv.2) =
        fun τ => (ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
          (fun w => f τ ((shift3D τ xv).1, w)) xv.2 -
          nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv))) +
          nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv)) := by
      ext τ; ring
    rw [heq]; exact hPNy_int.add hNy_int
  have hy_eq : ∀ s ∈ Icc a t, ang xv.2 ^ p * f s (shift3D s xv) =
      ang xv.2 ^ p * f a (shift3D a xv) +
      ∫ τ in a..s, (ang xv.2 ^ p * Qplus (fun w => f τ ((shift3D τ xv).1, w))
        (fun w => f τ ((shift3D τ xv).1, w)) xv.2 -
        nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2 * (ang xv.2 ^ p * f τ (shift3D τ xv))) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans ha hs.1
    have hms := (hmild s hs0).2
    have hma := (hmild a ha).2
    have hQ_0a : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2) volume 0 a :=
      hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le ha]; exact Icc_subset_Icc_right hat)
    have hQ_as : IntervalIntegrable (fun τ => Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2) volume a s :=
      hQ_0t.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le hs.1]; exact Icc_subset_Icc ha hs.2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hQ_0a hQ_as
    have hdiff : f s (shift3D s xv) = f a (shift3D a xv) +
        ∫ τ in a..s, Q (fun u => f τ ((shift3D τ xv).1, u)) xv.2 := by linarith
    rw [hPNy_eq, intervalIntegral.integral_const_mul, hdiff]; ring
  exact ⟨hN_int, hNy_int, hP_int, hy_eq⟩


/-- Loss rate `ν_f(τ, x + τ v, v)` along characteristic `xv`. -/
noncomputable def nuChar (f : ℝ → Torus3 × Vec3 → ℝ) (xv : Torus3 × Vec3) (τ : ℝ) : ℝ :=
  nu (fun w => f τ ((shift3D τ xv).1, w)) xv.2

/-- Explicit Duhamel iteration step with frozen loss rate `ν_f` and gain `Q⁺(h, h)`. -/
noncomputable def duhamelStep (f h : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) (xv : Torus3 × Vec3) : ℝ :=
  if 0 ≤ t then
    let yv := shift3D (-t) xv
    f 0 yv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f yv τ)) +
    ∫ s in Icc (0 : ℝ) t,
      Real.exp (-(∫ τ in Icc s t, nuChar f yv τ)) *
        Qplus (fun w => h s ((shift3D s yv).1, w)) (fun w => h s ((shift3D s yv).1, w)) yv.2
  else 0

/-- Measurability of a parameter-dependent set integral over `Icc (a x) (b x)`. -/
lemma measurable_setIntegral_Icc {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} {F : α × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hF : Measurable F) :
    Measurable (fun x : α => ∫ τ in Icc (a x) (b x), F (x, τ)) := by
  have hrew : (fun x : α => ∫ τ in Icc (a x) (b x), F (x, τ)) =
      fun x => ∫ τ : ℝ, ({p : α × ℝ | a p.1 ≤ p.2 ∧ p.2 ≤ b p.1}).indicator F (x, τ) := by
    ext x
    rw [← integral_indicator measurableSet_Icc]
    congr 1
  rw [hrew]
  have hS : MeasurableSet {p : α × ℝ | a p.1 ≤ p.2 ∧ p.2 ≤ b p.1} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  exact (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `s ↦ Q⁺(u(s), u(s))(x + s v₁, v)` along a fixed characteristic `xv`. -/
lemma measurable_Qplus_along_char {u : ℝ → Torus3 × Vec3 → ℝ}
    (hu : Measurable (Function.uncurry u)) (xv : Torus3 × Vec3) :
    Measurable (fun s : ℝ => Qplus (fun w => u s ((shift3D s xv).1, w))
      (fun w => u s ((shift3D s xv).1, w)) xv.2) := by
  unfold Qplus
  have hs : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.1.1) := measurable_fst.comp measurable_fst
  have hw : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.1.2) := measurable_snd.comp measurable_fst
  have hσ : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.2.1) := continuous_subtypeVal.measurable.comp measurable_snd
  have hx : Measurable (fun p : (ℝ × Vec3) × Sphere2 => (shift3D p.1.1 xv).1) :=
    (measurable_shift3D_x xv).comp hs
  have hvpost : Measurable (fun p : (ℝ × Vec3) × Sphere2 => vPost xv.2 p.1.2 p.2.1) := by
    unfold vPost
    exact ((measurable_const.add hw).const_smul (1 / 2 : ℝ)).add
      (((measurable_const.sub hw).norm.div_const 2).smul hσ)
  have hwpost : Measurable (fun p : (ℝ × Vec3) × Sphere2 => wPost xv.2 p.1.2 p.2.1) := by
    unfold wPost
    exact ((measurable_const.add hw).const_smul (1 / 2 : ℝ)).sub
      (((measurable_const.sub hw).norm.div_const 2).smul hσ)
  have hm1 : Measurable (fun p : (ℝ × Vec3) × Sphere2 =>
      ‖xv.2 - p.1.2‖ * (u p.1.1 ((shift3D p.1.1 xv).1, vPost xv.2 p.1.2 p.2.1) *
        u p.1.1 ((shift3D p.1.1 xv).1, wPost xv.2 p.1.2 p.2.1))) :=
    (measurable_const.sub hw).norm.mul
      ((hu.comp (hs.prodMk (hx.prodMk hvpost))).mul (hu.comp (hs.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

/-- Measurability of `s ↦ exp(-∫_s^t ν_f(τ, x + τ v, v) dτ)` along a fixed characteristic `xv`. -/
lemma measurable_exp_neg_nuChar_tail {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (xv : Torus3 × Vec3) (t : ℝ) :
    Measurable (fun s : ℝ => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) := by
  have hnu_m : Measurable (fun p : ℝ × ℝ => nuChar f xv p.2) :=
    (measurable_nu_along_char hf xv).comp measurable_snd
  exact Real.continuous_exp.measurable.comp
    (measurable_setIntegral_Icc measurable_id (measurable_const (a := t)) hnu_m).neg

/-- Joint measurability of `duhamelStep f h`. -/
lemma measurable_duhamelStep {f h : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (duhamelStep f h)) := by
  have hy : Measurable (fun q : ℝ × (Torus3 × Vec3) => shift3D (-q.1) q.2) :=
    measurable_shift3D.comp (measurable_fst.neg.prodMk measurable_snd)
  have hnu_joint : Measurable (fun p : (ℝ × (Torus3 × Vec3)) × ℝ => nuChar f (shift3D (-p.1.1) p.1.2) p.2) := by
    have hm_nu := measurable_nu_spatial hf
    have harg : Measurable (fun p : (ℝ × (Torus3 × Vec3)) × ℝ =>
        (p.2, shift3D p.2 (shift3D (-p.1.1) p.1.2))) :=
      measurable_snd.prodMk (measurable_shift3D.comp (measurable_snd.prodMk (hy.comp measurable_fst)))
    exact hm_nu.comp harg
  have hE0 : Measurable (fun q : ℝ × (Torus3 × Vec3) =>
      ∫ τ in Icc (0 : ℝ) q.1, nuChar f (shift3D (-q.1) q.2) τ) :=
    measurable_setIntegral_Icc measurable_const measurable_fst hnu_joint
  have hEst : Measurable (fun p : (ℝ × (Torus3 × Vec3)) × ℝ =>
      ∫ τ in Icc p.2 p.1.1, nuChar f (shift3D (-p.1.1) p.1.2) τ) := by
    have hnu3 : Measurable (fun r : ((ℝ × (Torus3 × Vec3)) × ℝ) × ℝ =>
        nuChar f (shift3D (-r.1.1.1) r.1.1.2) r.2) :=
      hnu_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact measurable_setIntegral_Icc measurable_snd (measurable_fst.comp measurable_fst) hnu3
  have hQ_joint : Measurable (fun p : (ℝ × (Torus3 × Vec3)) × ℝ =>
      Qplus (fun w => h p.2 ((shift3D p.2 (shift3D (-p.1.1) p.1.2)).1, w))
            (fun w => h p.2 ((shift3D p.2 (shift3D (-p.1.1) p.1.2)).1, w))
            (shift3D (-p.1.1) p.1.2).2) := by
    have hm_Q := measurable_Qplus_spatial hh hh
    have harg : Measurable (fun p : (ℝ × (Torus3 × Vec3)) × ℝ =>
        (p.2, shift3D p.2 (shift3D (-p.1.1) p.1.2))) :=
      measurable_snd.prodMk (measurable_shift3D.comp (measurable_snd.prodMk (hy.comp measurable_fst)))
    exact hm_Q.comp harg
  have hint : Measurable (fun q : ℝ × (Torus3 × Vec3) =>
      ∫ s in Icc (0 : ℝ) q.1,
        Real.exp (-(∫ τ in Icc s q.1, nuChar f (shift3D (-q.1) q.2) τ)) *
          Qplus (fun w => h s ((shift3D s (shift3D (-q.1) q.2)).1, w))
                (fun w => h s ((shift3D s (shift3D (-q.1) q.2)).1, w))
                (shift3D (-q.1) q.2).2) :=
    measurable_setIntegral_Icc measurable_const measurable_fst
      ((Real.continuous_exp.measurable.comp hEst.neg).mul hQ_joint)
  have hf0 : Measurable (fun q : ℝ × (Torus3 × Vec3) => f 0 (shift3D (-q.1) q.2)) :=
    (measurable_curry_left hf 0).comp hy
  have hmain : Measurable (fun q : ℝ × (Torus3 × Vec3) =>
      f 0 (shift3D (-q.1) q.2) * Real.exp (-(∫ τ in Icc (0 : ℝ) q.1, nuChar f (shift3D (-q.1) q.2) τ)) +
      ∫ s in Icc (0 : ℝ) q.1,
        Real.exp (-(∫ τ in Icc s q.1, nuChar f (shift3D (-q.1) q.2) τ)) *
          Qplus (fun w => h s ((shift3D s (shift3D (-q.1) q.2)).1, w))
                (fun w => h s ((shift3D s (shift3D (-q.1) q.2)).1, w))
                (shift3D (-q.1) q.2).2) :=
    (hf0.mul (Real.continuous_exp.measurable.comp hE0.neg)).add hint
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hmain measurable_const

/-- Evaluation of `duhamelStep` along a characteristic `shift3D t xv` (`t ≥ 0`). -/
lemma duhamelStep_shift3D (f h : ℝ → Torus3 × Vec3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (xv : Torus3 × Vec3) :
    duhamelStep f h t (shift3D t xv) =
      f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) +
      ∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
          Qplus (fun w => h s ((shift3D s xv).1, w)) (fun w => h s ((shift3D s xv).1, w)) xv.2 := by
  unfold duhamelStep
  simp only [ht, ite_true]
  have hinv : shift3D (-t) (shift3D t xv) = xv := by
    rw [shift3D_add, add_neg_cancel, shift3D_zero]
  simp only [hinv]

/-- Nonnegativity of `duhamelStep f h` when `f 0 ≥ 0` and `h ≥ 0` on `[0, ∞)`. -/
lemma duhamelStep_nonneg {f h : ℝ → Torus3 × Vec3 → ℝ}
    (hf0 : ∀ xv, 0 ≤ f 0 xv) (hh : ∀ s ≥ 0, ∀ xv, 0 ≤ h s xv) (t : ℝ) (xv : Torus3 × Vec3) :
    0 ≤ duhamelStep f h t xv := by
  unfold duhamelStep
  split_ifs with ht
  · refine add_nonneg (mul_nonneg (hf0 _) (Real.exp_pos _).le) ?_
    refine setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hh s hs.1 _) (hh s hs.1 _)))
  · exact le_rfl

/-- Clamped monotone Duhamel iterates `g₀ = 0`, `g_{n+1} = min(duhamelStep f g_n, f)`. -/
noncomputable def gIter (f : ℝ → Torus3 × Vec3 → ℝ) : ℕ → ℝ → Torus3 × Vec3 → ℝ
  | 0, _, _ => 0
  | n + 1, t, xv => min (duhamelStep f (gIter f n) t xv) (f t xv)

/-- Pointwise extended-real supremum limit `g(t, xv) = (⨆ n, ofReal (gIter f n t xv)).toReal`. -/
noncomputable def gLim (f : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) (xv : Torus3 × Vec3) : ℝ :=
  (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)).toReal

lemma measurable_gIter {f : ℝ → Torus3 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    ∀ n : ℕ, Measurable (Function.uncurry (gIter f n))
  | 0 => measurable_const
  | n + 1 => (measurable_duhamelStep hf (measurable_gIter hf n)).min hf

lemma measurable_gLim {f : ℝ → Torus3 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (gLim f)) :=
  ENNReal.measurable_toReal.comp
    (Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (measurable_gIter hf n))

lemma gIter_nonneg_le {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv) :
    ∀ n : ℕ, ∀ t ≥ 0, ∀ xv, 0 ≤ gIter f n t xv ∧ gIter f n t xv ≤ f t xv
  | 0, t, ht, xv => ⟨le_rfl, hf_nn t ht xv⟩
  | n + 1, t, ht, xv => by
      have ih := gIter_nonneg_le hf_nn n
      refine ⟨le_min (duhamelStep_nonneg (hf_nn 0 le_rfl) (fun s hs yv => (ih s hs yv).1) t xv) (hf_nn t ht xv),
        min_le_right _ _⟩

lemma gLim_nonneg_le {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv) {t : ℝ} (ht : 0 ≤ t) (xv : Torus3 × Vec3) :
    0 ≤ gLim f t xv ∧ gLim f t xv ≤ f t xv := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)) ≤ ENNReal.ofReal (f t xv) :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (gIter_nonneg_le hf_nn n t ht xv).2
  simpa [gLim, ENNReal.toReal_ofReal (hf_nn t ht xv)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup

/-- Good characteristic set for `f` (with uniform `‖f(t)‖₁₂ ≤ M`): along a.e. `xv`,
slices are bounded on every `[0, N]` and `f` satisfies the exact Duhamel identity for all `t ≥ 0`. -/
lemma ae_char_duhamel_f {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal M) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      (∀ N : ℕ, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        weightedSupENNVel 12 (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal M) ∧
      (∀ t ≥ 0, IntervalIntegrable (nuChar f xv) volume 0 t ∧
        IntervalIntegrable (fun s => Qplus (fun w => f s ((shift3D s xv).1, w))
          (fun w => f s ((shift3D s xv).1, w)) xv.2) volume 0 t ∧
        f t (shift3D t xv) = duhamelStep f f t (shift3D t xv)) := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  have hnat : ∀ N : ℕ, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ang xv.2 ^ (12 : ℝ) * f s (shift3D s xv) ≤ M) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        weightedSupENNVel 12 (fun w => f s ((shift3D s xv).1, w)) ≤ ENNReal.ofReal M) :=
    fun N => ae_char_slice_mbar hp12 le_rfl (Nat.cast_nonneg N) hM hsol
      (fun s hs => hf_unif s hs.1)
  rw [← ae_all_iff] at hnat
  filter_upwards [hsol.mild_eq, hnat] with xv hmild hN
  refine ⟨fun N => (hN N).2, fun t ht => ?_⟩
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
  have hy_ae := ae_restrict_of_ae_restrict_of_subset hsub (hN N).1
  have hsl_ae := ae_restrict_of_ae_restrict_of_subset hsub (hN N).2
  obtain ⟨hN_int, hNy_int, hP_int, _⟩ :=
    char_intervalIntegrable_of_mbar hp12 le_rfl ht hM hsol hmild hy_ae hsl_ae
  have hang_pos12 : 0 < ang xv.2 ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos xv.2) 12
  have hPf_int : IntervalIntegrable (fun s => Qplus (fun w => f s ((shift3D s xv).1, w))
      (fun w => f s ((shift3D s xv).1, w)) xv.2) volume 0 t := by
    have h1 := hP_int.const_mul (ang xv.2 ^ (12 : ℝ))⁻¹
    convert h1 using 1; ext s; field_simp [hang_pos12.ne']
  have hNf_int : IntervalIntegrable (fun s => nuChar f xv s * f s (shift3D s xv)) volume 0 t := by
    have h1 := hNy_int.const_mul (ang xv.2 ^ (12 : ℝ))⁻¹
    convert h1 using 1; ext s; unfold nuChar; field_simp [hang_pos12.ne']
  have hf_ac : ∀ s ∈ Icc (0 : ℝ) t, f s (shift3D s xv) = f 0 (shift3D 0 xv) +
      ∫ τ in (0 : ℝ)..s, (Qplus (fun w => f τ ((shift3D τ xv).1, w))
        (fun w => f τ ((shift3D τ xv).1, w)) xv.2 - nuChar f xv τ * f τ (shift3D τ xv)) := by
    intro s hs
    rw [shift3D_zero, (hmild s hs.1).2]
    congr 1; refine intervalIntegral.integral_congr fun τ _ => ?_
    unfold Q nuChar; dsimp only
    have hsh : ((shift3D τ xv).1, xv.2) = shift3D τ xv := rfl
    rw [hsh]; ring
  have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
  have hduh := duhamel_eq_ac (y := fun s => f s (shift3D s xv)) (N := nuChar f xv)
    ht hN_nn hN_int hPf_int hNf_int hf_ac
  rw [shift3D_zero] at hduh
  rw [duhamelStep_shift3D f f ht xv]
  exact ⟨hN_int, hPf_int, hduh⟩

/-- Along a.e. characteristic `xv`, for every `N : ℕ` and a.e. `s ∈ [0, N]`,
`Q⁺(h₁(s)) ≤ Q⁺(h₂(s))` whenever `0 ≤ h₁ ≤ᵐ h₂ ≤ f`. -/
lemma ae_char_Qplus_mono {M : ℝ}
    {f h1 h2 : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal M)
    (hm1 : Measurable (Function.uncurry h1)) (hm2 : Measurable (Function.uncurry h2))
    (hb1 : ∀ s ≥ 0, ∀ xv, 0 ≤ h1 s xv ∧ h1 s xv ≤ f s xv)
    (hb2 : ∀ s ≥ 0, ∀ xv, 0 ≤ h2 s xv ∧ h2 s xv ≤ f s xv)
    (hle : ∀ s ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, h1 s xv ≤ h2 s xv) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ N : ℕ, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
      Qplus (fun w => h1 s ((shift3D s xv).1, w)) (fun w => h1 s ((shift3D s xv).1, w)) xv.2 ≤
      Qplus (fun w => h2 s ((shift3D s xv).1, w)) (fun w => h2 s ((shift3D s xv).1, w)) xv.2 := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  rw [ae_all_iff]
  intro N
  have hQ1 := measurable_Qplus_spatial hm1 hm1
  have hQ2 := measurable_Qplus_spatial hm2 hm2
  refine ae_time_of_forall_ae_space
    (fun q : ℝ × (Torus3 × Vec3) =>
      Qplus (fun w => h1 q.1 ((shift3D q.1 q.2).1, w)) (fun w => h1 q.1 ((shift3D q.1 q.2).1, w)) q.2.2 ≤
      Qplus (fun w => h2 q.1 ((shift3D q.1 q.2).1, w)) (fun w => h2 q.1 ((shift3D q.1 q.2).1, w)) q.2.2) ?_ ?_
  · exact measurableSet_le
      (hQ1.comp (measurable_fst.prodMk measurable_shift3D))
      (hQ2.comp (measurable_fst.prodMk measurable_shift3D))
  · intro s hs
    let S : Set (Torus3 × Vec3) := {yv | ¬ (
      Qplus (fun w => h1 s (yv.1, w)) (fun w => h1 s (yv.1, w)) yv.2 ≤
      Qplus (fun w => h2 s (yv.1, w)) (fun w => h2 s (yv.1, w)) yv.2)}
    have hS_m : MeasurableSet S :=
      (measurableSet_le (hQ1.comp (measurable_const (a := s) |>.prodMk measurable_id))
        (hQ2.comp (measurable_const (a := s) |>.prodMk measurable_id))).compl
    let indS : Torus3 × Vec3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
    have hind_m : Measurable indS := measurable_const.indicator hS_m
    have hprod : ∀ᵐ yv : Torus3 × Vec3 ∂volume,
        Qplus (fun w => h1 s (yv.1, w)) (fun w => h1 s (yv.1, w)) yv.2 ≤
        Qplus (fun w => h2 s (yv.1, w)) (fun w => h2 s (yv.1, w)) yv.2 := by
      rw [ae_iff]
      have hvol : (volume : Measure (Torus3 × Vec3)) S = ∫⁻ yv : Torus3 × Vec3, indS yv :=
        (lintegral_indicator_one hS_m).symm
      change (volume : Measure (Torus3 × Vec3)) S = 0
      rw [hvol, Measure.volume_eq_prod, MeasureTheory.lintegral_prod indS hind_m.aemeasurable,
          lintegral_eq_zero_iff (hind_m.lintegral_prod_right' (ν := volume))]
      have hle_prod : ∀ᵐ y : Torus3 ∂volume, ∀ᵐ w : Vec3 ∂volume, h1 s (y, w) ≤ h2 s (y, w) := by
        have h0 := hle s hs.1
        rw [Measure.volume_eq_prod] at h0
        exact Measure.ae_ae_of_ae_prod h0
      filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1), hle_prod] with y hfy hley
      have hbd_of : ∀ (u : ℝ → Torus3 × Vec3 → ℝ), (∀ xv, 0 ≤ u s xv ∧ u s xv ≤ f s xv) →
          weightedSupENNVel 12 (fun w => u s (y, w)) < ⊤ := fun u hu =>
        lt_of_le_of_lt (le_trans (essSup_mono_ae (Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal (by
          rw [abs_of_nonneg (hu (y, w)).1, abs_of_nonneg (hsol.nonneg s hs.1 (y, w))]
          exact mul_le_mul_of_nonneg_left (hu (y, w)).2 (Real.rpow_nonneg (ang_pos w).le 12)))) hfy)
          ENNReal.ofReal_lt_top
      have hQm := Qplus_mono_ae hp12 (measurable_slice_vel hm1 s y) (measurable_slice_vel hm2 s y)
        (fun w => (hb1 s hs.1 (y, w)).1) (fun w => (hb2 s hs.1 (y, w)).1)
        (hbd_of h1 (hb1 s hs.1)) (hbd_of h2 (hb2 s hs.1)) hley
      change ∫⁻ v : Vec3, indS (y, v) = 0
      have hm_y : Measurable (fun v : Vec3 => indS (y, v)) :=
        hind_m.comp (measurable_const (a := y) |>.prodMk measurable_id)
      rw [lintegral_eq_zero_iff hm_y]
      filter_upwards [hQm] with v hv
      have hnot : (y, v) ∉ S := fun hb => hb hv
      simp [indS, Set.indicator_of_notMem hnot]
    filter_upwards [(shift3D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
    exact hxv

/-- Monotonicity of `duhamelStep` along a.e. characteristic simultaneously for all `t ≥ 0`. -/
lemma ae_char_duhamel_mono {M : ℝ} (hM : 0 ≤ M)
    {f h1 h2 : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal M)
    (hm1 : Measurable (Function.uncurry h1)) (hm2 : Measurable (Function.uncurry h2))
    (hb1 : ∀ s ≥ 0, ∀ xv, 0 ≤ h1 s xv ∧ h1 s xv ≤ f s xv)
    (hb2 : ∀ s ≥ 0, ∀ xv, 0 ≤ h2 s xv ∧ h2 s xv ≤ f s xv)
    (hle : ∀ s ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, h1 s xv ≤ h2 s xv) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
      duhamelStep f h1 t (shift3D t xv) ≤ duhamelStep f h2 t (shift3D t xv) := by
  filter_upwards [ae_char_duhamel_f hM hsol hf_unif,
                  ae_char_Qplus_mono hsol hf_unif hm1 hm2 hb1 hb2 hle,
                  ae_char_Qplus_mono hsol hf_unif hm1 hsol.meas hb1
                    (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
                    (fun s hs => Eventually.of_forall fun xv => (hb1 s hs xv).2),
                  ae_char_Qplus_mono hsol hf_unif hm2 hsol.meas hb2
                    (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
                    (fun s hs => Eventually.of_forall fun xv => (hb2 s hs xv).2)]
    with xv hcf h12 h1f h2f
  intro t ht
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
  have hPf_int : IntegrableOn (fun s => Qplus (fun w => f s ((shift3D s xv).1, w))
      (fun w => f s ((shift3D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
  have hm_exp : Measurable (fun s : ℝ => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) :=
    measurable_exp_neg_nuChar_tail hsol.meas xv t
  have hint_of : ∀ (u : ℝ → Torus3 × Vec3 → ℝ), Measurable (Function.uncurry u) →
      (∀ s ≥ 0, ∀ yv, 0 ≤ u s yv ∧ u s yv ≤ f s yv) →
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
        Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2 ≤
        Qplus (fun w => f s ((shift3D s xv).1, w)) (fun w => f s ((shift3D s xv).1, w)) xv.2) →
      IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
        Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2)
        (Icc (0 : ℝ) t) volume := by
    intro u hmu hbu huf
    have hm_Qu := measurable_Qplus_along_char hmu xv
    refine hPf_int.mono' (hm_exp.mul hm_Qu).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, huf] with s hs hsle
    have hQnn : 0 ≤ Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2 :=
      integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hbu s hs.1 _).1 (hbu s hs.1 _).1)
    have hexp1 : Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
        integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans hs.1 hτ.1) _)))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
    calc Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
          Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2
        ≤ 1 * Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2 :=
          mul_le_mul_of_nonneg_right hexp1 hQnn
      _ = Qplus (fun w => u s ((shift3D s xv).1, w)) (fun w => u s ((shift3D s xv).1, w)) xv.2 := one_mul _
      _ ≤ Qplus (fun w => f s ((shift3D s xv).1, w)) (fun w => f s ((shift3D s xv).1, w)) xv.2 := hsle
  rw [duhamelStep_shift3D f h1 ht xv, duhamelStep_shift3D f h2 ht xv]
  refine add_le_add le_rfl (setIntegral_mono_ae_restrict
    (hint_of h1 hm1 hb1 (ae_restrict_of_ae_restrict_of_subset hsub (h1f N)))
    (hint_of h2 hm2 hb2 (ae_restrict_of_ae_restrict_of_subset hsub (h2f N))) ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h12 N)] with s hs
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

/-- Steps 1 & 2 of `thm:G`: `gIter f n` is monotone in `n` and bounded a.e. by `barrierPsi Cstar R`. -/
lemma gIter_mono_and_le_barrierPsi
    {Cstar R Cbar C4 : ℝ} (hCstar : 0 < Cstar) (hR : 1 ≤ R) (hCbar : 0 < Cbar)
    (hR_small : Cbar * Cstar * R ^ (-8 : ℝ) * C4 ≤ 1 / 4)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal (Cstar / 2))
    (hf0_half : ∀ᵐ xv : Torus3 × Vec3 ∂volume, f 0 xv ≤ (1 / 2 : ℝ) * barrierPsi Cstar R xv.2)
    (hloss_ae : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      ∀ t ≥ 0, (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) ≤ C4)
    (hbar_R : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) → (∀ v, h v ≤ barrierPsi Cstar R v) →
      ∀ v : Vec3, R ≤ ‖v‖ →
        Qplus h h v ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
          Cbar * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) :
    (∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, gIter f n t xv ≤ gIter f (n + 1) t xv) ∧
    (∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, gLim f t xv ≤ barrierPsi Cstar R xv.2) := by
  have hR_pos : 0 < R := by linarith
  let Ψ : Vec3 → ℝ := barrierPsi Cstar R
  have hΨ_meas : Measurable Ψ := measurable_barrierPsi Cstar R
  have hΨ_nn : ∀ v : Vec3, 0 ≤ Ψ v := fun v => barrierPsi_nonneg hCstar.le hR_pos v
  have hgIter_mono : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      gIter f n t xv ≤ gIter f (n + 1) t xv := by
    intro n
    induction n with
    | zero =>
      intro t ht
      exact Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg 1 t ht xv).1
    | succ n ih =>
      intro t ht
      have hstep := ae_char_duhamel_mono (by positivity) hsol hf_unif
        (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas (n + 1))
        (gIter_nonneg_le hsol.nonneg n) (gIter_nonneg_le hsol.nonneg (n + 1)) ih
      have hsh : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
          gIter f (n + 1) t (shift3D t xv) ≤ gIter f (n + 2) t (shift3D t xv) := by
        filter_upwards [hstep] with xv hxv
        exact min_le_min_right _ (hxv t ht)
      filter_upwards [(shift3D_measurePreserving (-t)).quasiMeasurePreserving.ae hsh] with xv hxv
      have hinv : shift3D t (shift3D (-t) xv) = xv := by rw [shift3D_add, neg_add_cancel, shift3D_zero]
      simpa [hinv] using hxv
  have hgIter_le_Ψ : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      gIter f n t xv ≤ Ψ xv.2 := by
    intro n
    induction n with
    | zero =>
      intro t _
      exact Eventually.of_forall fun xv => hΨ_nn xv.2
    | succ n ih =>
      intro t ht
      let h : ℝ → Torus3 × Vec3 → ℝ := fun s xv => min (gIter f n s xv) (Ψ xv.2)
      have hh_meas : Measurable (Function.uncurry h) :=
        (measurable_gIter hsol.meas n).min (hΨ_meas.comp (measurable_snd.comp measurable_snd))
      have hh_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ h s xv ∧ h s xv ≤ f s xv := fun s hs xv =>
        ⟨le_min (gIter_nonneg_le hsol.nonneg n s hs xv).1 (hΨ_nn xv.2),
         le_trans (min_le_left _ _) (gIter_nonneg_le hsol.nonneg n s hs xv).2⟩
      have hgn_le_h : ∀ s ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, gIter f n s xv ≤ h s xv := fun s hs => by
        filter_upwards [ih s hs] with xv hxv; exact le_min le_rfl hxv
      have hQ_le_h := ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hh_meas
        (gIter_nonneg_le hsol.nonneg n) hh_bd hgn_le_h
      have hQ_le_f := ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hsol.meas
        (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
        (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
      have hf_t_poly : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
          ang xv.2 ^ (12 : ℝ) * f t (shift3D t xv) ≤ Cstar / 2 := by
        have h1 : ∀ᵐ yv : Torus3 × Vec3 ∂volume, ang yv.2 ^ (12 : ℝ) * f t yv ≤ Cstar / 2 := by
          filter_upwards [ae_le_essSup (f := fun yv : Torus3 × Vec3 => ENNReal.ofReal (ang yv.2 ^ (12 : ℝ) * |f t yv|)) (μ := volume)]
            with yv hyv
          rw [abs_of_nonneg (hsol.nonneg t ht yv)] at hyv
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans hyv (hf_unif t ht))
        filter_upwards [(shift3D_measurePreserving t).quasiMeasurePreserving.ae h1] with xv hxv
        simpa [shift3D] using hxv
      obtain ⟨N, hNt⟩ := exists_nat_ge t
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
      have hsh : ∀ᵐ xv : Torus3 × Vec3 ∂volume, gIter f (n + 1) t (shift3D t xv) ≤ Ψ xv.2 := by
        filter_upwards [ae_char_duhamel_f (by positivity) hsol hf_unif,
                        hloss_ae, hf0_half, hf_t_poly, hQ_le_h, hQ_le_f]
          with xv hcf hloss h0 hpoly hQh hQf
        by_cases hv : ‖xv.2‖ ≤ R
        · have h1 : gIter f (n + 1) t (shift3D t xv) ≤ f t (shift3D t xv) := min_le_right _ _
          have hpos12 : 0 < ang xv.2 ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos xv.2) 12
          have h2 : f t (shift3D t xv) ≤ (Cstar / 2) * ang xv.2 ^ (-12 : ℝ) := by
            rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos12, mul_comm]; exact hpoly
          dsimp only [Ψ]; unfold barrierPsi; simp only [hv, ite_true]
          have hnn : 0 ≤ Cstar * ang xv.2 ^ (-12 : ℝ) := mul_nonneg hCstar.le (Real.rpow_nonneg (ang_pos xv.2).le _)
          linarith
        · push Not at hv
          have hN_int : IntervalIntegrable (nuChar f xv) volume 0 t := (hcf.2 t ht).1
          have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
            integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
          have hPf_int : IntegrableOn (fun s => Qplus (fun w => f s ((shift3D s xv).1, w))
              (fun w => f s ((shift3D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
          have hm_exp := measurable_exp_neg_nuChar_tail hsol.meas xv t
          have hQn_int : IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
              Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                    (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume := by
            have hm_Q := measurable_Qplus_along_char (measurable_gIter hsol.meas n) xv
            refine hPf_int.mono' (hm_exp.mul hm_Q).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
                            ae_restrict_of_ae_restrict_of_subset hsub (hQf N)] with s hs hle
            have hQnn : 0 ≤ Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 :=
              integral_nonneg fun w => integral_nonneg fun σ =>
                mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n s hs.1 _).1
                  (gIter_nonneg_le hsol.nonneg n s hs.1 _).1)
            have hexp1 : Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
                hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩))
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
            calc Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
                  Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                        (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2
                ≤ 1 * _ := mul_le_mul_of_nonneg_right hexp1 hQnn
              _ = _ := one_mul _
              _ ≤ _ := hle
          have h1_int : IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s)
              (Icc (0 : ℝ) t) volume := by
            have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
            refine hN_on.mono' (hm_exp.mul (measurable_nu_along_char hsol.meas xv)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have hexp1 : Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
                hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩))
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hN_nn s hs))]
            nlinarith [hN_nn s hs]
          have h2_int : IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) (Icc (0 : ℝ) t) volume := by
            refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
              hm_exp.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
              hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩))
          have hbar_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
              Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
                Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                      (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
              ((1 / 2 : ℝ) * Ψ xv.2) * (Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s) +
              (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) := by
            filter_upwards [ae_restrict_mem measurableSet_Icc,
                            ae_restrict_of_ae_restrict_of_subset hsub (hQh N),
                            ae_restrict_of_ae_restrict_of_subset hsub (hcf.1 N)] with s hs hqle hfs_bd
            have hbar_s := hbar_R (fun w => h s ((shift3D s xv).1, w))
              (measurable_slice_vel hh_meas s (shift3D s xv).1)
              (fun w => (hh_bd s hs.1 _).1) (fun w => min_le_right _ _) xv.2 hv.le
            have hnu_le : nu (fun w => h s ((shift3D s xv).1, w)) xv.2 ≤ nuChar f xv s := by
              have hdom : Integrable (fun w : Vec3 => (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ))) volume :=
                (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 12 - 1)).const_mul _
              have hf_ae : ∀ᵐ w : Vec3 ∂volume,
                  ‖xv.2 - w‖ * f s ((shift3D s xv).1, w) ≤ (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ)) := by
                filter_upwards [ae_le_essSup (f := fun w : Vec3 =>
                    ENNReal.ofReal (ang w ^ (12 : ℝ) * |f s ((shift3D s xv).1, w)|)) (μ := volume)] with w hw
                rw [abs_of_nonneg (hsol.nonneg s hs.1 _)] at hw
                have h1 : ang w ^ (12 : ℝ) * f s ((shift3D s xv).1, w) ≤ Cstar / 2 :=
                  (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans hw hfs_bd)
                have hfw : f s ((shift3D s xv).1, w) ≤ (Cstar / 2) * ang w ^ (-12 : ℝ) := by
                  have hpos : 0 < ang w ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos w) 12
                  rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
                have hang1 : ang w * ang w ^ (-12 : ℝ) = ang w ^ (-(12 - 1 : ℝ)) := by
                  rw [← Real.rpow_one_add' (ang_pos w).le (by norm_num)]; norm_num
                calc ‖xv.2 - w‖ * f s ((shift3D s xv).1, w)
                    ≤ (2 * ang xv.2 * ang w) * ((Cstar / 2) * ang w ^ (-12 : ℝ)) :=
                      mul_le_mul (norm_sub_le_two_ang_mul xv.2 w) hfw (hsol.nonneg s hs.1 _)
                        (by have := ang_pos xv.2; have := ang_pos w; positivity)
                  _ = (2 * ang xv.2 * (Cstar / 2)) * (ang w * ang w ^ (-12 : ℝ)) := by ring
                  _ = (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ)) := by rw [hang1]
              have hInt_f : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * f s ((shift3D s xv).1, w)) volume := by
                refine hdom.mono' (((measurable_const.sub measurable_id).norm).mul
                  (measurable_slice_vel hsol.meas s (shift3D s xv).1)).aestronglyMeasurable ?_
                filter_upwards [hf_ae] with w hw
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg s hs.1 _))]; exact hw
              have hInt_h : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * h s ((shift3D s xv).1, w)) volume := by
                refine hInt_f.mono' (((measurable_const.sub measurable_id).norm).mul
                  (measurable_slice_vel hh_meas s (shift3D s xv).1)).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh_bd s hs.1 _).1)]
                exact mul_le_mul_of_nonneg_left (hh_bd s hs.1 _).2 (norm_nonneg _)
              exact integral_mono hInt_h hInt_f fun w => mul_le_mul_of_nonneg_left (hh_bd s hs.1 _).2 (norm_nonneg _)
            have hQ_comb : Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
                (1 / 2 : ℝ) * nuChar f xv s * Ψ xv.2 + Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2 := by
              have h1 := le_trans hqle hbar_s
              have h2 : (1 / 2 : ℝ) * nu (fun w => h s ((shift3D s xv).1, w)) xv.2 * Ψ xv.2 ≤
                  (1 / 2 : ℝ) * nuChar f xv s * Ψ xv.2 := by
                have := mul_le_mul_of_nonneg_left hnu_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
                exact mul_le_mul_of_nonneg_right this (hΨ_nn xv.2)
              linarith
            have hmul := mul_le_mul_of_nonneg_left hQ_comb (Real.exp_pos (-(∫ τ in Icc s t, nuChar f xv τ))).le
            linarith
          have hint_le : (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
              Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
                    (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2) ≤
              ((1 / 2 : ℝ) * Ψ xv.2) * (1 - Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ))) +
              (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * C4 := by
            have h1m : IntegrableOn (fun s => ((1 / 2 : ℝ) * Ψ xv.2) *
                (Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s)) (Icc (0 : ℝ) t) volume :=
              h1_int.const_mul _
            have h2m : IntegrableOn (fun s => (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) *
                Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) (Icc (0 : ℝ) t) volume :=
              h2_int.const_mul _
            have h12m : IntegrableOn (fun s =>
                ((1 / 2 : ℝ) * Ψ xv.2) * (Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s) +
                (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)))
                (Icc (0 : ℝ) t) volume := h1m.add h2m
            have hmono := setIntegral_mono_ae_restrict hQn_int h12m hbar_ae
            have hadd_eq : (∫ s in Icc (0 : ℝ) t,
                (((1 / 2 : ℝ) * Ψ xv.2) * (Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s) +
                 (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)))) =
                ((1 / 2 : ℝ) * Ψ xv.2) * (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s) +
                (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) := by
              rw [integral_add h1m h2m, integral_const_mul, integral_const_mul]
            rw [hadd_eq, integral_exp_neg_tail_mul ht hN_nn hN_int] at hmono
            have hC4_bd := hloss t ht
            have hcoeff_nn : 0 ≤ Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2 :=
              mul_nonneg (mul_nonneg (mul_nonneg hCbar.le hCstar.le) (Real.rpow_nonneg hR_pos.le _)) (hΨ_nn xv.2)
            nlinarith
          have hstep : gIter f (n + 1) t (shift3D t xv) ≤ duhamelStep f (gIter f n) t (shift3D t xv) :=
            min_le_left _ _
          rw [duhamelStep_shift3D f (gIter f n) ht xv] at hstep
          have hfirst : f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) ≤
              ((1 / 2 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) :=
            mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
          have hlast : (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * C4 ≤ (1 / 4 : ℝ) * Ψ xv.2 := by
            have h1 := mul_le_mul_of_nonneg_right hR_small (hΨ_nn xv.2)
            linarith
          have hΨnn := hΨ_nn xv.2
          linarith
      filter_upwards [(shift3D_measurePreserving (-t)).quasiMeasurePreserving.ae hsh] with xv hxv
      have hinv : shift3D t (shift3D (-t) xv) = xv := by rw [shift3D_add, neg_add_cancel, shift3D_zero]
      have hsh2 : (shift3D (-t) xv).2 = xv.2 := rfl
      simpa [hinv, hsh2] using hxv
  refine ⟨hgIter_mono, fun t ht => ?_⟩
  have hall : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ n : ℕ, gIter f n t xv ≤ Ψ xv.2 :=
    ae_all_iff.mpr fun n => hgIter_le_Ψ n t ht
  filter_upwards [hall] with xv hxv
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)) ≤ ENNReal.ofReal (Ψ xv.2) :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (hxv n)
  simpa [gLim, ENNReal.toReal_ofReal (hΨ_nn xv.2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup

/-- Step 3a of `thm:G`: the monotone limit `g = gLim f` satisfies the mild equation
`(∂_t + v₁ ∂_x) g + ν_f g = Q⁺(g, g)` along a.e. characteristic for all `t ≥ 0`. -/
lemma gLim_mild_ae {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal M)
    (hgIter_mono : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume, gIter f n t xv ≤ gIter f (n + 1) t xv) :
    ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => Qplus (fun w => gLim f s ((shift3D s xv).1, w))
        (fun w => gLim f s ((shift3D s xv).1, w)) xv.2) volume 0 t ∧
      IntervalIntegrable (fun s => nuChar f xv s * gLim f s (shift3D s xv)) volume 0 t ∧
      gLim f t (shift3D t xv) = f 0 xv +
        ∫ s in (0 : ℝ)..t, (Qplus (fun w => gLim f s ((shift3D s xv).1, w))
          (fun w => gLim f s ((shift3D s xv).1, w)) xv.2 - nuChar f xv s * gLim f s (shift3D s xv)) := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  let g : ℝ → Torus3 × Vec3 → ℝ := gLim f
  have hg_meas : Measurable (Function.uncurry g) := measurable_gLim hsol.meas
  have hg_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ g s xv ∧ g s xv ≤ f s xv := fun s hs xv => gLim_nonneg_le hsol.nonneg hs xv
  have hQ_lim_char : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ N : ℕ,
      ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        (∀ n : ℕ, Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
            (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift3D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift3D s xv).1, w)) xv.2) ∧
        (⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
            (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2)) =
          ENNReal.ofReal (Qplus (fun w => g s ((shift3D s xv).1, w))
            (fun w => g s ((shift3D s xv).1, w)) xv.2) := by
    have h1 : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ n : ℕ, ∀ N : ℕ,
        ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
          Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
            (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift3D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift3D s xv).1, w)) xv.2 :=
      ae_all_iff.mpr fun n => ae_char_Qplus_mono hsol hf_unif
        (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas (n + 1))
        (gIter_nonneg_le hsol.nonneg n) (gIter_nonneg_le hsol.nonneg (n + 1)) (hgIter_mono n)
    have h2 : ∀ N : ℕ, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
        ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
          (⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
              (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2)) =
            ENNReal.ofReal (Qplus (fun w => g s ((shift3D s xv).1, w))
              (fun w => g s ((shift3D s xv).1, w)) xv.2) := by
      intro N
      let lhsFn : ℝ × (Torus3 × Vec3) → ℝ≥0∞ := fun q =>
        ⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n q.1 (q.2.1, w))
          (fun w => gIter f n q.1 (q.2.1, w)) q.2.2)
      let rhsFn : ℝ × (Torus3 × Vec3) → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (Qplus (fun w => g q.1 (q.2.1, w)) (fun w => g q.1 (q.2.1, w)) q.2.2)
      have hlhs_m : Measurable lhsFn :=
        Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
          (measurable_Qplus_spatial (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas n))
      have hrhs_m : Measurable rhsFn := ENNReal.measurable_ofReal.comp (measurable_Qplus_spatial hg_meas hg_meas)
      refine ae_time_of_forall_ae_space
        (fun q : ℝ × (Torus3 × Vec3) => lhsFn (q.1, shift3D q.1 q.2) = rhsFn (q.1, shift3D q.1 q.2)) ?_ ?_
      · exact measurableSet_eq_fun
          (hlhs_m.comp (measurable_fst.prodMk measurable_shift3D))
          (hrhs_m.comp (measurable_fst.prodMk measurable_shift3D))
      · intro s hs
        let S : Set (Torus3 × Vec3) := {yv | ¬ (lhsFn (s, yv) = rhsFn (s, yv))}
        have hS_m : MeasurableSet S :=
          (measurableSet_eq_fun (hlhs_m.comp (measurable_const (a := s) |>.prodMk measurable_id))
            (hrhs_m.comp (measurable_const (a := s) |>.prodMk measurable_id))).compl
        let indS : Torus3 × Vec3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
        have hind_m : Measurable indS := measurable_const.indicator hS_m
        have hprod : ∀ᵐ yv : Torus3 × Vec3 ∂volume, lhsFn (s, yv) = rhsFn (s, yv) := by
          rw [ae_iff]
          have hvol : (volume : Measure (Torus3 × Vec3)) S = ∫⁻ yv : Torus3 × Vec3, indS yv :=
            (lintegral_indicator_one hS_m).symm
          change (volume : Measure (Torus3 × Vec3)) S = 0
          rw [hvol, Measure.volume_eq_prod, MeasureTheory.lintegral_prod indS hind_m.aemeasurable,
              lintegral_eq_zero_iff (hind_m.lintegral_prod_right' (ν := volume))]
          have hmono_y : ∀ᵐ y : Torus3 ∂volume, ∀ n : ℕ, ∀ᵐ w : Vec3 ∂volume,
              gIter f n s (y, w) ≤ gIter f (n + 1) s (y, w) := by
            rw [ae_all_iff]
            intro n
            have h0 := hgIter_mono n s hs.1
            rw [Measure.volume_eq_prod] at h0
            exact Measure.ae_ae_of_ae_prod h0
          filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1), hmono_y] with y hfy hmy
          have hQsup := Qplus_iSup_of_monotone_ae hp12
            (fun n => measurable_slice_vel (measurable_gIter hsol.meas n) s y)
            (measurable_slice_vel hsol.meas s y)
            (fun n w => (gIter_nonneg_le hsol.nonneg n s hs.1 (y, w)).1)
            (fun n w => (gIter_nonneg_le hsol.nonneg n s hs.1 (y, w)).2)
            (fun w => hsol.nonneg s hs.1 (y, w))
            (lt_of_le_of_lt hfy ENNReal.ofReal_lt_top) hmy
          change ∫⁻ v : Vec3, indS (y, v) = 0
          have hm_y : Measurable (fun v : Vec3 => indS (y, v)) :=
            hind_m.comp (measurable_const (a := y) |>.prodMk measurable_id)
          rw [lintegral_eq_zero_iff hm_y]
          filter_upwards [hQsup] with v hv
          have hnot : (y, v) ∉ S := fun hb => hb hv
          simp [indS, Set.indicator_of_notMem hnot]
        filter_upwards [(shift3D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
        exact hxv
    rw [← ae_all_iff] at h2
    filter_upwards [h1, h2] with xv h1x h2x
    intro N
    have h1N : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ∀ n : ℕ, Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
            (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift3D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift3D s xv).1, w)) xv.2 :=
      ae_all_iff.mpr fun n => h1x n N
    filter_upwards [h1N, h2x N] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  have hgn_le_f_duh : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ n : ℕ, ∀ t ≥ 0,
      duhamelStep f (gIter f n) t (shift3D t xv) ≤ duhamelStep f f t (shift3D t xv) :=
    ae_all_iff.mpr fun n => ae_char_duhamel_mono hM hsol hf_unif
      (measurable_gIter hsol.meas n) hsol.meas
      (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
      (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
  have hgn_mono_duh : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ n : ℕ, ∀ t ≥ 0,
      duhamelStep f (gIter f n) t (shift3D t xv) ≤ duhamelStep f (gIter f (n + 1)) t (shift3D t xv) :=
    ae_all_iff.mpr fun n => ae_char_duhamel_mono hM hsol hf_unif
      (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas (n + 1))
      (gIter_nonneg_le hsol.nonneg n) (gIter_nonneg_le hsol.nonneg (n + 1)) (hgIter_mono n)
  have hQ_g_le_f := ae_char_Qplus_mono hsol hf_unif hg_meas hsol.meas hg_bd
    (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩) (fun s hs => Eventually.of_forall fun xv => (hg_bd s hs xv).2)
  have hQ_gn_le_f : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ n : ℕ, ∀ N : ℕ,
      ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        Qplus (fun w => gIter f n s ((shift3D s xv).1, w))
          (fun w => gIter f n s ((shift3D s xv).1, w)) xv.2 ≤
        Qplus (fun w => f s ((shift3D s xv).1, w))
          (fun w => f s ((shift3D s xv).1, w)) xv.2 :=
    ae_all_iff.mpr fun n => ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hsol.meas
      (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
      (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
  filter_upwards [ae_char_duhamel_f hM hsol hf_unif,
                  hgn_le_f_duh, hgn_mono_duh, hQ_lim_char, hQ_g_le_f, hQ_gn_le_f]
    with xv hcf hle_f hmono_d hQlim hQgf hQgnf
  have hg_duh_all : ∀ s ≥ 0, g s (shift3D s xv) = duhamelStep f g s (shift3D s xv) := by
    intro s hs
    have hseq_mono : Monotone (fun n : ℕ => gIter f n s (shift3D s xv)) :=
      monotone_nat_of_le_succ fun n => by
        cases n with
        | zero => exact (gIter_nonneg_le hsol.nonneg 1 s hs _).1
        | succ m => exact min_le_min_right _ (hmono_d m s hs)
    have hseq_eq : ∀ n : ℕ, gIter f (n + 1) s (shift3D s xv) =
        duhamelStep f (gIter f n) s (shift3D s xv) := fun n => by
      dsimp only [gIter]
      exact min_eq_left (le_trans (hle_f n s hs) (hcf.2 s hs).2.2.symm.le)
    have hseq_tend : Tendsto (fun n : ℕ => gIter f (n + 1) s (shift3D s xv)) atTop
        (nhds (g s (shift3D s xv))) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (gIter f n s (shift3D s xv))) atTop
          (nhds (⨆ n : ℕ, ENNReal.ofReal (gIter f n s (shift3D s xv)))) :=
        tendsto_atTop_iSup fun m n hmn => ENNReal.ofReal_le_ofReal (hseq_mono hmn)
      have hfin : (⨆ n : ℕ, ENNReal.ofReal (gIter f n s (shift3D s xv))) ≠ ⊤ :=
        (lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (gIter_nonneg_le hsol.nonneg n s hs _).2)
          ENNReal.ofReal_lt_top).ne
      have h2 := (ENNReal.continuousAt_toReal hfin).tendsto.comp h1
      have h3 : (fun n : ℕ => (ENNReal.ofReal (gIter f n s (shift3D s xv))).toReal) =
          fun n => gIter f n s (shift3D s xv) := by
        ext n; exact ENNReal.toReal_ofReal (gIter_nonneg_le hsol.nonneg n s hs _).1
      rw [Function.comp_def, h3] at h2
      exact h2.comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hNs⟩ := exists_nat_ge s
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNs
    have hPf_on : IntegrableOn (fun r => Qplus (fun w => f r ((shift3D r xv).1, w))
        (fun w => f r ((shift3D r xv).1, w)) xv.2) (Icc (0 : ℝ) s) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp (hcf.2 s hs).2.1
    have hm_exp := measurable_exp_neg_nuChar_tail hsol.meas xv s
    have hdom : Tendsto (fun n : ℕ => ∫ r in Icc (0 : ℝ) s,
        Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
          Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
                (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2) atTop
        (nhds (∫ r in Icc (0 : ℝ) s,
          Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
            Qplus (fun w => g r ((shift3D r xv).1, w))
                  (fun w => g r ((shift3D r xv).1, w)) xv.2)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun r => Qplus (fun w => f r ((shift3D r xv).1, w)) (fun w => f r ((shift3D r xv).1, w)) xv.2)
        (fun n => (hm_exp.mul (measurable_Qplus_along_char (measurable_gIter hsol.meas n) xv)).aestronglyMeasurable)
        hPf_on ?_ ?_
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Icc,
                        ae_restrict_of_ae_restrict_of_subset hsub (hQgnf n N)] with r hr hle
        have hQnn : 0 ≤ Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
            (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n r hr.1 _).1
              (gIter_nonneg_le hsol.nonneg n r hr.1 _).1)
        have hexp1 : Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
            integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans hr.1 hτ.1) _)))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
        calc Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
              Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
                    (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2
            ≤ 1 * _ := mul_le_mul_of_nonneg_right hexp1 hQnn
          _ = _ := one_mul _
          _ ≤ _ := hle
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
                        ae_restrict_of_ae_restrict_of_subset hsub (hQlim N)] with r hr ⟨hmQ, hsupQ⟩
        have hQ_nn_n : ∀ n, 0 ≤ Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
            (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2 := fun n =>
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n r hr.1 _).1
              (gIter_nonneg_le hsol.nonneg n r hr.1 _).1)
        have hQ_nn_g : 0 ≤ Qplus (fun w => g r ((shift3D r xv).1, w))
            (fun w => g r ((shift3D r xv).1, w)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd r hr.1 _).1 (hg_bd r hr.1 _).1)
        have ht1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
            (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2)) atTop
            (nhds (ENNReal.ofReal (Qplus (fun w => g r ((shift3D r xv).1, w))
              (fun w => g r ((shift3D r xv).1, w)) xv.2))) := by
          rw [← hsupQ]
          exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hmQ n))
        have ht2 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht1
        have hrew : (fun n : ℕ => (ENNReal.ofReal (Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
            (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2)).toReal) =
            fun n => Qplus (fun w => gIter f n r ((shift3D r xv).1, w))
              (fun w => gIter f n r ((shift3D r xv).1, w)) xv.2 := by
          ext n; exact ENNReal.toReal_ofReal (hQ_nn_n n)
        rw [Function.comp_def, hrew, ENNReal.toReal_ofReal hQ_nn_g] at ht2
        exact ht2.const_mul _
    have hduh_tend : Tendsto (fun n : ℕ => duhamelStep f (gIter f n) s (shift3D s xv)) atTop
        (nhds (duhamelStep f g s (shift3D s xv))) := by
      simp_rw [duhamelStep_shift3D f _ hs xv]
      exact tendsto_const_nhds.add hdom
    simp_rw [hseq_eq] at hseq_tend
    exact tendsto_nhds_unique hseq_tend hduh_tend
  intro t ht
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
  have hPg_int : IntervalIntegrable (fun s => Qplus (fun w => g s ((shift3D s xv).1, w))
      (fun w => g s ((shift3D s xv).1, w)) xv.2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hPf_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
    have hm_Qg := measurable_Qplus_along_char hg_meas xv
    refine hPf_on.mono' hm_Qg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
                    ae_restrict_of_ae_restrict_of_subset hsub (hQgf N)] with s hs hle
    have hQnn : 0 ≤ Qplus (fun w => g s ((shift3D s xv).1, w)) (fun w => g s ((shift3D s xv).1, w)) xv.2 :=
      integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd s hs.1 _).1 (hg_bd s hs.1 _).1)
    rw [Real.norm_of_nonneg hQnn]; exact hle
  have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
  have hduh_s : ∀ s ∈ Icc (0 : ℝ) t,
      g s (shift3D s xv) = f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) s, nuChar f xv τ)) +
        ∫ r in Icc (0 : ℝ) s, Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
          Qplus (fun w => g r ((shift3D r xv).1, w)) (fun w => g r ((shift3D r xv).1, w)) xv.2 :=
    fun s hs => (hg_duh_all s hs.1).trans (duhamelStep_shift3D f g hs.1 xv)
  obtain ⟨hNg_int, hmild_g⟩ := ac_of_duhamel_eq (g := fun s => g s (shift3D s xv))
    ht hN_nn (hcf.2 t ht).1 hPg_int hduh_s
  exact ⟨hPg_int, hNg_int, hmild_g⟩

set_option maxHeartbeats 600000 in
/-- Step 3b of `thm:G`: Gronwall on `E(t) = ∫ ⟨v⟩² (f(t) - g(t))` proves `f t =ᵐ g t` for all `t ≥ 0`. -/
lemma gLim_eq_f_ae {M : ℝ} (hM0 : 0 ≤ M)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hsol : IsMild3DSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal M)
    (hg_mild_ae : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => Qplus (fun w => gLim f s ((shift3D s xv).1, w))
        (fun w => gLim f s ((shift3D s xv).1, w)) xv.2) volume 0 t ∧
      IntervalIntegrable (fun s => nuChar f xv s * gLim f s (shift3D s xv)) volume 0 t ∧
      gLim f t (shift3D t xv) = f 0 xv +
        ∫ s in (0 : ℝ)..t, (Qplus (fun w => gLim f s ((shift3D s xv).1, w))
          (fun w => gLim f s ((shift3D s xv).1, w)) xv.2 - nuChar f xv s * gLim f s (shift3D s xv))) :
    ∀ T ≥ 0, f T =ᵐ[volume] gLim f T := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  let g : ℝ → Torus3 × Vec3 → ℝ := gLim f
  have hg_meas : Measurable (Function.uncurry g) := measurable_gLim hsol.meas
  have hg_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ g s xv ∧ g s xv ≤ f s xv := fun s hs xv => gLim_nonneg_le hsol.nonneg hs xv
  intro T hT
  let d : ℝ → Torus3 × Vec3 → ℝ := fun t xv => f t xv - g t xv
  have hd_meas : Measurable (Function.uncurry d) := hsol.meas.sub hg_meas
  have hd_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ d t xv := fun t ht xv => sub_nonneg.mpr (hg_bd t ht xv).2
  let E : ℝ → ℝ := fun t => ∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * d t xv
  have hE_meas : Measurable E :=
    (((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul hd_meas).stronglyMeasurable.integral_prod_right.measurable
  let Ip2 : ℝ := ∫ v : Vec3, ang v ^ (-(12 - 2 : ℝ))
  let B : ℝ := M * Ip2
  have hB0 : 0 ≤ B := mul_nonneg hM0 (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  have hd_int : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus3 × Vec3 => ang xv.2 ^ 2 * d s xv) volume ∧ E s ≤ B := by
    intro s hs
    have hdom : Integrable (fun xv : Torus3 × Vec3 => M * ang xv.2 ^ (-(12 - 2 : ℝ))) volume := by
      rw [Measure.volume_eq_prod]
      have h1 := (integrable_const (1 : ℝ) : Integrable (fun _ : Torus3 => (1 : ℝ)) volume).mul_prod
        (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 12 - 2))
      simpa using h1.const_mul M
    have hfs_ae : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ (12 : ℝ) * f s xv ≤ M := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ (12 : ℝ) * |f s xv|)) (μ := volume)]
        with xv hxv
      rw [abs_of_nonneg (hsol.nonneg s hs.1 xv)] at hxv
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hf_unif s hs.1))
    have hpt : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ 2 * d s xv ≤ M * ang xv.2 ^ (-(12 - 2 : ℝ)) := by
      filter_upwards [hfs_ae] with xv hfx
      have hpos : 0 < ang xv.2 ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos xv.2) 12
      have h1 : f s xv ≤ M * ang xv.2 ^ (-12 : ℝ) := by
        rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hfx
      have h2 : d s xv ≤ M * ang xv.2 ^ (-12 : ℝ) := by dsimp [d]; linarith [(hg_bd s hs.1 xv).1]
      have hang2 : ang xv.2 ^ 2 * ang xv.2 ^ (-12 : ℝ) = ang xv.2 ^ (-(12 - 2 : ℝ)) := by
        rw [← Real.rpow_natCast (ang xv.2) 2, ← Real.rpow_add (ang_pos xv.2)]; norm_num
      calc ang xv.2 ^ 2 * d s xv ≤ ang xv.2 ^ 2 * (M * ang xv.2 ^ (-12 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = M * (ang xv.2 ^ 2 * ang xv.2 ^ (-12 : ℝ)) := by ring
        _ = M * ang xv.2 ^ (-(12 - 2 : ℝ)) := by rw [hang2]
    have hint_s : Integrable (fun xv : Torus3 × Vec3 => ang xv.2 ^ 2 * d s xv) volume := by
      refine hdom.mono' (((measurable_ang.comp measurable_snd).pow_const 2).mul (measurable_curry_left hd_meas s)).aestronglyMeasurable ?_
      filter_upwards [hpt] with xv hxv
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hd_nn s hs.1 xv))]; exact hxv
    refine ⟨hint_s, ?_⟩
    have hdom_eval : (∫ xv : Torus3 × Vec3, M * ang xv.2 ^ (-(12 - 2 : ℝ))) = B := by
      rw [Measure.volume_eq_prod, integral_const_mul]
      have h1 : (∫ xv : Torus3 × Vec3, ang xv.2 ^ (-(12 - 2 : ℝ)) ∂(volume.prod volume)) =
          (∫ _ : Torus3, (1 : ℝ)) * (∫ v : Vec3, ang v ^ (-(12 - 2 : ℝ))) := by
        have := integral_prod_mul (μ := (volume : Measure Torus3)) (ν := (volume : Measure Vec3))
          (f := fun _ : Torus3 => (1 : ℝ)) (g := fun v : Vec3 => ang v ^ (-(12 - 2 : ℝ)))
        simpa using this
      rw [h1, integral_const, show (volume : Measure Torus3).real Set.univ = 1 by simp [Measure.real]]
      simp [B, Ip2]
    exact (integral_mono_ae hint_s hdom hpt).trans_eq hdom_eval
  have hE_bd : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ E s ∧ E s ≤ B := fun s hs =>
    ⟨integral_nonneg fun xv => mul_nonneg (sq_nonneg _) (hd_nn s hs.1 xv), (hd_int s hs).2⟩
  let L : ℝ := 2 * M * (∫ v : Vec3, ang v ^ (-(12 - 3 : ℝ)))
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  let D : ℝ × (Torus3 × Vec3) → ℝ := fun q =>
    ang q.2.2 ^ 2 * (Qplus (fun u => f q.1 ((shift3D q.1 q.2).1, u)) (fun u => f q.1 ((shift3D q.1 q.2).1, u)) q.2.2 -
      Qplus (fun u => g q.1 ((shift3D q.1 q.2).1, u)) (fun u => g q.1 ((shift3D q.1 q.2).1, u)) q.2.2 -
      nuChar f q.2 q.1 * d q.1 (shift3D q.1 q.2))
  have hD_meas : Measurable D := by
    have hsh := measurable_shift3D
    have hQf := (measurable_Qplus_spatial hsol.meas hsol.meas).comp (measurable_fst.prodMk hsh)
    have hQg := (measurable_Qplus_spatial hg_meas hg_meas).comp (measurable_fst.prodMk hsh)
    have hnu := (measurable_nu_spatial hsol.meas).comp (measurable_fst.prodMk hsh)
    have hd_sh := hd_meas.comp (measurable_fst.prodMk hsh)
    exact ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
      ((hQf.sub hQg).sub (hnu.mul hd_sh))
  have hIp3 : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(12 - 3 : ℝ)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by norm_num)
  let Cq : ℝ≥0∞ := ENNReal.ofReal (2 * 1 * M * M) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(12 - 3 : ℝ)))) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(12 - 3 : ℝ))))
  have hCq_lt : Cq < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp3) hIp3
  have hE_gron : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ L * ∫ s in (0 : ℝ)..t, E s := by
    intro t ht
    have hslice_maj : ∀ s ∈ Icc (0 : ℝ) t, (∫⁻ xv : Torus3 × Vec3, ‖D (s, xv)‖ₑ) ≤ 4 * Cq := by
      intro s hs
      let Ds : Torus3 × Vec3 → ℝ≥0∞ := fun yv =>
        ENNReal.ofReal (ang yv.2 ^ 2 *
          (Qplus (fun u => f s (yv.1, u)) (fun u => f s (yv.1, u)) yv.2 +
           f s yv * nu (fun u => f s (yv.1, u)) yv.2 +
           Qplus (fun u => g s (yv.1, u)) (fun u => g s (yv.1, u)) yv.2 +
           g s yv * nu (fun u => g s (yv.1, u)) yv.2))
      have hDs_m : Measurable Ds := by
        have hmQf := (measurable_Qplus_spatial hsol.meas hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmQg := (measurable_Qplus_spatial hg_meas hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnuf := (measurable_nu_spatial hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnug := (measurable_nu_spatial hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        exact ENNReal.measurable_ofReal.comp
          (((measurable_ang.comp measurable_snd).pow_const 2).mul
            (((hmQf.add ((measurable_curry_left hsol.meas s).mul hmnuf)).add hmQg).add
              ((measurable_curry_left hg_meas s).mul hmnug)))
      have hpt_le : ∀ xv : Torus3 × Vec3, ‖D (s, xv)‖ₑ ≤ Ds (shift3D s xv) := by
        intro xv
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [D, Ds, nuChar, d]
        have hsh2 : (shift3D s xv).2 = xv.2 := rfl
        rw [hsh2, abs_mul, abs_of_nonneg (sq_nonneg (ang xv.2))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hQf_nn : 0 ≤ Qplus (fun u => f s ((shift3D s xv).1, u)) (fun u => f s ((shift3D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hsol.nonneg s hs.1 _) (hsol.nonneg s hs.1 _))
        have hQg_nn : 0 ≤ Qplus (fun u => g s ((shift3D s xv).1, u)) (fun u => g s ((shift3D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd s hs.1 _).1 (hg_bd s hs.1 _).1)
        have hnu_nn : 0 ≤ nu (fun u => f s ((shift3D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs.1 _)
        have hd_le_f : 0 ≤ f s (shift3D s xv) - g s (shift3D s xv) ∧
            f s (shift3D s xv) - g s (shift3D s xv) ≤ f s (shift3D s xv) :=
          ⟨sub_nonneg.mpr (hg_bd s hs.1 (shift3D s xv)).2, by linarith [(hg_bd s hs.1 (shift3D s xv)).1]⟩
        have hloss_le : 0 ≤ nu (fun u => f s ((shift3D s xv).1, u)) xv.2 * (f s (shift3D s xv) - g s (shift3D s xv)) ∧
            nu (fun u => f s ((shift3D s xv).1, u)) xv.2 * (f s (shift3D s xv) - g s (shift3D s xv)) ≤
            f s (shift3D s xv) * nu (fun u => f s ((shift3D s xv).1, u)) xv.2 :=
          ⟨mul_nonneg hnu_nn hd_le_f.1, by nlinarith⟩
        have hgn_nn : 0 ≤ g s (shift3D s xv) * nu (fun u => g s ((shift3D s xv).1, u)) xv.2 :=
          mul_nonneg (hg_bd s hs.1 (shift3D s xv)).1
            (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg_bd s hs.1 ((shift3D s xv).1, w)).1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (∫⁻ xv : Torus3 × Vec3, ‖D (s, xv)‖ₑ)
          ≤ ∫⁻ xv : Torus3 × Vec3, Ds (shift3D s xv) := lintegral_mono hpt_le
        _ = ∫⁻ yv : Torus3 × Vec3, Ds yv := (shift3D_measurePreserving s).lintegral_comp hDs_m
        _ = ∫⁻ x : Torus3, ∫⁻ v : Vec3, Ds (x, v) := by
              rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hDs_m.aemeasurable]
        _ ≤ ∫⁻ _ : Torus3, 4 * Cq := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1)] with x hfx
              have hgx : weightedSupENNVel 12 (fun v => g s (x, v)) ≤ ENNReal.ofReal M :=
                le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
                  rw [abs_of_nonneg (hg_bd s hs.1 (x, v)).1, abs_of_nonneg (hsol.nonneg s hs.1 (x, v))]
                  exact mul_le_mul_of_nonneg_left (hg_bd s hs.1 (x, v)).2 (Real.rpow_nonneg (ang_pos v).le 12)))) hfx
              exact lintegral_ang_sq_Q_majorant_le hp12 hM0
                (measurable_slice_vel hsol.meas s x) (measurable_slice_vel hg_meas s x)
                (fun v => hsol.nonneg s hs.1 (x, v)) (fun v => (hg_bd s hs.1 (x, v)).1) hfx hgx
        _ = 4 * Cq := by rw [lintegral_const, c_torus_volume, mul_one]
    have hD_int : Integrable D ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
      refine ⟨hD_meas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [MeasureTheory.lintegral_prod _ hD_meas.eNorm.aemeasurable]
      have htot : (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus3 × Vec3, ‖D (s, xv)‖ₑ) ≤
          (4 * Cq) * volume (Icc (0 : ℝ) t) := by
        calc (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus3 × Vec3, ‖D (s, xv)‖ₑ)
            ≤ ∫⁻ _ in Icc (0 : ℝ) t, (4 * Cq) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              exact hslice_maj s hs
          _ = (4 * Cq) * volume (Icc (0 : ℝ) t) := setLIntegral_const _ _
      exact lt_of_le_of_lt htot (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hCq_lt) measure_Icc_lt_top)
    have hae_char : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
        ang xv.2 ^ 2 * d t (shift3D t xv) = ∫ s in Icc (0 : ℝ) t, D (s, xv) := by
      filter_upwards [hsol.mild_eq, hg_mild_ae] with xv hfm hgm
      obtain ⟨hPg, hNg, hg_eq⟩ := hgm t ht.1
      have hf_eq := (hfm t ht.1).2
      have hd_eq : d t (shift3D t xv) = ∫ s in (0 : ℝ)..t,
          (Qplus (fun u => f s ((shift3D s xv).1, u)) (fun u => f s ((shift3D s xv).1, u)) xv.2 -
           Qplus (fun u => g s ((shift3D s xv).1, u)) (fun u => g s ((shift3D s xv).1, u)) xv.2 -
           nuChar f xv s * d s (shift3D s xv)) := by
        dsimp only [d, g]
        rw [hf_eq, hg_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hfm t ht.1).1 (hPg.sub hNg)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        unfold Q nuChar; dsimp only
        have hsh : ((shift3D s xv).1, xv.2) = shift3D s xv := rfl
        rw [hsh]; ring
      rw [hd_eq, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hE_eq : E t = ∫ s in Icc (0 : ℝ) t, ∫ xv : Torus3 × Vec3, D (s, xv) := by
      have hsh_eq : E t = ∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * d t (shift3D t xv) :=
        ((shift3D_measurePreserving t).integral_comp (shift3DEquiv t).measurableEmbedding
          (fun xv : Torus3 × Vec3 => ang xv.2 ^ 2 * d t xv)).symm
      rw [hsh_eq, integral_congr_ae hae_char, ← integral_prod_symm _ hD_int, integral_prod _ hD_int]
    have hspatial : ∀ s ∈ Icc (0 : ℝ) t, (∫ xv : Torus3 × Vec3, D (s, xv)) ≤ L * E s := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      let Ds : Torus3 × Vec3 → ℝ := fun yv =>
        ang yv.2 ^ 2 * (Qplus (fun u => f s (yv.1, u)) (fun u => f s (yv.1, u)) yv.2 -
          Qplus (fun u => g s (yv.1, u)) (fun u => g s (yv.1, u)) yv.2 -
          nu (fun u => f s (yv.1, u)) yv.2 * d s yv)
      have hD_sh : (∫ xv : Torus3 × Vec3, D (s, xv)) = ∫ yv : Torus3 × Vec3, Ds yv := by
        have hmp := (shift3D_measurePreserving s).integral_comp (shift3DEquiv s).measurableEmbedding Ds
        simpa [D, Ds, nuChar, shift3D] using hmp
      rw [hD_sh]
      have hDs_int : Integrable Ds volume := by
        have hDs_m : Measurable Ds := by
          have hmQf := (measurable_Qplus_spatial hsol.meas hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          have hmQg := (measurable_Qplus_spatial hg_meas hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          have hmnuf := (measurable_nu_spatial hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          exact ((measurable_ang.comp measurable_snd).pow_const 2).mul
            ((hmQf.sub hmQg).sub (hmnuf.mul (measurable_curry_left hd_meas s)))
        refine ⟨hDs_m.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        rw [← (shift3D_measurePreserving s).lintegral_comp hDs_m.eNorm]
        have heq_norm : (fun xv : Torus3 × Vec3 => ‖Ds (shift3D s xv)‖ₑ) = fun xv => ‖D (s, xv)‖ₑ := by
          ext xv; rfl
        rw [heq_norm]
        exact lt_of_le_of_lt (hslice_maj s hs) (ENNReal.mul_lt_top (by norm_num) hCq_lt)
      rw [Measure.volume_eq_prod, integral_prod _ hDs_int]
      have hEs_eq : L * E s = ∫ x : Torus3, L * (∫ v : Vec3, ang v ^ 2 * d s (x, v)) := by
        dsimp only [E]
        rw [Measure.volume_eq_prod, integral_prod _ (hd_int s hsT).1, integral_const_mul]
      rw [hEs_eq]
      refine integral_mono_ae hDs_int.integral_prod_left ((hd_int s hsT).1.integral_prod_left.const_mul L) ?_
      filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1)] with x hfx
      let a : Vec3 → ℝ := fun v => f s (x, v)
      let b : Vec3 → ℝ := fun v => g s (x, v)
      let δ : Vec3 → ℝ := fun v => d s (x, v)
      have ha_m : Measurable a := measurable_slice_vel hsol.meas s x
      have hb_m : Measurable b := measurable_slice_vel hg_meas s x
      have hδ_m : Measurable δ := measurable_slice_vel hd_meas s x
      have ha_nn : ∀ v, 0 ≤ a v := fun v => hsol.nonneg s hs.1 (x, v)
      have hb_nn : ∀ v, 0 ≤ b v := fun v => (hg_bd s hs.1 (x, v)).1
      have hδ_nn : ∀ v, 0 ≤ δ v := fun v => hd_nn s hs.1 (x, v)
      have hb_bd : weightedSupENNVel 12 b ≤ ENNReal.ofReal M :=
        le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
          rw [abs_of_nonneg (hb_nn v), abs_of_nonneg (ha_nn v)]
          exact mul_le_mul_of_nonneg_left (hg_bd s hs.1 (x, v)).2 (Real.rpow_nonneg (ang_pos v).le 12)))) hfx
      have hδ_bd : weightedSupENNVel 12 δ ≤ ENNReal.ofReal M :=
        le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
          rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (ha_nn v)]
          exact mul_le_mul_of_nonneg_left (by dsimp [δ, d, a]; linarith [hb_nn v])
            (Real.rpow_nonneg (ang_pos v).le 12)))) hfx
      let ψ : Vec3 → ℝ := fun v => ang v ^ 2
      have hψ_m : Measurable ψ := measurable_ang.pow_const 2
      have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
        dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
      obtain ⟨hgf, hlf, _, _⟩ := integrable_mul_Qplus_and_loss hp12 hM0 hM0 zero_le_one
        ha_m ha_m hψ_m ha_nn ha_nn hfx hfx hψ_bd
      obtain ⟨hgg, hlg, _, _⟩ := integrable_mul_Qplus_and_loss hp12 hM0 hM0 zero_le_one
        hb_m hb_m hψ_m hb_nn hb_nn hb_bd hb_bd hψ_bd
      obtain ⟨_, hlδf, _, _⟩ := integrable_mul_Qplus_and_loss hp12 hM0 hM0 zero_le_one
        hδ_m ha_m hψ_m hδ_nn ha_nn hδ_bd hfx hψ_bd
      have hI_Qf : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus a a v) volume := by
        have h1 := hgf.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold Qplus; rw [← integral_const_mul]
        congr 1; ext w; rw [← integral_const_mul]; congr 1; ext σ0
        simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]; ring
      have hI_Qg : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus b b v) volume := by
        have h1 := hgg.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold Qplus; rw [← integral_const_mul]
        congr 1; ext w; rw [← integral_const_mul]; congr 1; ext σ0
        simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]; ring
      have hI_lf : Integrable (fun v : Vec3 => ang v ^ 2 * (a v * nu a v)) volume := by
        have h1 := hlf.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      have hI_lg : Integrable (fun v : Vec3 => ang v ^ 2 * (b v * nu b v)) volume := by
        have h1 := hlg.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      have hI_δf : Integrable (fun v : Vec3 => ang v ^ 2 * (δ v * nu a v)) volume := by
        have h1 := hlδf.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      have hrew : (fun v : Vec3 => Ds (x, v)) =
          fun v => (ang v ^ 2 * Qplus a a v - ang v ^ 2 * Qplus b b v) - ang v ^ 2 * (δ v * nu a v) := by
        ext v; dsimp [Ds, a, b, δ]; ring
      have hI_diff : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus a a v - ang v ^ 2 * Qplus b b v) volume :=
        hI_Qf.sub hI_Qg
      rw [hrew, integral_sub hI_diff hI_δf, integral_sub hI_Qf hI_Qg,
          integral_ang_sq_mul_Qplus hp12 hM0 hM0 ha_m ha_m ha_nn ha_nn hfx hfx,
          integral_ang_sq_mul_Qplus hp12 hM0 hM0 hb_m hb_m hb_nn hb_nn hb_bd hb_bd]
      have hnu_sub : ∀ v : Vec3, nu a v - nu b v = nu δ v := by
        intro v
        have hnu_of : ∀ (u : Vec3 → ℝ), Measurable u → (∀ w, 0 ≤ u w) → weightedSupENNVel 12 u ≤ ENNReal.ofReal M →
            Integrable (fun w : Vec3 => ‖v - w‖ * u w) volume := by
          intro u hum hunn hubd
          have huae : ∀ᵐ w : Vec3 ∂volume, ang w ^ (12 : ℝ) * u w ≤ M := by
            filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ (12 : ℝ) * |u w|)) (μ := volume)]
              with w hw
            rw [abs_of_nonneg (hunn w)] at hw
            exact (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hw hubd)
          refine ((integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 12 - 1)).const_mul (2 * ang v * M)).mono'
            (((measurable_const.sub measurable_id).norm).mul hum).aestronglyMeasurable ?_
          filter_upwards [huae] with w hw
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hunn w))]
          have huw : u w ≤ M * ang w ^ (-12 : ℝ) := by
            have hpos : 0 < ang w ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos w) 12
            rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hw
          have hang1 : ang w * ang w ^ (-12 : ℝ) = ang w ^ (-(12 - 1 : ℝ)) := by
            rw [← Real.rpow_one_add' (ang_pos w).le (by norm_num)]; norm_num
          calc ‖v - w‖ * u w ≤ (2 * ang v * ang w) * (M * ang w ^ (-12 : ℝ)) :=
                mul_le_mul (norm_sub_le_two_ang_mul v w) huw (hunn w)
                  (by have := ang_pos v; have := ang_pos w; positivity)
            _ = (2 * ang v * M) * (ang w * ang w ^ (-12 : ℝ)) := by ring
            _ = (2 * ang v * M) * ang w ^ (-(12 - 1 : ℝ)) := by rw [hang1]
        unfold nu
        rw [← integral_sub (hnu_of a ha_m ha_nn hfx) (hnu_of b hb_m hb_nn hb_bd)]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only [a, b, δ, d]; ring
      have hcomb : (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (a v * nu a v)) +
          (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (a v * nu a v)) -
          ((1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (b v * nu b v)) +
            (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (b v * nu b v))) -
          (∫ v : Vec3, ang v ^ 2 * (δ v * nu a v)) =
          ∫ v : Vec3, ang v ^ 2 * (b v * nu δ v) := by
        have h1 : (∫ v : Vec3, ang v ^ 2 * (a v * nu a v)) - (∫ v : Vec3, ang v ^ 2 * (b v * nu b v)) -
            (∫ v : Vec3, ang v ^ 2 * (δ v * nu a v)) =
            ∫ v : Vec3, (ang v ^ 2 * (a v * nu a v) - ang v ^ 2 * (b v * nu b v) - ang v ^ 2 * (δ v * nu a v)) := by
          have hsub : Integrable (fun v : Vec3 => ang v ^ 2 * (a v * nu a v) - ang v ^ 2 * (b v * nu b v)) volume :=
            hI_lf.sub hI_lg
          rw [← integral_sub hI_lf hI_lg, ← integral_sub hsub hI_δf]
        have h2 : (fun v : Vec3 => ang v ^ 2 * (a v * nu a v) - ang v ^ 2 * (b v * nu b v) -
            ang v ^ 2 * (δ v * nu a v)) = fun v => ang v ^ 2 * (b v * nu δ v) := by
          ext v; rw [← hnu_sub v]; dsimp only [a, b, δ, d]; ring
        rw [h2] at h1; linarith
      rw [hcomb]
      exact integral_ang_sq_mul_nu_le hp12 hM0 hM0 hb_m hδ_m hb_nn hδ_nn hb_bd hδ_bd
    rw [hE_eq, intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
    have hLE_int : IntegrableOn (fun s => L * E s) (Icc (0 : ℝ) t) volume := by
      refine (integrableOn_const (C := L * B) (hs := measure_Icc_lt_top.ne)).mono'
        (hE_meas.const_mul L).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hbd := hE_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hL0 hbd.1)]
      exact mul_le_mul_of_nonneg_left hbd.2 hL0
    refine setIntegral_mono_ae_restrict hD_int.integral_prod_left hLE_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hspatial s hs
  have hET0 : E T = 0 := gronwall_zero_of_le_integral hT hB0 hL0 hE_meas hE_bd hE_gron T ⟨hT, le_rfl⟩
  have hae0 : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ 2 * d T xv = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun xv => mul_nonneg (sq_nonneg _) (hd_nn T hT xv))
      (hd_int T ⟨hT, le_rfl⟩).1).mp hET0
  filter_upwards [hae0] with xv hxv
  have hang_ne : ang xv.2 ^ 2 ≠ 0 := (pow_pos (ang_pos xv.2) 2).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxv).resolve_left hang_ne)


/-- Uniform Gaussian propagation on the three-torus, given a common weight and damping bound. -/
theorem gauss_family (hZ5 : ZhuCarlemanZ5)
    {K0 β0 Cstar C4 : ℝ} (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (hCstar_pos : 0 < Cstar) (hC4_pos : 0 < C4) :
    ∃ (K β : ℝ), 0 < K ∧ 0 < β ∧ β ≤ β0 ∧
      ∀ f : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol 12 f →
        (∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal (Cstar / 2)) →
        (∀ᵐ xv ∂volume, f 0 xv ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) →
        (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
          (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) ≤ C4) →
        ∀ t ≥ 0, ∀ᵐ xv ∂volume, f t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
  obtain ⟨R2, Cbar, _, hCbar_pos, hbar⟩ := lem_barrier_proved hZ5
  let R0 : ℝ := max R2 (max 1 (4 * Cbar * Cstar * C4))
  have hR0_ge1 : 1 ≤ R0 := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨R, hR_ge_R0, hβR2, hgauss_tail⟩ := gaussian_le_half_barrierPsi hK0 hβ0 hCstar_pos hR0_ge1
  have hR_ge_R2 : R2 ≤ R := le_trans (le_max_left _ _) hR_ge_R0
  have hR_ge1 : 1 ≤ R := le_trans hR0_ge1 hR_ge_R0
  have hR_pos : 0 < R := by linarith
  have hR_small : Cbar * Cstar * R ^ (-8 : ℝ) * C4 ≤ 1 / 4 := by
    have hR_ge_4 : 4 * Cbar * Cstar * C4 ≤ R :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_ge_R0
    have hpow : R ^ (-8 : ℝ) ≤ R ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
    rw [Real.rpow_neg_one] at hpow
    calc Cbar * Cstar * R ^ (-8 : ℝ) * C4
        ≤ Cbar * Cstar * R⁻¹ * C4 := by
          have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCbar_pos.le hCstar_pos.le)
          exact mul_le_mul_of_nonneg_right this hC4_pos.le
      _ = (Cbar * Cstar * C4) / R := by ring
      _ ≤ 1 / 4 := by rw [div_le_iff₀ hR_pos]; linarith
  obtain ⟨K, hK_pos, hΨ_gauss⟩ := barrierPsi_le_gaussian hCstar_pos.le hR_ge1
  refine ⟨K, 6 / R ^ 2, hK_pos, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (pow_pos hR_pos 2)]; linarith
  intro f hsol hf_unif hgauss0 hloss_ae t ht
  have hf0_half : ∀ᵐ xv : Torus3 × Vec3 ∂volume, f 0 xv ≤ (1 / 2 : ℝ) * barrierPsi Cstar R xv.2 := by
    have hf0_poly : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ (12 : ℝ) * f 0 xv ≤ Cstar / 2 := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ (12 : ℝ) * |f 0 xv|)) (μ := volume)]
        with xv hxv
      rw [abs_of_nonneg (hsol.nonneg 0 le_rfl xv)] at hxv
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans hxv (hf_unif 0 le_rfl))
    filter_upwards [hgauss0, hf0_poly] with xv hg0 hp0
    by_cases hv : ‖xv.2‖ ≤ R
    · unfold barrierPsi; simp only [hv, ite_true]
      have hpos : 0 < ang xv.2 ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos xv.2) 12
      have h1 : f 0 xv ≤ (Cstar / 2) * ang xv.2 ^ (-12 : ℝ) := by
        rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hp0
      linarith
    · push Not at hv
      exact le_trans hg0 (hgauss_tail xv.2 hv)
  obtain ⟨hgIter_mono, hgLim_le_Ψ⟩ := gIter_mono_and_le_barrierPsi
    hCstar_pos hR_ge1 hCbar_pos hR_small hsol hf_unif hf0_half hloss_ae
    (hbar Cstar R hCstar_pos.le hR_ge_R2)
  have hg_mild := gLim_mild_ae (by positivity) hsol hf_unif hgIter_mono
  have hf_eq_g := gLim_eq_f_ae (by positivity) hsol hf_unif hg_mild
  filter_upwards [hf_eq_g t ht, hgLim_le_Ψ t ht] with xv heq hle
  rw [heq]; exact le_trans hle (hΨ_gauss xv.2)

end BoltzmannRelaxation.PartII
