-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.RiseDamping
public import BoltzmannRelaxation.Proofs.DefectRise
public import BoltzmannRelaxation.Proofs.Residual

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma freq_sub {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {F G : Vec3 → ℝ} (hf : CVelProfile p A F) (hg : CVelProfile p A G)
    (v : Vec3) :
    nu G v - nu F v ≤
      2 * ang v * ∫ w : Vec3, ang w * |F w - G w| := by
  have hd := c_vel_profile_diff hA hf hg
  have hi := c_velocity_integrable hp hA hd.1 hd.2.2
  let J := ∫ w : Vec3, ang w * |F w - G w|
  change _ ≤ 2 * ang v * J
  exact (by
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
    )

private lemma source_rise (hZ5 : ZhuCarlemanZ5) {p A ε : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ F G : Vec3 → ℝ,
      CVelProfile p A F → CVelProfile p A G →
      ∀ v, ang v ^ p * F v ≤ A →
        |Q F v - Q G v + nu G v * (F v - G v)| ≤
          ε + C * ∫ w : Vec3, ang w * |F w - G w| := by
  obtain ⟨K,hK,hgain⟩ := c_gain_difference hZ5 hp hA hε
  refine ⟨K + 2*A,by positivity,?_⟩
  intro F G hf hg v hv
  let J := ∫ w : Vec3, ang w * |F w - G w|
  have hJ : 0 ≤ J := integral_nonneg fun _ => mul_nonneg (ang_pos _).le (abs_nonneg _)
  have he : (∫ w : Vec3, ang w * |G w - F w|) = J := by
    apply integral_congr_ae
    filter_upwards with w
    rw [abs_sub_comm]
  have hν : |nu G v - nu F v| ≤ 2 * ang v * J := by
    apply abs_sub_le_iff.mpr
    exact ⟨freq_sub hp hA hf hg v, by rw [← he]; exact freq_sub hp hA hg hf v⟩
  have ha : |Qplus F F v - Qplus G G v| ≤ ε + K * J := by
    apply abs_sub_le_iff.mpr
    exact ⟨hgain F G hf hg v, by rw [← he]; exact hgain G F hg hf v⟩
  have hweight : ang v * F v ≤ A := by
    have h : ang v ≤ ang v ^ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show (1 : ℝ) ≤ p by linarith)
    exact (mul_le_mul_of_nonneg_right h (hf.2.1 v)).trans hv
  rw [show Q F v - Q G v + nu G v * (F v - G v) =
    (Qplus F F v - Qplus G G v) + F v * (nu G v - nu F v) by unfold Q; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (hf.2.1 v)]
  change _ ≤ ε + (K + 2*A) * J
  nlinarith only [ha,mul_le_mul_of_nonneg_left hν (hf.2.1 v),
    mul_le_mul_of_nonneg_right hweight hJ]

private lemma late_lines {a T c b q : ℝ}
    {k : ℝ → Torus3 × Vec3 → ℝ} {N : ℝ × Torus3 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry k)) (hN : Measurable N)
    (h : ∀ s ∈ Icc a T, ∀ᵐ z ∂volume,
      c ≤ nuAt k (s,z) ∧ |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) :
    ∀ᵐ w : Torus3 × Vec3 ∂volume, ∀ᵐ s ∂volume.restrict (Icc a T),
      c ≤ nuAt k (s, shift3D s w) ∧ |N (s, shift3D s w)| ≤ c * (b * ang w.2 ^ (-q)) := by
  have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (z.1,shift3D z.1 z.2)) :=
    measurable_fst.prodMk core_shift3D_meas
  have hs : MeasurableSet {z : ℝ × Torus3 × Vec3 |
      c ≤ nuAt k (z.1, shift3D z.1 z.2) ∧
      |N (z.1, shift3D z.1 z.2)| ≤ c * (b * ang z.2.2 ^ (-q))} := by
    simp only [setOf_and,← Real.norm_eq_abs]
    exact (measurableSet_le measurable_const ((meas_nuAt hm).comp hmap)).inter
      (measurableSet_le (hN.comp hmap).norm (measurable_const.mul (measurable_const.mul
        ((c_ang_meas.comp measurable_snd.snd).pow_const _))))
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  exact (c_shift_mp s).quasiMeasurePreserving.ae (h s hs')

private lemma damped_remainder (hZ5 : ZhuCarlemanZ5)
    {p P T ε A c b q : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (hT : 0 < T)
    (hA : 0 ≤ A) (hc : 0 < c) (hb' : 0 ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a B : ℝ, 0 ≤ a →
      ∀ (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        IsMild3DSolOn p T h → ApproxOn p T B k N →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        weightedSupENN3D p (fun z => h a z - k a z) ≤ ENNReal.ofReal A →
        (∀ s ∈ Icc a T, ∀ᵐ z ∂volume, c ≤ nuAt k (s,z) ∧
          |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) →
        ∀ t ∈ Icc a T, ∀ᵐ z : Torus3 × Vec3 ∂volume,
          |h t z - k t z| ≤ Real.exp (-(c*(t-a))) * (A * ang z.2 ^ (-p)) +
            b * ang z.2 ^ (-q) + (ε + C * cTravel (fun s y => h s y - k s y) t z) := by
  let e := ε / T
  have he : 0 < e := div_pos hε hT
  obtain ⟨C,hC,hsrc⟩ := source_rise hZ5 hp hP he
  obtain ⟨K,hK,hfl⟩ := c_flux_constant hp
  refine ⟨C,hC,?_⟩
  intro a B ha h k N hh hk hb hstart hlate t ht'
  have ht : t ∈ Icc (0:ℝ) T := ⟨ha.trans ht'.1,ht'.2⟩
  let d := fun s y => h s y - k s y
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hhb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).1
  have hkb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).2
  have hdb : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hhb s hs) (hkb s hs)
  have hgood := (c_good_lines hh.meas hhb).and
    ((c_good_lines hk.meas hkb).and ((c_good_lines hd hdb).and
      ((c_point_lines hP hh.meas hhb).and (c_point_lines hP hk.meas hkb))))
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hgood,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae (late_lines hk.meas hk.measN hlate),
    (c_shift_mp (-t)).quasiMeasurePreserving.ae ((c_shift_mp a).quasiMeasurePreserving.ae
      (c_ae_bound hA hstart)),
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hh.mild_eq,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hk.mild_eq] with z hz hN hinit hh' hk'
  let w := shift3D (-t) z
  let f := fun s => (cMoment d s (shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hm : Measurable (fun s : ℝ => (s, (shift3D s w).1)) :=
      measurable_id.prodMk
        (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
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
      |cPathSource h k w s + nuAt k (s,shift3D s w) * cPathDiff h k w s| ≤ e + C * f s := by
    filter_upwards [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs' hd' hv hv' hst
    let x := (shift3D s w).1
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
  let E := fun s => N (s, shift3D s w)
  have hm : Measurable (fun s : ℝ => (s, shift3D s w)) :=
    measurable_id.prodMk (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const))
  have hfwd : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => cPathSource h k w s + E s) volume 0 r ∧
      cPathDiff h k w r = cPathDiff h k w 0 +
        ∫ s in (0 : ℝ)..r, cPathSource h k w s + E s := by
    intro r hr
    have h₁ := hh' r (hsub hr)
    have h₂ := hk' r (hsub hr)
    have he : (fun s => cPathSource h k w s + E s) =
        fun s => Q (fun u => h s ((shift3D s w).1, u)) w.2 -
          (Q (fun u => k s ((shift3D s w).1, u)) w.2 - N (s, shift3D s w)) := by
      funext s
      unfold cPathSource E
      ring
    rw [he]
    refine ⟨h₁.1.sub h₂.1, ?_⟩
    unfold cPathDiff w
    rw [c_shift_zero, h₁.2, h₂.2, intervalIntegral.integral_sub h₁.1 h₂.1]
    ring
  have hrev : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => cPathSource k h w s + -E s) volume 0 r ∧
      cPathDiff k h w r = cPathDiff k h w 0 +
        ∫ s in (0 : ℝ)..r, cPathSource k h w s + -E s := by
    intro r hr
    have he : (fun s => cPathSource k h w s + -E s) =
        fun s => -(cPathSource h k w s + E s) := by
      funext s
      unfold cPathSource
      ring
    rw [he]
    refine ⟨(hfwd r hr).1.neg, ?_⟩
    rw [intervalIntegral.integral_neg]
    have he' := (hfwd r hr).2
    unfold cPathDiff at *
    linarith only [he']
  let U := A * ang z.2 ^ (-p)
  let V := b * ang z.2 ^ (-q)
  have hU : 0 ≤ U := mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)
  have hV : 0 ≤ V := mul_nonneg hb' (Real.rpow_nonneg (ang_pos _).le _)
  have hu : |cPathDiff h k w a| ≤ U := core_weight_unwrap hinit
  have hforce : ∀ᵐ s ∂volume.restrict (Icc a t),
      (0 ≤ cPathDiff h k w s → cPathSource h k w s + E s + c*cPathDiff h k w s ≤
        c * V + (e + C * f s)) ∧
      (0 ≤ cPathDiff k h w s → cPathSource k h w s + -E s + c*cPathDiff k h w s ≤
        c * V + (e + C * f s)) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc ha le_rfl) le_rfl) hboth,
      ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) hN] with s hs hs'
    have hν : c ≤ nuAt k (s,shift3D s w) := hs'.1
    have hE : |E s| ≤ c*V := hs'.2
    have hrevD : cPathDiff k h w s = -cPathDiff h k w s := by unfold cPathDiff; ring
    have hrevS : cPathSource k h w s = -cPathSource h k w s := by unfold cPathSource; ring
    rw [hrevD,hrevS]
    constructor
    · intro hpos
      linarith only [(abs_le.mp hs).2,(abs_le.mp hE).2,mul_le_mul_of_nonneg_right hν hpos]
    · intro hpos
      linarith only [(abs_le.mp hs).1,(abs_le.mp hE).1,mul_le_mul_of_nonneg_right hν hpos]
  have h₁ := rise_damping ha ht'.1 hc hU hV he.le hC.le
    ((hh.meas.comp hm).sub (hk.meas.comp hm)) ((le_abs_self _).trans hu) hfwd hi hfn
    (hforce.mono fun _ hs => hs.1)
  have hu' : cPathDiff k h w a ≤ U := by
    apply (le_abs_self _).trans
    unfold cPathDiff
    rw [abs_sub_comm]
    exact hu
  have h₂ := rise_damping ha ht'.1 hc hU hV he.le hC.le
    ((hk.meas.comp hm).sub (hh.meas.comp hm)) hu' hrev hi hfn
    (hforce.mono fun _ hs => hs.2)
  have hw : shift3D t w = z := by
    unfold w
    rw [c_shift_add, neg_add_cancel, c_shift_zero]
  change h t (shift3D t w) - k t (shift3D t w) ≤ _ at h₁
  change k t (shift3D t w) - h t (shift3D t w) ≤ _ at h₂
  rw [hw] at h₁ h₂
  have hrt : e * t ≤ ε :=
    (mul_le_mul_of_nonneg_left ht.2 he.le).trans (div_mul_cancel₀ _ hT.ne').le
  exact (abs_sub_le_iff.mpr ⟨h₁,h₂⟩).trans (add_le_add le_rfl (add_le_add hrt le_rfl))

end BoltzmannRelaxation.PartII
