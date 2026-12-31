-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.RangeDecay
public import BoltzmannRelaxation.Proofs.PartB_Near
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchNearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.StretchSemigroup
import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase
import all BoltzmannRelaxation.Proofs.PartB_LinearMild
import all BoltzmannRelaxation.Proofs.StretchMild
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.PartB_LinearGain
import all BoltzmannRelaxation.Proofs.PartB_LinearVidav
import all BoltzmannRelaxation.Proofs.StretchVidav
import all BoltzmannRelaxation.Proofs.PartB_LinearContraction
import all BoltzmannRelaxation.Proofs.PartB_LinearDecay
import all BoltzmannRelaxation.Proofs.RangeDecay
import all BoltzmannRelaxation.Proofs.PartB_Near

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_near_normalized_contraction
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ δ T B r : ℝ, 1 ≤ δ ∧ 0 < T ∧ 1 ≤ B ∧ 0 < r ∧ ∀ [sv : Stretch], sv.factor ≤ 1+δ →
      ∀ (m : ℝ) (b : Vec3) (θ : ℝ), 0 < m → 0 < θ →
        (∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r) →
        ∀ d ∈ Ioc (0 : ℝ) r, ∀ a : NearPhase → ℝ,
          Measurable a → NearZeroMoments a →
          (∀ z, ang z.2 ^ q * |a z| ≤ 1) →
          (∀ z, 0 ≤ nearState (maxwellian m b θ) d a z) →
          ∃ h : ℝ → NearPhase → ℝ,
            v_NearProfile q T B d (maxwellian m b θ) a h := by
  intro M
  obtain ⟨δ, T, hδ, hT, hlinear⟩ :=
    v_near_linear_window hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  obtain ⟨B, R, hB, hR, hsolve⟩ :=
    v_near_bounded_window hZ4 hZ5 q m0 temp u hq hm0 htemp T hT
  obtain ⟨ε, hε, hdecay⟩ := hlinear B hB
  obtain ⟨C, hC, hcoeff⟩ := near_tail_coefficient hZ4 hq
  let K := nearEnvelope q (m0, u, temp)
  have hK : 0 ≤ K :=
    (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp)
      (Real.exp_pos _)).le
  have hM : NearVBound q K M := by
    refine ⟨by unfold M maxwellian; fun_prop, fun v => ?_⟩
    rw [abs_of_pos (maxwellian_pos hm0 htemp u v)]
    exact near_envelope_bound (by linarith : 0 ≤ q)
      (p := (m0, u, temp)) hm0 htemp v
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let L := 2 * B * (1 + B) * C
  have hL : 0 < L := by unfold L; positivity
  let r := min R (ε / L)
  have hr : 0 < r := lt_min hR (div_pos hε hL)
  have hrR : r ≤ R := min_le_left _ _
  have hsmall : 2 * B * ((1 + B) * r) * C ≤ ε := by
    have h := (le_div_iff₀ hL).mp (show r ≤ ε / L from min_le_right _ _)
    unfold L at h
    linarith only [h]
  refine ⟨δ, T, B, r, hδ, hT, hB, hr, ?_⟩
  intro sv hsv m b θ hm hθ hclose d hd a ha haz hab han
  obtain ⟨h, hp⟩ := hsolve m b θ hm hθ
    (fun v => (hclose v).trans hrR) d ⟨hd.1, hd.2.trans hrR⟩ a ha haz hab han
  let N := maxwellian m b θ
  have hNm : Measurable N := by unfold N maxwellian; fun_prop
  have hhm := hp.1
  have hh0 := hp.2.1
  have hhT := hp.2.2.1
  have hhb := hp.2.2.2.1
  have hhn := hp.2.2.2.2.1
  have hhc := hp.2.2.2.2.2
  have hseg : v_NearSegment T (fun s => nearState N d (h s)) := by
    refine ⟨?_, hhn, Eventually.of_forall hhc⟩
    exact (hNm.comp measurable_snd.snd).add (measurable_const.mul hhm)
  refine ⟨h, hhm, hseg, hh0, hhT, hhb, ?_⟩
  apply hdecay hsv h hhm hhT (by rw [hh0]; exact hab) hhb
  intro z
  obtain ⟨S, hS, hres⟩ :=
    v_near_profile_linearize hq hB hK hr hd hM hcoeff hclose hp z
  exact ⟨S, hS, fun s hs => (hres s hs).trans
    (mul_le_mul_of_nonneg_right hsmall (ang_pos z.2).le)⟩

private lemma v_near_finite_time_contraction
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ δ T B r : ℝ, 1 ≤ δ ∧ 0 < T ∧ 0 < B ∧ 0 < r ∧ ∀ [sv : Stretch], sv.factor ≤ 1+δ →
      v_NearStep q T B r (maxwellian m0 u temp) := by
  obtain ⟨δ, T, B, r, hδ, hT, hB, hr, hsolve⟩ :=
    v_near_normalized_contraction hZ4 hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨δ, T, B, r, hδ, hT, hB0, hr, ?_⟩
  intro sv hsv m b θ hm hθ hclose f hf hfn hmom hsmall
  let N := maxwellian m b θ
  let d := (nearError q N f).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdr : d ≤ r := near_error_real_le hr.le hsmall
  have hfin : nearError q N f ≠ ⊤ :=
    (lt_of_le_of_lt hsmall ENNReal.ofReal_lt_top).ne
  have hfd : nearError q N f = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨a, ha, haz, hab, han, hae, ha0⟩ :=
    near_normalize_data hq hd f hf hfn hmom hfd.le
  have hex : ∃ h : ℝ → NearPhase → ℝ, v_NearProfile q T B d N a h := by
    rcases hd.eq_or_lt with hz | hp
    · have hz' := hz.symm
      rw [ha0 hz', hz']
      exact ⟨fun _ _ => 0, v_near_zero_profile hB0.le hm hθ⟩
    · exact hsolve hsv m b θ hm hθ hclose d ⟨hp, hdr⟩ a ha haz hab han
  obtain ⟨h, hhm, hseg, hh0, hhT, hhbd, hhhalf⟩ := hex
  let g : ℝ → NearPhase → ℝ := fun s => nearState N d (h s)
  have he0 : f =ᵐ[volume] g 0 := by
    unfold g
    rw [hh0]
    exact hae
  obtain ⟨G, hG, hG0, hGs⟩ :=
    v_near_restore_initial (g := g) hseg f hf hfn he0
  have hTm : Measurable (h T) :=
    hhm.comp (measurable_const.prodMk measurable_id)
  have hgmom : HasMoments3D (g T) m b θ :=
    (near_state_moments hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hm hθ d (h T) hTm hhhalf (g T) (EventuallyEq.rfl)).mpr (Or.inr hhT)
  refine ⟨G, hG, hG0, ?_, ?_, ?_⟩
  · rw [hGs T hT.ne']
    exact hgmom
  · intro s hs
    change nearError q N (G s) ≤ ENNReal.ofReal (B * d)
    by_cases hs0 : s = 0
    · rw [hs0, hG0, hfd]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hd hB)
    · rw [hGs s hs0]
      exact near_scaled_error hd N (h s) (hhbd s hs)
  · change nearError q N (G T) ≤ ENNReal.ofReal (d / 2)
    rw [hGs T hT.ne', show d / 2 = (1 / 2 : ℝ) * d by ring]
    exact near_scaled_error hd N (h T) hhhalf

private lemma v_near_unique
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {q : ℝ} (hq : 6 < q)
    {f g : ℝ → NearPhase → ℝ}
    (hf : v_IsMild3DSol q f) (hg : v_IsMild3DSol q g)
    (h0 : f 0 = g 0) :
    ∀ t ≥ 0, f t =ᵐ[volume] g t := by
  obtain ⟨C, hC, hstab⟩ := v_lem_L1stab hZ4 q hq
  intro t ht
  obtain ⟨A, hA, hfbd⟩ := hf.bounded_on_Icc t ht
  obtain ⟨B, hB, hgbd⟩ := hg.bounded_on_Icc t ht
  let P := max A B
  have hP : 0 ≤ P := hA.trans (le_max_left _ _)
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      weightedSupENN3D q (f s) ≤ ENNReal.ofReal P ∧
      weightedSupENN3D q (g s) ≤ ENNReal.ofReal P :=
    ⟨(hfbd s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      (hgbd s hs).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  have hle := hstab t P ht hP f g hf.meas hg.meas
    (fun s hs z => ⟨hf.nonneg s hs.1 z, hg.nonneg s hs.1 z⟩) hb
    (by
      filter_upwards [hf.mild_eq, hg.mild_eq] with z hzf hzg
      intro s hs
      exact ⟨(hzf s hs.1).2, (hzg s hs.1).2⟩)
    t ⟨ht, le_rfl⟩
  let D : NearPhase → ℝ := fun z => ang z.2 ^ 2 * |f t z - g t z|
  have hD0 (z : NearPhase) : 0 ≤ D z :=
    mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hle0 : (∫ z, D z) ≤ 0 := by
    simpa only [D, h0, sub_self, abs_zero, mul_zero, integral_zero] using hle
  have hfm : Measurable (f t) := hf.meas.comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (g t) := hg.meas.comp (measurable_const.prodMk measurable_id)
  have hDm : Measurable D :=
    ((measurable_ang.comp measurable_snd).pow_const (2 : ℕ)).mul
      (continuous_abs.measurable.comp (hfm.sub hgm))
  obtain ⟨hWi, _⟩ := near_lift_integral nearWeight
    (by unfold nearWeight; fun_prop) nearWeight_integrable
  obtain ⟨hft, hgt⟩ := hb t ⟨ht, le_rfl⟩
  have hDi : Integrable D := by
    apply (hWi.const_mul (P + P)).mono' hDm.aestronglyMeasurable
    filter_upwards [near_ae_bound hP hft, near_ae_bound hP hgt] with z hfz hgz
    have hdiff : ang z.2 ^ q * |f t z - g t z| ≤ P + P := by
      calc
        _ ≤ ang z.2 ^ q * (|f t z| + |g t z|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (ang_pos _).le _)
        _ ≤ P + P := by
          rw [mul_add]
          exact add_le_add hfz hgz
    change ‖D z‖ ≤ (P + P) * nearWeight z.2
    rw [Real.norm_of_nonneg (hD0 z)]
    unfold D
    rw [mul_comm]
    exact near_perturbation_weight hq (add_nonneg hP hP) z.2 _ hdiff
  have hzero : (∫ z, D z) = 0 :=
    le_antisymm hle0 (integral_nonneg hD0)
  have hae := (integral_eq_zero_iff_of_nonneg hD0 hDi).mp hzero
  filter_upwards [hae] with z hz
  change ang z.2 ^ 2 * |f t z - g t z| = 0 at hz
  have hw : ang z.2 ^ 2 ≠ 0 := (sq_pos_of_pos (ang_pos z.2)).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw))

private theorem v_prop_near
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ (δ r0 lam C : ℝ), 1 ≤ δ ∧ 0 < r0 ∧ 0 < lam ∧ 0 < C ∧
      ∀ [sv : Stretch], sv.factor ≤ 1+δ →
      ∀ (h0 : Torus3 × Vec3 → ℝ),
        Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
        weightedSupENN3D q (fun xv => h0 xv - M xv.2) ≤ ENNReal.ofReal r0 →
        ∃ (h : ℝ → Torus3 × Vec3 → ℝ) (mh : ℝ) (uh : Vec3) (temph : ℝ),
          v_IsMild3DSol q h ∧ h 0 = h0 ∧
          (∀ h' : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSol q h' → h' 0 = h0 →
            ∀ t ≥ 0, h' t =ᵐ[volume] h t) ∧
          HasMoments3D h0 mh uh temph ∧
          ∀ t ≥ 0,
            weightedNorm3D q (fun xv => h t xv - maxwellian mh uh temph xv.2) ≤
              C * Real.exp (-lam * t) *
                weightedNorm3D q (fun xv => h0 xv - maxwellian mh uh temph xv.2) := by
  intro M
  obtain ⟨δ, T, B, r, hδ, hT, hB, hr, hstep⟩ :=
    v_near_finite_time_contraction hZ4 hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  obtain ⟨r0, hr0, hprepare⟩ :=
    near_prepare_data q m0 temp u hq hm0 htemp r hr
  refine ⟨δ, r0, Real.log 2 / T, 2 * B, hδ, hr0,
    div_pos (Real.log_pos (by norm_num)) hT, by positivity, ?_⟩
  intro sv hsv h0 hh0 hh0n hh0b
  obtain ⟨mh, uh, temph, hmom, hclose, hsmall⟩ :=
    hprepare h0 hh0 hh0b
  obtain ⟨h, hsol, hinit, hdecay⟩ :=
    v_near_iterate hq hT hB hr (hstep hsv) mh uh temph hclose h0 hh0 hh0n hmom hsmall
  refine ⟨h, mh, uh, temph, hsol, hinit, ?_, hmom, hdecay⟩
  intro h' hsol' hinit'
  exact v_near_unique hZ4 hZ5 hq hsol' hsol (hinit'.trans hinit.symm)

end BoltzmannRelaxation.PartII
