-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_LinearDecay

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 1600000 in
private lemma near_normalized_contraction
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ T B r : ℝ, 0 < T ∧ 1 ≤ B ∧ 0 < r ∧
      ∀ (m : ℝ) (b : Vec3) (θ : ℝ), 0 < m → 0 < θ →
        (∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r) →
        ∀ d ∈ Ioc (0 : ℝ) r, ∀ a : NearPhase → ℝ,
          Measurable a → NearZeroMoments a →
          (∀ z, ang z.2 ^ q * |a z| ≤ 1) →
          (∀ z, 0 ≤ nearState (maxwellian m b θ) d a z) →
          ∃ h : ℝ → NearPhase → ℝ,
            NearProfile q T B d (maxwellian m b θ) a h := by
  intro M
  obtain ⟨T, hT, hlinear⟩ :=
    near_linear_window hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  obtain ⟨B, R, hB, hR, hsolve⟩ :=
    near_bounded_window hZ4 hZ5 q m0 temp u hq hm0 htemp T hT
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
  refine ⟨T, B, r, hT, hB, hr, ?_⟩
  intro m b θ hm hθ hclose d hd a ha haz hab han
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
  have hseg : NearSegment T (fun s => nearState N d (h s)) := by
    refine ⟨?_, hhn, Eventually.of_forall hhc⟩
    exact (hNm.comp measurable_snd.snd).add (measurable_const.mul hhm)
  refine ⟨h, hhm, hseg, hh0, hhT, hhb, ?_⟩
  apply hdecay h hhm hhT (by rw [hh0]; exact hab) hhb
  intro z
  obtain ⟨S, hS, hres⟩ :=
    near_profile_linearize hq hB hK hr hd hM hcoeff hclose hp z
  exact ⟨S, hS, fun s hs => (hres s hs).trans
    (mul_le_mul_of_nonneg_right hsmall (ang_pos z.2).le)⟩

set_option maxHeartbeats 1600000 in
private lemma near_finite_time_contraction
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ T B r : ℝ, 0 < T ∧ 0 < B ∧ 0 < r ∧
      NearStep q T B r (maxwellian m0 u temp) := by
  obtain ⟨T, B, r, hT, hB, hr, hsolve⟩ :=
    near_normalized_contraction hZ4 hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨T, B, r, hT, hB0, hr, ?_⟩
  intro m b θ hm hθ hclose f hf hfn hmom hsmall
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
  have hex : ∃ h : ℝ → NearPhase → ℝ, NearProfile q T B d N a h := by
    rcases hd.eq_or_lt with hz | hp
    · have hz' := hz.symm
      rw [ha0 hz', hz']
      exact ⟨fun _ _ => 0, near_zero_profile hB0.le hm hθ⟩
    · exact hsolve m b θ hm hθ hclose d ⟨hp, hdr⟩ a ha haz hab han
  obtain ⟨h, hhm, hseg, hh0, hhT, hhbd, hhhalf⟩ := hex
  let g : ℝ → NearPhase → ℝ := fun s => nearState N d (h s)
  have he0 : f =ᵐ[volume] g 0 := by
    unfold g
    rw [hh0]
    exact hae
  obtain ⟨G, hG, hG0, hGs⟩ :=
    near_restore_initial (g := g) hseg f hf hfn he0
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

set_option maxHeartbeats 1200000 in
private lemma near_unique
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {q : ℝ} (hq : 6 < q)
    {f g : ℝ → NearPhase → ℝ}
    (hf : IsMild3DSol q f) (hg : IsMild3DSol q g)
    (h0 : f 0 = g 0) :
    ∀ t ≥ 0, f t =ᵐ[volume] g t := by
  obtain ⟨C, hC, hstab⟩ := lem_L1stab hZ4 q hq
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

/-- **Proposition 5.7 (`prop:near`, Near-equilibrium stability on `𝕋³ × ℝ³`):**
Let `q > 6` and `M = maxwellian m0 u temp`. There exist `r₀, λ, C > 0` depending only on `q`
and `M` such that for every measurable `h₀ ≥ 0` on `𝕋³ × ℝ³` with `‖h₀ - M‖_q ≤ r₀`,
there exists a unique global mild 3D solution `h ≥ 0` with `h 0 = h₀`, and its Maxwellian `M_h`
(same mass, momentum, energy as `h₀`) satisfies
`‖h(t) - M_h‖_q ≤ C exp(-λ t) ‖h₀ - M_h‖_q` for all `t ≥ 0`. -/
theorem prop_near
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ (r0 lam C : ℝ), 0 < r0 ∧ 0 < lam ∧ 0 < C ∧
      ∀ (h0 : Torus3 × Vec3 → ℝ),
        Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
        weightedSupENN3D q (fun xv => h0 xv - M xv.2) ≤ ENNReal.ofReal r0 →
        ∃ (h : ℝ → Torus3 × Vec3 → ℝ) (mh : ℝ) (uh : Vec3) (temph : ℝ),
          IsMild3DSol q h ∧ h 0 = h0 ∧
          (∀ h' : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol q h' → h' 0 = h0 →
            ∀ t ≥ 0, h' t =ᵐ[volume] h t) ∧
          HasMoments3D h0 mh uh temph ∧
          ∀ t ≥ 0,
            weightedNorm3D q (fun xv => h t xv - maxwellian mh uh temph xv.2) ≤
              C * Real.exp (-lam * t) *
                weightedNorm3D q (fun xv => h0 xv - maxwellian mh uh temph xv.2) := by
  intro M
  obtain ⟨T, B, r, hT, hB, hr, hstep⟩ :=
    near_finite_time_contraction hZ4 hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  obtain ⟨r0, hr0, hprepare⟩ :=
    near_prepare_data q m0 temp u hq hm0 htemp r hr
  refine ⟨r0, Real.log 2 / T, 2 * B, hr0,
    div_pos (Real.log_pos (by norm_num)) hT, by positivity, ?_⟩
  intro h0 hh0 hh0n hh0b
  obtain ⟨mh, uh, temph, hmom, hclose, hsmall⟩ :=
    hprepare h0 hh0 hh0b
  obtain ⟨h, hsol, hinit, hdecay⟩ :=
    near_iterate hq hT hB hr hstep mh uh temph hclose h0 hh0 hh0n hmom hsmall
  refine ⟨h, mh, uh, temph, hsol, hinit, ?_, hmom, hdecay⟩
  intro h' hsol' hinit'
  exact near_unique hZ4 hZ5 hq hsol' hsol (hinit'.trans hinit.symm)

private lemma thmB_proj_mp :
    MeasurePreserving (fun z : Torus3 × Vec3 => (z.1 0, z.2))
      (volume : Measure (Torus3 × Vec3)) (volume : Measure (Torus1 × Vec3)) := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) := ⟨by simp [Torus1]⟩
  exact (measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure Torus1)) 0).prod
    (MeasurePreserving.id volume)

private lemma thmB_weightedSup_lift (r : ℝ) (g : Torus1 × Vec3 → ℝ) (hg : Measurable g) :
    weightedSupENN3D r (liftPlanar g) = weightedSupENN1D r g := by
  apply le_antisymm
  · unfold weightedSupENN3D
    refine essSup_le_of_ae_le _ ?_
    have h := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun y : Torus1 × Vec3 => ENNReal.ofReal (ang y.2 ^ r * |g y|))
    exact thmB_proj_mp.quasiMeasurePreserving.ae h
  · unfold weightedSupENN1D
    refine essSup_le_of_ae_le _ ?_
    let F : Torus1 × Vec3 → ℝ≥0∞ := fun y => ENNReal.ofReal (ang y.2 ^ r * |g y|)
    have hFm : Measurable F := by
      unfold F ang angR
      exact (((measurable_const.add (measurable_snd.norm.pow_const 2)).sqrt.pow_const r).mul
        (continuous_abs.measurable.comp hg)).ennreal_ofReal
    let S : Set (Torus1 × Vec3) := {y | weightedSupENN3D r (liftPlanar g) < F y}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const hFm
    have hzero3 : volume ((fun z : Torus3 × Vec3 => (z.1 0, z.2)) ⁻¹' S) = 0 := by
      have hae := ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
        (f := fun z : Torus3 × Vec3 => ENNReal.ofReal (ang z.2 ^ r * |liftPlanar g z|))
      rw [ae_iff] at hae
      convert hae using 2
      ext z; simp [S, F, liftPlanar, weightedSupENN3D, not_le]
    have hzero1 : volume S = 0 := by
      rw [← thmB_proj_mp.measure_preimage hSm.nullMeasurableSet]
      exact hzero3
    change ∀ᵐ y : Torus1 × Vec3 ∂volume, F y ≤ weightedSupENN3D r (liftPlanar g)
    rw [ae_iff]
    convert hzero1 using 2
    ext y; simp [S, F, not_le]

private lemma thmB_maxwellian_bound {p m0 temp : ℝ} (hp : 0 ≤ p)
    (hm0 : 0 < m0) (htemp : 0 < temp) (u : Vec3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Vec3, ang v ^ p * |maxwellian m0 u temp v| ≤ B := by
  let D := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hD : 0 < D := by unfold D; positivity
  let E := p * (1 + ‖u‖) + p ^ 2 * temp / 2
  refine ⟨D * Real.exp E, (mul_pos hD (Real.exp_pos _)).le, fun v => ?_⟩
  have ha := ang_pos v
  have hav : ang v ≤ 1 + ‖u‖ + ‖v - u‖ := by
    have h1 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, norm_nonneg v]
    have h2 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (v - u) u
    linarith
  have hpow : ang v ^ p ≤ Real.exp (p * (1 + ‖u‖ + ‖v - u‖)) := by
    calc ang v ^ p = Real.exp (p * Real.log (ang v)) := by
          rw [Real.rpow_def_of_pos ha, mul_comm]
      _ ≤ Real.exp (p * ang v) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (Real.log_le_self ha.le) hp
      _ ≤ Real.exp (p * (1 + ‖u‖ + ‖v - u‖)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hav hp
  rw [abs_of_pos (maxwellian_pos hm0 htemp u v)]
  unfold maxwellian
  calc ang v ^ p * (D * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)))
      = D * (ang v ^ p * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by ring
    _ ≤ D * (Real.exp (p * (1 + ‖u‖ + ‖v - u‖)) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hD.le
    _ = D * Real.exp (p * (1 + ‖u‖ + ‖v - u‖) + -‖v - u‖ ^ 2 / (2 * temp)) := by
        rw [← Real.exp_add]
    _ ≤ D * Real.exp E := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD.le
        dsimp only [E]
        have hsq : 0 ≤ (‖v - u‖ - p * temp) ^ 2 / (2 * temp) := by positivity
        have heq : (p * (1 + ‖u‖) + p ^ 2 * temp / 2) -
            (p * (1 + ‖u‖ + ‖v - u‖) + -‖v - u‖ ^ 2 / (2 * temp)) =
            (‖v - u‖ - p * temp) ^ 2 / (2 * temp) := by
          field_simp; ring
        linarith

private lemma thmB_lift_isMild3D {p : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) :
    IsMild3DSol p (fun t => liftPlanar (f t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsol.meas.comp
      (measurable_fst.prodMk (thmB_proj_mp.measurable.comp measurable_snd))
  · intro t ht z
    exact hsol.nonneg t ht (z.1 0, z.2)
  · intro T hT
    obtain ⟨B, hB, hb⟩ := hsol.bounded_on_Icc T hT
    refine ⟨B, hB, fun t ht => ?_⟩
    have hm : Measurable (f t) := hsol.meas.comp (measurable_const.prodMk measurable_id)
    rw [thmB_weightedSup_lift p (f t) hm]
    exact hb t ht
  · filter_upwards [thmB_proj_mp.quasiMeasurePreserving.ae hsol.mild_eq] with z hz t ht
    exact hz t ht

/-- **Theorem 2.2 (`thm:B`, Exponential relaxation for planar data):**
Assembled directly from `thm_A_proved`, `prop_sup`, `lem_upgrade`, and `prop_near`. -/
theorem thm_B_proved
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (p m0 : ℝ) (u : Vec3) (temp : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 u temp →
        ∃ C : ℝ, 0 < C ∧
          ∀ t ≥ 0,
            weightedNorm1D p (fun xv => f t xv - maxwellian m0 u temp xv.2) ≤
              C * Real.exp (-lam * t) := by
  let M : Vec3 → ℝ := maxwellian m0 u temp
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  obtain ⟨r0, lam, Cnear, hr0, hlam, hCnear, hnear⟩ :=
    prop_near hZ4 hZ5 hCIP hGLPS3 p m0 temp u hp hm0 htemp
  obtain ⟨BM, hBM, hMbd⟩ := thmB_maxwellian_bound (by linarith : (0 : ℝ) ≤ p) hm0 htemp u
  refine ⟨lam, hlam, ?_⟩
  intro f hsol hdat
  let q : ℝ := (6 + p) / 2
  have hq6 : 6 < q := by dsimp only [q]; linarith
  have hqp : q < p := by dsimp only [q]; linarith
  have hconv_q1 : Tendsto
      (fun t => weightedNorm1D q (fun xv => f t xv - M xv.2)) atTop (𝓝 0) :=
    prop_sup hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hsol hdat hqp
  let h : ℝ → Torus3 × Vec3 → ℝ := fun t => liftPlanar (f t)
  have hsol3 : IsMild3DSol p h := thmB_lift_isMild3D hsol
  have hnorm_eq : ∀ r t, weightedNorm3D r (fun xv => h t xv - M xv.2) =
      weightedNorm1D r (fun xv => f t xv - M xv.2) := by
    intro r t
    unfold weightedNorm3D weightedNorm1D
    have hm : Measurable (fun xv : Torus1 × Vec3 => f t xv - M xv.2) :=
      (hsol.meas.comp (measurable_const.prodMk measurable_id)).sub (hMm.comp measurable_snd)
    have heq : (fun xv : Torus3 × Vec3 => h t xv - M xv.2) =
        liftPlanar (fun xv : Torus1 × Vec3 => f t xv - M xv.2) := rfl
    rw [heq, thmB_weightedSup_lift r _ hm]
  have hconv_q3 : Tendsto
      (fun t => weightedNorm3D q (fun xv => h t xv - M xv.2)) atTop (𝓝 0) := by
    simpa only [hnorm_eq q] using hconv_q1
  have hconv_p3 : Tendsto
      (fun t => weightedNorm3D p (fun xv => h t xv - M xv.2)) atTop (𝓝 0) :=
    lem_upgrade hZ4 hZ5 hq6 hqp hm0 htemp h hsol3 hconv_q3
  obtain ⟨t1, ht1_all⟩ := eventually_atTop.mp
    ((hconv_p3.eventually (gt_mem_nhds hr0)).and (eventually_ge_atTop (0 : ℝ)))
  have ht1 : 0 ≤ t1 := (ht1_all t1 le_rfl).2
  have ht1_norm : weightedNorm3D p (fun xv => h t1 xv - M xv.2) < r0 := (ht1_all t1 le_rfl).1
  -- Boundedness on `[0, t1]`
  obtain ⟨B1, hB1, hbd1⟩ := hsol.bounded_on_Icc t1 ht1
  have hdiff_sup_le : ∀ t ∈ Icc (0 : ℝ) t1,
      weightedSupENN1D p (fun xv => f t xv - M xv.2) ≤ ENNReal.ofReal (B1 + BM) := by
    intro t ht
    unfold weightedSupENN1D
    refine essSup_le_of_ae_le _ ?_
    have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f t xv|))
    filter_upwards [hae] with xv hxv
    have h1 : ENNReal.ofReal (ang xv.2 ^ p * |f t xv|) ≤ ENNReal.ofReal B1 :=
      hxv.trans (hbd1 t ht)
    have h2 : ang xv.2 ^ p * |f t xv| ≤ B1 :=
      (ENNReal.ofReal_le_ofReal_iff hB1).mp h1
    have h3 : ang xv.2 ^ p * |f t xv - M xv.2| ≤ B1 + BM := by
      calc ang xv.2 ^ p * |f t xv - M xv.2|
          ≤ ang xv.2 ^ p * (|f t xv| + |M xv.2|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (ang_pos _).le p)
        _ = ang xv.2 ^ p * |f t xv| + ang xv.2 ^ p * |M xv.2| := mul_add _ _ _
        _ ≤ B1 + BM := add_le_add h2 (hMbd xv.2)
    exact ENNReal.ofReal_le_ofReal h3
  have ht1_fin : weightedSupENN3D p (fun xv => h t1 xv - M xv.2) ≠ ⊤ := by
    have hm : Measurable (fun xv : Torus1 × Vec3 => f t1 xv - M xv.2) :=
      (hsol.meas.comp (measurable_const.prodMk measurable_id)).sub (hMm.comp measurable_snd)
    have heq : (fun xv : Torus3 × Vec3 => h t1 xv - M xv.2) =
        liftPlanar (fun xv : Torus1 × Vec3 => f t1 xv - M xv.2) := rfl
    rw [heq, thmB_weightedSup_lift p _ hm]
    exact ne_of_lt (lt_of_le_of_lt (hdiff_sup_le t1 ⟨ht1, le_rfl⟩) ENNReal.ofReal_lt_top)
  have ht1_sup : weightedSupENN3D p (fun xv => h t1 xv - M xv.2) ≤ ENNReal.ofReal r0 := by
    rw [← ENNReal.ofReal_toReal ht1_fin]
    exact ENNReal.ofReal_le_ofReal ht1_norm.le
  -- Apply `prop_near` at `h t1`
  have ht1_meas : Measurable (h t1) := hsol3.meas.comp (measurable_const.prodMk measurable_id)
  have ht1_nn : ∀ xv, 0 ≤ h t1 xv := fun xv => hsol3.nonneg t1 ht1 xv
  obtain ⟨h', mh, uh, temph, hh'_sol, hh'0, hh'_uniq, hh'_mom, hh'_decay⟩ :=
    hnear (h t1) ht1_meas ht1_nn ht1_sup
  -- Match moments of `h t1` with `(m0, u, temp)` via `lem_H`
  have hH_mom := (lem_H hZ4 hsol hdat).1 t1 ht1
  have hmom3 : HasMoments3D (h t1) m0 u temp := by
    have hf1_m : Measurable (f t1) := hsol.meas.comp (measurable_const.prodMk measurable_id)
    have hcomp_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
        (g1 : Torus1 × Vec3 → E), Measurable g1 →
        (∫ z : Torus3 × Vec3, g1 (z.1 0, z.2)) = ∫ y : Torus1 × Vec3, g1 y := by
      intro E _ _ _ _ _ g1 hg1
      have h1 := MeasureTheory.integral_map (μ := (volume : Measure (Torus3 × Vec3)))
        thmB_proj_mp.measurable.aemeasurable
        (by rw [thmB_proj_mp.map_eq]; exact hg1.aestronglyMeasurable)
      rw [thmB_proj_mp.map_eq] at h1
      exact h1.symm
    refine ⟨hm0, htemp, ?_, ?_, ?_⟩
    · change ∫ z : Torus3 × Vec3, f t1 (z.1 0, z.2) = m0
      rw [hcomp_int (f t1) hf1_m]
      exact hH_mom.1
    · change ∫ z : Torus3 × Vec3, f t1 (z.1 0, z.2) • z.2 = m0 • u
      rw [hcomp_int (fun y : Torus1 × Vec3 => f t1 y • y.2) (hf1_m.smul measurable_snd)]
      exact hH_mom.2.1
    · change ∫ z : Torus3 × Vec3, ‖z.2‖ ^ 2 * f t1 (z.1 0, z.2) = m0 * (‖u‖ ^ 2 + 3 * temp)
      rw [hcomp_int (fun y : Torus1 × Vec3 => ‖y.2‖ ^ 2 * f t1 y)
        ((measurable_snd.norm.pow_const 2).mul hf1_m)]
      exact hH_mom.2.2.1
  have hmh : mh = m0 := hh'_mom.eq_mass.symm.trans hmom3.eq_mass
  have huh : uh = u := by
    have h1 := hh'_mom.eq_momentum.symm.trans hmom3.eq_momentum
    rw [hmh] at h1
    have h2 := congrArg (fun v : Vec3 => m0⁻¹ • v) h1
    simpa only [inv_smul_smul₀ hm0.ne'] using h2
  have htemph : temph = temp := by
    have h1 := hh'_mom.eq_energy.symm.trans hmom3.eq_energy
    rw [hmh, huh] at h1
    have h2 := mul_left_cancel₀ hm0.ne' h1
    linarith
  -- Construct time-shifted 3D solution `hs s := h (t1 + s)`
  have hshift3 : IsMild3DSol p (fun s => h (t1 + s)) := by
    refine ⟨hsol3.meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),
      fun s hs z => hsol3.nonneg (t1 + s) (add_nonneg ht1 hs) z,
      fun T hT => by
        obtain ⟨B, hB, hb⟩ := hsol3.bounded_on_Icc (t1 + T) (add_nonneg ht1 hT)
        exact ⟨B, hB, fun s hs => hb (t1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩,
      ?_⟩
    -- Shift `z` by `-t1`: `shift3D (-t1)` is measure-preserving on `Torus3 × Vec3`
    have hmp_shift3 : MeasurePreserving (shift3D (-t1)) (volume : Measure (Torus3 × Vec3)) volume := by
      have hcont : Continuous (shift3D (-t1)) := by
        unfold shift3D
        exact (continuous_pi fun i : Fin 3 =>
          ((continuous_apply i).comp continuous_fst).add
            ((QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).comp
              (continuous_const.mul
                ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd)))).prodMk
          continuous_snd
      have hmeas : Measurable (shift3D (-t1)) := hcont.measurable
      refine ⟨hmeas, ?_⟩
      ext S hS
      rw [Measure.map_apply hmeas hS]
      change ((volume : Measure Torus3).prod (volume : Measure Vec3)) (shift3D (-t1) ⁻¹' S) =
        ((volume : Measure Torus3).prod (volume : Measure Vec3)) S
      rw [Measure.prod_apply_symm (hmeas hS), Measure.prod_apply_symm hS]
      refine lintegral_congr fun v => ?_
      let c : Torus3 := fun i => ((-t1) * v i : Torus1)
      have hU : MeasurableSet ((fun x : Torus3 => (x, v)) ⁻¹' S) :=
        (measurable_id.prodMk measurable_const) hS
      have hpre : (fun x : Torus3 => (x, v)) ⁻¹' (shift3D (-t1) ⁻¹' S) =
          (fun x : Torus3 => x + c) ⁻¹' ((fun x : Torus3 => (x, v)) ⁻¹' S) := rfl
      rw [hpre]
      exact (measurePreserving_add_right (volume : Measure Torus3) c).measure_preimage
        hU.nullMeasurableSet
    filter_upwards [hmp_shift3.quasiMeasurePreserving.ae hsol3.mild_eq] with z hz s hs
    have hadd : ∀ r : ℝ, shift3D r (shift3D (-t1) z) = shift3D (r - t1) z := fun r => by
      apply Prod.ext
      · funext i
        dsimp only [shift3D]
        rw [add_assoc]
        congr 1
        rw [← QuotientAddGroup.mk_add]
        congr 1
        ring
      · rfl
    have h1 := hz t1 ht1
    have h2 := hz (t1 + s) (add_nonneg ht1 hs)
    have h0_eq : shift3D t1 (shift3D (-t1) z) = z := by
      rw [hadd t1, sub_self]
      apply Prod.ext
      · funext i; simp [shift3D, zero_mul]
      · rfl
    have hs_eq : shift3D (t1 + s) (shift3D (-t1) z) = shift3D s z := by
      rw [hadd (t1 + s), add_sub_cancel_left]
    have h3 : IntervalIntegrable
        (fun r => Q (fun u => h r ((shift3D (r - t1) z).1, u)) z.2) volume t1 (t1 + s) := by
      have h3' := (h1.1.symm).trans h2.1
      refine h3'.congr fun r _ => ?_
      rw [hadd r]
      rfl
    have h4 : IntervalIntegrable
        (fun r => Q (fun u => h (t1 + r) ((shift3D r z).1, u)) z.2) volume 0 s := by
      have hcomp := h3.comp_add_right t1
      have hcomp' : IntervalIntegrable
          (fun r => Q (fun u => h (r + t1) ((shift3D (r + t1 - t1) z).1, u)) z.2) volume 0 s := by
        simpa only [sub_self, add_sub_cancel_left] using hcomp
      refine hcomp'.congr fun r _ => ?_
      rw [add_sub_cancel_right, add_comm r t1]
    have hint :
        (∫ r in (0 : ℝ)..s, Q (fun u => h (t1 + r) ((shift3D r z).1, u)) z.2) =
        (∫ r in (0 : ℝ)..(t1 + s), Q (fun u => h r ((shift3D r (shift3D (-t1) z)).1, u)) z.2) -
        (∫ r in (0 : ℝ)..t1, Q (fun u => h r ((shift3D r (shift3D (-t1) z)).1, u)) z.2) := by
      have hl : (∫ r in (0 : ℝ)..s, Q (fun u => h (t1 + r) ((shift3D r z).1, u)) z.2) =
          ∫ r in t1..(t1 + s), Q (fun u => h r ((shift3D (r - t1) z).1, u)) z.2 := by
        have heq : (fun r => Q (fun u => h (t1 + r) ((shift3D r z).1, u)) z.2) =
            fun r => Q (fun u => h (r + t1) ((shift3D ((r + t1) - t1) z).1, u)) z.2 := by
          funext r; rw [add_sub_cancel_right, add_comm t1 r]
        rw [heq, intervalIntegral.integral_comp_add_right
          (f := fun r => Q (fun u => h r ((shift3D (r - t1) z).1, u)) z.2) t1]
        simp [add_comm]
      rw [hl]
      have hcongr : (∫ r in t1..(t1 + s), Q (fun u => h r ((shift3D (r - t1) z).1, u)) z.2) =
          ∫ r in t1..(t1 + s), Q (fun u => h r ((shift3D r (shift3D (-t1) z)).1, u)) z.2 := by
        refine intervalIntegral.integral_congr fun r _ => ?_
        simp only [hadd r]
      rw [hcongr]
      have hcomb := intervalIntegral.integral_add_adjacent_intervals h1.1 ((h1.1.symm).trans h2.1)
      simp only [shift3D] at hcomb ⊢
      linarith
    refine ⟨h4, ?_⟩
    have heq1 := h1.2
    have heq2 := h2.2
    rw [h0_eq] at heq1
    rw [hs_eq] at heq2
    simp only [add_zero, shift3D] at heq1 heq2 hint ⊢
    linarith
  have huniq : ∀ s ≥ 0, h (t1 + s) =ᵐ[volume] h' s :=
    hh'_uniq (fun s => h (t1 + s)) hshift3 (by simp)
  -- Final bound for all `t ≥ 0`
  let C : ℝ := max 1 ((Cnear * r0 + (B1 + BM)) * Real.exp (lam * t1))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun t ht => ?_⟩
  by_cases hle : t ≤ t1
  · have hsup := hdiff_sup_le t ⟨ht, hle⟩
    have hnorm : weightedNorm1D p (fun xv => f t xv - M xv.2) ≤ B1 + BM := by
      unfold weightedNorm1D
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans
        (le_of_eq (ENNReal.toReal_ofReal (add_nonneg hB1 hBM)))
    have hexp : 1 ≤ Real.exp (lam * t1) * Real.exp (-lam * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc weightedNorm1D p (fun xv => f t xv - M xv.2)
        ≤ B1 + BM := hnorm
      _ ≤ (B1 + BM) * (Real.exp (lam * t1) * Real.exp (-lam * t)) :=
          le_mul_of_one_le_right (add_nonneg hB1 hBM) hexp
      _ ≤ (Cnear * r0 + (B1 + BM)) * Real.exp (lam * t1) * Real.exp (-lam * t) := by
          have : 0 ≤ Cnear * r0 := mul_nonneg hCnear.le hr0.le
          have : 0 ≤ Real.exp (lam * t1) := (Real.exp_pos _).le
          have : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
          nlinarith
      _ ≤ C * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · push Not at hle
    let s := t - t1
    have hs : 0 ≤ s := sub_nonneg.mpr hle.le
    have hts : t1 + s = t := add_sub_cancel t1 t
    have hae_eq : (fun xv : Torus3 × Vec3 => h t xv - M xv.2) =ᵐ[volume]
        (fun xv : Torus3 × Vec3 => h' s xv - maxwellian mh uh temph xv.2) := by
      rw [← hts, hmh, huh, htemph]
      filter_upwards [huniq s hs] with xv hxv
      rw [hxv]
    have hnorm_ae : weightedNorm3D p (fun xv => h t xv - M xv.2) =
        weightedNorm3D p (fun xv => h' s xv - maxwellian mh uh temph xv.2) := by
      unfold weightedNorm3D weightedSupENN3D
      congr 1
      refine essSup_congr_ae ?_
      filter_upwards [hae_eq] with xv hxv
      rw [hxv]
    rw [← hnorm_eq p t, hnorm_ae]
    have hdec := hh'_decay s hs
    rw [hmh, huh, htemph] at hdec
    have hdec2 : weightedNorm3D p (fun xv => h' s xv - M xv.2) ≤
        Cnear * r0 * Real.exp (lam * t1) * Real.exp (-lam * t) := by
      have hexp : Real.exp (-lam * s) = Real.exp (lam * t1) * Real.exp (-lam * t) := by
        rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
      rw [hexp] at hdec
      calc weightedNorm3D p (fun xv => h' s xv - M xv.2)
          ≤ Cnear * (Real.exp (lam * t1) * Real.exp (-lam * t)) *
              weightedNorm3D p (fun xv => h t1 xv - M xv.2) := hdec
        _ ≤ Cnear * (Real.exp (lam * t1) * Real.exp (-lam * t)) * r0 :=
            mul_le_mul_of_nonneg_left ht1_norm.le (by positivity)
        _ = Cnear * r0 * Real.exp (lam * t1) * Real.exp (-lam * t) := by ring
    rw [hmh, huh, htemph]
    refine hdec2.trans ?_
    have h1 : Cnear * r0 * Real.exp (lam * t1) ≤ C :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hB1 hBM))
        (Real.exp_pos _).le).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end BoltzmannRelaxation
