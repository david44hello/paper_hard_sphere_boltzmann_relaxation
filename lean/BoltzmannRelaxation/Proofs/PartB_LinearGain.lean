-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartB_LinearMild
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase
import all BoltzmannRelaxation.Proofs.PartB_LinearMild

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### The gain operators of the linearized equation -/

/-- `K` of a jointly measurable function is jointly measurable. -/
private lemma lin_K_meas_all {M : Vec3 → ℝ} (hMm : Measurable M)
    {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × NearPhase => linOpK M (fun w => f p.1 (p.2.1, w)) p.2.2) := by
  let A (p : (ℝ × NearPhase) × Vec3) := ‖p.1.2.2 - p.2‖ * f p.1.1 (p.1.2.1, p.2)
  have hA : Measurable A :=
    ((measurable_fst.snd.snd.sub measurable_snd).norm).mul
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  have hν : Measurable (fun p : ℝ × NearPhase => nu (fun w => f p.1 (p.2.1, w)) p.2.2) :=
    (hA.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let V (p : ((ℝ × NearPhase) × Vec3) × Sphere2) := vPost p.1.1.2.2 p.1.2 p.2.1
  let U (p : ((ℝ × NearPhase) × Vec3) × Sphere2) := wPost p.1.1.2.2 p.1.2 p.2.1
  have hV : Measurable V := by unfold V vPost; fun_prop
  have hU : Measurable U := by unfold U wPost; fun_prop
  let H (p : ((ℝ × NearPhase) × Vec3) × Sphere2) :=
    ‖p.1.1.2.2 - p.1.2‖ * (M (V p) * f p.1.1.1 (p.1.1.2.1, U p))
  have hH : Measurable H :=
    ((measurable_fst.fst.snd.snd.sub measurable_fst.snd).norm).mul
      ((hMm.comp hV).mul
        (hf.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk hU))))
  have hI : Measurable (fun p : (ℝ × NearPhase) × Vec3 => ∫ σ, H (p, σ) ∂sphereProb) :=
    (hH.stronglyMeasurable.integral_prod_right' (ν := sphereProb)).measurable
  have hQp : Measurable (fun p : ℝ × NearPhase =>
      Qplus M (fun w => f p.1 (p.2.1, w)) p.2.2) :=
    (hI.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (hQp.const_mul 2).sub ((hMm.comp measurable_snd.snd).mul hν)

private lemma lin_nu_meas {M : Vec3 → ℝ} (hMm : Measurable M) : Measurable (nu M) := by
  unfold nu
  exact (show Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) by
    fun_prop).stronglyMeasurable.integral_prod_right.measurable

private lemma lin_K_sub_near {q K A A' : ℝ} (hq : 6 < q) (hK : 0 ≤ K) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    {M g g' : Vec3 → ℝ} (hM : NearVBound q K M) (hg : NearVBound q A g) (hg' : NearVBound q A' g')
    (v : Vec3) :
    linOpK M (fun w => g w - g' w) v = linOpK M g v - linOpK M g' v := by
  have hd : NearVBound q (A + A') (fun w => g w - g' w) := by
    refine ⟨hg.1.sub hg'.1, fun w => ?_⟩
    have hw : 0 ≤ ang w ^ q := Real.rpow_nonneg (ang_pos w).le _
    calc ang w ^ q * |g w - g' w| ≤ ang w ^ q * (|g w| + |g' w|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ = ang w ^ q * |g w| + ang w ^ q * |g' w| := mul_add _ _ _
      _ ≤ A + A' := add_le_add (hg.2 w) (hg'.2 w)
  have hrep {B : ℝ} (hB : 0 ≤ B) {h : Vec3 → ℝ} (hh : NearVBound q B h) :
      linOpK M h v = 2 * ∫ z, nearKernel (-(1 / 2)) v M h z ∂nearPairMeasure := by
    rw [(near_kernel_integral hq hK hB hM hh (-(1 / 2)) v).2]
    unfold linOpK
    ring
  rw [hrep (add_nonneg hA hA') hd, hrep hA hg, hrep hA' hg', ← mul_sub,
    ← integral_sub (near_kernel_integral hq hK hA hM hg _ v).1
      (near_kernel_integral hq hK hA' hM hg' _ v).1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold nearKernel
  ring

private lemma lin_maxwellian_near {m0 temp q : ℝ} {u : Vec3} (hq : 0 ≤ q) (hm0 : 0 < m0)
    (htemp : 0 < temp) :
    0 ≤ nearEnvelope q (m0, u, temp) ∧
      NearVBound q (nearEnvelope q (m0, u, temp)) (maxwellian m0 u temp) := by
  refine ⟨(mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le,
    by unfold maxwellian; fun_prop, fun v => ?_⟩
  rw [abs_of_pos (maxwellian_pos hm0 htemp u v)]
  exact near_envelope_bound hq (p := (m0, u, temp)) hm0 htemp v

/-- `K` as a gain operator in the strong space. -/
private lemma lin_gain_X (hZ5 : ZhuCarlemanZ5) {m0 temp : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ LinGain (linXWeight (maxwellian m0 u temp)) (nu (maxwellian m0 u temp))
      (linOpK (maxwellian m0 u temp)) (1 / 2) Λ := by
  let M := maxwellian m0 u temp
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hν (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  refine ⟨2 * Ck + 1, by linarith, fun v => linXWeight_pos (hMp v), lin_nu_meas hMm,
    fun v => by linarith [hν v], by norm_num, by norm_num, fun f hf => lin_K_meas_all hMm hf,
    fun g g' A A' hA hA' hg hg' v => lin_K_sub hZ5 hm0 htemp hA hA' hg hg' v,
    fun g A hA hg v => ?_⟩
  refine ((lin_K_xBound hZ5 hm0 htemp hA hrow hg).2 v).trans ?_
  nlinarith [mul_nonneg hA (hν v)]

/-- `K` as a gain operator in the polynomially weighted space. -/
private lemma lin_gain_near (hZ5 : ZhuCarlemanZ5) {m0 temp q : ℝ} {u : Vec3}
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ α Λ : ℝ, 0 ≤ Λ ∧ LinGain (fun v => ang v ^ q) (nu (maxwellian m0 u temp))
      (linOpK (maxwellian m0 u temp)) α Λ := by
  let M := maxwellian m0 u temp
  obtain ⟨L, η, hL, hη, hgain⟩ := near_gain_margin hZ5 q m0 temp u hq hm0 htemp
  obtain ⟨hK, hM⟩ := lin_maxwellian_near (u := u) (by linarith : 0 ≤ q) hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hν (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  let Cν : ℝ := 2 * nearEnvelope q (m0, u, temp) * ∫ w, nearWeight w
  have hCν : 0 ≤ Cν := mul_nonneg (mul_nonneg (by norm_num) hK)
    (integral_nonneg fun _ => by unfold nearWeight; positivity)
  have hνle (v : Vec3) : nu M v ≤ Cν * ang v := by
    refine (le_abs_self _).trans ((near_frequency_bound hq hK hM v).trans_eq ?_)
    unfold Cν; ring
  let β : ℝ := min (1 / 2) (η / (Cν + 1))
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 2 := min_le_left _ _
  have hβν (v : Vec3) : β * nu M v ≤ η * ang v := by
    have ha := (ang_pos v).le
    calc β * nu M v ≤ (η / (Cν + 1)) * (Cν * ang v) :=
          mul_le_mul (min_le_right _ _) (hνle v) (hν v) (by positivity)
      _ = (η * ang v) * (Cν / (Cν + 1)) := by field_simp
      _ ≤ (η * ang v) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = η * ang v := mul_one _
  refine ⟨1 - β, 2 * L, by positivity, fun v => Real.rpow_pos_of_pos (ang_pos v) _,
    lin_nu_meas hMm, fun v => by linarith [hν v], by linarith, by linarith,
    fun f hf => lin_K_meas_all hMm hf,
    fun g g' A A' hA hA' hg hg' v => lin_K_sub_near hq hK hA hA' hM hg hg' v,
    fun g A hA hg v => ?_⟩
  have h1 := hgain g A hA hg v
  have h2 : 2 * Qbilin M g v + nu M v * g v = linOpK M g v := by
    rw [lin_two_Qbilin_eq_L]; unfold linOpL; ring
  change ang v ^ q * |2 * Qbilin M g v + nu M v * g v| ≤ A * (nu M v + L - η * ang v) at h1
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : nu M v + L - η * ang v ≤ (1 - β) * (nu M v + 2 * L) := by nlinarith [hβν v]
  calc A * (nu M v + L - η * ang v) ≤ A * ((1 - β) * (nu M v + 2 * L)) :=
        mul_le_mul_of_nonneg_left h3 hA
    _ = (1 - β) * A * (nu M v + 2 * L) := by ring

/-- `K` restricted to large velocities is dominated by the damping. -/
private lemma lin_gain_large (hZ5 : ZhuCarlemanZ5) {m0 temp q : ℝ} {u : Vec3}
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ α ls R : ℝ, 0 < ls ∧ 1 ≤ R ∧ LinGain (fun v => ang v ^ q) (nu (maxwellian m0 u temp))
      (fun g v => if R ≤ ‖v‖ then linOpK (maxwellian m0 u temp) g v else 0) α (-ls) := by
  let M := maxwellian m0 u temp
  obtain ⟨η1, R, hη1, hη1', hR, hgain⟩ := lem_gainlarge hZ5 q m0 temp u hq hm0 htemp
  obtain ⟨hK, hM⟩ := lin_maxwellian_near (u := u) (by linarith : 0 ≤ q) hm0 htemp
  obtain ⟨c, hc, hνlow⟩ := near_nu_M_ang_lower m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hν (v : Vec3) : c ≤ nu M v :=
    (le_mul_of_one_le_right hc.le (one_le_ang v)).trans (hνlow v)
  have hrate (v : Vec3) : (1 - 2 * η1) * nu M v ≤ (1 - η1) * (nu M v + -(η1 * c)) := by
    nlinarith [hν v, mul_pos hη1 hc, mul_nonneg hη1.le (sub_nonneg.mpr (hν v)),
      mul_pos (mul_pos hη1 hη1) hc]
  have hrate0 (v : Vec3) : 0 ≤ nu M v + -(η1 * c) := by nlinarith [hν v]
  refine ⟨1 - η1, η1 * c, R, by positivity, hR, fun v => Real.rpow_pos_of_pos (ang_pos v) _,
    lin_nu_meas hMm, hrate0, by linarith, by linarith, fun f hf => ?_,
    fun g g' A A' hA hA' hg hg' v => ?_, fun H A hA hH v => ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const measurable_snd.snd.norm)
      (lin_K_meas_all hMm hf) measurable_const
  · by_cases hv : R ≤ ‖v‖
    · simp only [if_pos hv]
      exact lin_K_sub_near hq hK hA hA' hM hg hg' v
    · simp only [if_neg hv, sub_zero]
  · have hw : 0 ≤ ang v ^ q := Real.rpow_nonneg (ang_pos v).le _
    by_cases hv : R ≤ ‖v‖
    swap
    · simp only [if_neg hv, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by linarith) hA) (hrate0 v)
    simp only [if_pos hv]
    let g : Vec3 → ℝ := fun w => |H w|
    have hgm : Measurable g := continuous_abs.measurable.comp hH.1
    have hgnn (w : Vec3) : 0 ≤ g w := abs_nonneg _
    have hg : NearVBound q A g := ⟨hgm, fun w => by simpa only [g, abs_abs] using hH.2 w⟩
    have hQ1 : |Qplus M H v| ≤ Qplus M g v := by
      obtain ⟨hi1, he1⟩ := near_kernel_integral hq hK hA hM hH 0 v
      obtain ⟨hi2, he2⟩ := near_kernel_integral hq hK hA hM hg 0 v
      simp only [zero_mul, add_zero] at he1 he2
      rw [← he1, ← he2]
      refine abs_integral_le_integral_abs.trans (integral_mono hi1.abs hi2 fun z => ?_)
      change |‖v - z.1‖ * (M (vPost v z.1 z.2.1) * H (wPost v z.1 z.2.1) + 0 * _)| ≤
        ‖v - z.1‖ * (M (vPost v z.1 z.2.1) * |H (wPost v z.1 z.2.1)| + 0 * _)
      simp only [zero_mul, add_zero, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_pos (hMp _)]
      exact le_rfl
    have hνH : |M v * nu H v| ≤ M v * nu g v := by
      rw [abs_mul, abs_of_pos (hMp v)]
      refine mul_le_mul_of_nonneg_left ?_ (hMp v).le
      unfold nu
      refine abs_integral_le_integral_abs.trans
        (integral_mono (near_frequency_integrable hq hA hH v).abs
          (near_frequency_integrable hq hA hg v) fun w => ?_)
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    have habs : |linOpK M H v| ≤ 2 * Qplus M g v + M v * nu g v := by
      unfold linOpK
      have h1 := abs_sub (2 * Qplus M H v) (M v * nu H v)
      rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hsup : weightedSupENNVel q g ≤ ENNReal.ofReal A := by
      unfold weightedSupENNVel
      exact essSup_le_of_ae_le _ (Eventually.of_forall fun w => ENNReal.ofReal_le_ofReal (hg.2 w))
    have hgnorm : weightedNormVel q g ≤ A := by
      unfold weightedNormVel
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans
        (le_of_eq (ENNReal.toReal_ofReal hA))
    have hgl := hgain g hgm hgnn (lt_of_le_of_lt hsup ENNReal.ofReal_lt_top) v hv
    calc ang v ^ q * |linOpK M H v| ≤ ang v ^ q * (2 * Qplus M g v + M v * nu g v) :=
          mul_le_mul_of_nonneg_left habs hw
      _ ≤ (1 - 2 * η1) * nu M v * weightedNormVel q g := hgl
      _ ≤ (1 - 2 * η1) * nu M v * A :=
          mul_le_mul_of_nonneg_left hgnorm (mul_nonneg (by linarith) (hc.le.trans (hν v)))
      _ ≤ ((1 - η1) * (nu M v + -(η1 * c))) * A := mul_le_mul_of_nonneg_right (hrate v) hA
      _ = (1 - η1) * A * (nu M v + -(η1 * c)) := by ring

/-! ### Moments and the hydrodynamic part -/

/-- The coefficient of `g` along the `i`-th collision invariant. -/
private noncomputable def linCoef (m0 temp : ℝ) (u : Vec3) (g : NearPhase → ℝ) (i : Fin 5) : ℝ :=
  ∫ y : NearPhase, g y * linBasis m0 temp u i y.2

/-- The hydrodynamic function with coefficients `c`. -/
private noncomputable def linHyd (m0 temp : ℝ) (u : Vec3) (c : Fin 5 → ℝ) (z : NearPhase) : ℝ :=
  (∑ i : Fin 5, c i * linBasis m0 temp u i z.2) * maxwellian m0 u temp z.2

private lemma lin_moment_bound {q A C : ℝ} (hq : 6 < q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {g : NearPhase → ℝ} (hgm : Measurable g) (hgb : ∀ z, ang z.2 ^ q * |g z| ≤ A)
    {ψ : Vec3 → ℝ} (hψm : Measurable ψ) (hψ : ∀ v, |ψ v| ≤ C * ang v ^ 2) :
    Integrable (fun y : NearPhase => g y * ψ y.2) ∧
      |∫ y : NearPhase, g y * ψ y.2| ≤ C * A * ∫ v : Vec3, nearWeight v := by
  obtain ⟨hW, hWe⟩ := near_lift_integral nearWeight
    (by unfold nearWeight; fun_prop) nearWeight_integrable
  have hpt (y : NearPhase) : |g y * ψ y.2| ≤ C * A * nearWeight y.2 := by
    rw [abs_mul]
    calc |g y| * |ψ y.2| ≤ |g y| * (C * ang y.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (hψ _) (abs_nonneg _)
      _ = C * (|g y| * ang y.2 ^ 2) := by ring
      _ ≤ C * (A * nearWeight y.2) :=
          mul_le_mul_of_nonneg_left (near_perturbation_weight hq hA y.2 (g y) (hgb y)) hC
      _ = C * A * nearWeight y.2 := by ring
  have hi : Integrable (fun y : NearPhase => g y * ψ y.2) :=
    (hW.const_mul (C * A)).mono' (hgm.mul (hψm.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall hpt)
  refine ⟨hi, ?_⟩
  calc |∫ y : NearPhase, g y * ψ y.2| ≤ ∫ y : NearPhase, |g y * ψ y.2| := abs_integral_le_integral_abs
    _ ≤ ∫ y : NearPhase, C * A * nearWeight y.2 := integral_mono hi.abs (hW.const_mul _) hpt
    _ = C * A * ∫ v : Vec3, nearWeight v := by rw [integral_const_mul, hWe]

private lemma lin_norm_sq_coord (v : Vec3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma lin_coord_abs_le (v : Vec3) (j : Fin 3) : |v j| ≤ 1 * ang v ^ 2 := by
  have h1 : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  rw [ang_sq]
  nlinarith [sq_nonneg (‖v‖ - 1)]

/-- Zero mass, momentum and energy mean that the five coefficients vanish. -/
private lemma lin_zero_moments_iff {m0 temp q A : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp)
    (hq : 6 < q) (hA : 0 ≤ A) {g : NearPhase → ℝ} (hgm : Measurable g)
    (hgb : ∀ z, ang z.2 ^ q * |g z| ≤ A) :
    NearZeroMoments g ↔ ∀ i, linCoef m0 temp u g i = 0 := by
  have hbase {ψ : Vec3 → ℝ} (hψm : Measurable ψ) {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ v, |ψ v| ≤ C * ang v ^ 2) :
      Integrable (fun y : NearPhase => g y * ψ y.2) :=
    (lin_moment_bound hq hA hC hgm hgb hψm hψ).1
  have hi0 : Integrable (fun y : NearPhase => g y * (1 : ℝ)) :=
    hbase (ψ := fun _ => 1) measurable_const zero_le_one fun v => by
      rw [abs_one, one_mul, ang_sq]; linarith [sq_nonneg ‖v‖]
  have hiv (j : Fin 3) : Integrable (fun y : NearPhase => g y * y.2 j) :=
    hbase (ψ := fun v => v j) (by fun_prop) zero_le_one fun v => lin_coord_abs_le v j
  have hie : Integrable (fun y : NearPhase => g y * ‖y.2‖ ^ 2) :=
    hbase (ψ := fun v => ‖v‖ ^ 2) (by fun_prop) zero_le_one fun v => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul, ang_sq]; linarith
  let a0 : ℝ := ∫ y : NearPhase, g y * (1 : ℝ)
  let av : Fin 3 → ℝ := fun j => ∫ y : NearPhase, g y * y.2 j
  let ae : ℝ := ∫ y : NearPhase, g y * ‖y.2‖ ^ 2
  have hmass : mass3D g = a0 := by unfold mass3D a0; simp only [mul_one]
  have hen : energy3D g = ae := by
    unfold energy3D ae
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hmom (j : Fin 3) : (momentum3D g) j = av j := by
    let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    have hfi : Integrable (fun z : NearPhase => g z • z.2) := by
      have h1 : Integrable (fun y : NearPhase => |g y| * (1 + ‖y.2‖ ^ 2)) := by
        have h2 : Integrable (fun y : NearPhase => |g y * (1 : ℝ)| + |g y * ‖y.2‖ ^ 2|) :=
          hi0.abs.add hie.abs
        refine h2.congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_one, abs_of_nonneg (sq_nonneg ‖y.2‖)]
        ring
      refine h1.mono' (hgm.smul measurable_snd).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖y.2‖ - 1)]) (abs_nonneg _)
    have hL := L.integral_comp_comm hfi
    change (∫ z : NearPhase, g z • z.2) j = ∫ y : NearPhase, g y * y.2 j
    simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using hL.symm
  have hraw0 : (∫ y : NearPhase, g y * linRawBasis u temp 0 y.2) = a0 := rfl
  have hrawv (i : Fin 5) (j : Fin 3) (hij : ∀ v, linRawBasis u temp i v = v j - u j) :
      (∫ y : NearPhase, g y * linRawBasis u temp i y.2) = av j - u j * a0 := by
    have h1 : (fun y : NearPhase => g y * linRawBasis u temp i y.2) =
        fun y => g y * y.2 j - u j * (g y * 1) := by funext y; rw [hij]; ring
    rw [h1, integral_sub (hiv j) (hi0.const_mul _), integral_const_mul]
  have hraw4 : (∫ y : NearPhase, g y * linRawBasis u temp 4 y.2) =
      ae - 2 * u 0 * av 0 - 2 * u 1 * av 1 - 2 * u 2 * av 2 + (‖u‖ ^ 2 - 3 * temp) * a0 := by
    have h1 : (fun y : NearPhase => g y * linRawBasis u temp 4 y.2) =
        fun y => g y * ‖y.2‖ ^ 2 - 2 * u 0 * (g y * y.2 0) - 2 * u 1 * (g y * y.2 1) -
          2 * u 2 * (g y * y.2 2) + (‖u‖ ^ 2 - 3 * temp) * (g y * 1) := by
      funext y
      change g y * (‖y.2 - u‖ ^ 2 - 3 * temp) = _
      rw [lin_norm_sq_coord (y.2 - u), lin_norm_sq_coord y.2, lin_norm_sq_coord u]
      simp only [PiLp.sub_apply]
      ring
    have i1 : Integrable (fun y : NearPhase => g y * ‖y.2‖ ^ 2 - 2 * u 0 * (g y * y.2 0)) :=
      hie.sub ((hiv 0).const_mul _)
    have i2 : Integrable (fun y : NearPhase => g y * ‖y.2‖ ^ 2 - 2 * u 0 * (g y * y.2 0) -
        2 * u 1 * (g y * y.2 1)) := i1.sub ((hiv 1).const_mul _)
    have i3 : Integrable (fun y : NearPhase => g y * ‖y.2‖ ^ 2 - 2 * u 0 * (g y * y.2 0) -
        2 * u 1 * (g y * y.2 1) - 2 * u 2 * (g y * y.2 2)) := i2.sub ((hiv 2).const_mul _)
    rw [h1, integral_add i3 (hi0.const_mul _), integral_sub i2 ((hiv 2).const_mul _),
      integral_sub i1 ((hiv 1).const_mul _), integral_sub hie ((hiv 0).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  have hcoef (i : Fin 5) : linCoef m0 temp u g i = 0 ↔
      (∫ y : NearPhase, g y * linRawBasis u temp i y.2) = 0 := by
    have hne : (Real.sqrt (∫ w : Vec3, linRawBasis u temp i w ^ 2 * maxwellian m0 u temp w))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne'
    have h1 : linCoef m0 temp u g i =
        (Real.sqrt (∫ w : Vec3, linRawBasis u temp i w ^ 2 * maxwellian m0 u temp w))⁻¹ *
          ∫ y : NearPhase, g y * linRawBasis u temp i y.2 := by
      unfold linCoef linBasis
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [h1, mul_eq_zero, or_iff_right hne]
  have hv1 := hrawv 1 0 fun _ => rfl
  have hv2 := hrawv 2 1 fun _ => rfl
  have hv3 := hrawv 3 2 fun _ => rfl
  constructor
  · rintro ⟨h0, hm, he⟩
    rw [hmass] at h0
    rw [hen] at he
    have hj (j : Fin 3) : av j = 0 := by rw [← hmom j, hm, PiLp.zero_apply]
    intro i
    rw [hcoef]
    fin_cases i
    · exact hraw0.trans h0
    · exact hv1.trans (by rw [hj, h0]; ring)
    · exact hv2.trans (by rw [hj, h0]; ring)
    · exact hv3.trans (by rw [hj, h0]; ring)
    · exact hraw4.trans (by rw [hj, hj, hj, h0, he]; ring)
  · intro h
    have h' (i : Fin 5) := (hcoef i).mp (h i)
    have h0 : a0 = 0 := hraw0.symm.trans (h' 0)
    have hv1' : av 0 = 0 := by have := hv1.symm.trans (h' 1); rw [h0] at this; linarith
    have hv2' : av 1 = 0 := by have := hv2.symm.trans (h' 2); rw [h0] at this; linarith
    have hv3' : av 2 = 0 := by have := hv3.symm.trans (h' 3); rw [h0] at this; linarith
    have he' : ae = 0 := by
      have := hraw4.symm.trans (h' 4); rw [h0, hv1', hv2', hv3'] at this; linarith
    refine ⟨hmass.trans h0, ?_, hen.trans he'⟩
    ext j
    rw [hmom j, PiLp.zero_apply]
    fin_cases j
    · exact hv1'
    · exact hv2'
    · exact hv3'

/-- Hydrodynamic functions are bounded in the strong space by their coefficients. -/
private lemma lin_hyd_xBound {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Cx : ℝ, 0 < Cx ∧ ∀ (c : Fin 5 → ℝ) (B : ℝ), 0 ≤ B → (∀ i, |c i| ≤ B) →
      ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |linHyd m0 temp u c z| ≤ Cx * B := by
  obtain ⟨C, hC, hb⟩ := linBasis_xBound hm0 htemp (u := u)
  refine ⟨5 * C, by positivity, fun c B hB hc z => ?_⟩
  have hw := (linXWeight_pos (maxwellian_pos hm0 htemp u z.2)).le
  have h1 : linHyd m0 temp u c z = ∑ i : Fin 5, c i * (linBasis m0 temp u i z.2 * maxwellian m0 u temp z.2) := by
    unfold linHyd
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  calc _ ≤ linXWeight (maxwellian m0 u temp) z.2 *
        ∑ i : Fin 5, |c i * (linBasis m0 temp u i z.2 * maxwellian m0 u temp z.2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ = ∑ i : Fin 5, |c i| * (linXWeight (maxwellian m0 u temp) z.2 *
          |linBasis m0 temp u i z.2 * maxwellian m0 u temp z.2|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ _i : Fin 5, B * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hc i) ((hb i).2 z.2)
          (mul_nonneg hw (abs_nonneg _)) hB
    _ = 5 * C * B := by simp; ring

private lemma lin_hyd_meas (m0 temp : ℝ) (u : Vec3) (c : Fin 5 → ℝ) :
    Measurable (linHyd m0 temp u c) := by
  have h1 : Measurable (fun v : Vec3 => (∑ i : Fin 5, c i * linBasis m0 temp u i v) *
      maxwellian m0 u temp v) :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_const.mul (linRawBasis_cont u temp i).measurable)).mul (by unfold maxwellian; fun_prop)
  exact h1.comp measurable_snd

/-- The coefficients of a hydrodynamic function. -/
private lemma lin_hyd_coef {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp)
    (c : Fin 5 → ℝ) (k : Fin 5) : linCoef m0 temp u (linHyd m0 temp u c) k = c k := by
  let M := maxwellian m0 u temp
  obtain ⟨hint, _, _⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  have hterm (i : Fin 5) :
      Integrable (fun v => c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) := by
    have heq : (fun v => c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) =
        fun v => (c i * ((Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹ *
          (Real.sqrt (∫ w, linRawBasis u temp k w ^ 2 * M w))⁻¹)) *
          (linRawBasis u temp i v * linRawBasis u temp k v * M v) := by
      funext v; unfold linBasis M; ring
    rw [heq]; exact (hint i k).const_mul _
  let Ψ : Vec3 → ℝ := fun v => ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)
  have hΨi : Integrable Ψ := integrable_finsetSum _ fun i _ => hterm i
  have hΨm : Measurable Ψ := by
    have hMm : Measurable M := by unfold M maxwellian; fun_prop
    have hem (i : Fin 5) : Measurable (linBasis m0 temp u i) :=
      measurable_const.mul (linRawBasis_cont u temp i).measurable
    exact Finset.measurable_sum _ fun i _ => ((((hem i).mul (hem k)).mul hMm).const_mul _)
  have h1 : linCoef m0 temp u (linHyd m0 temp u c) k = ∫ z : NearPhase, Ψ z.2 := by
    unfold linCoef linHyd
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Ψ]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, (near_lift_integral Ψ hΨm hΨi).2]
  unfold Ψ
  rw [integral_finsetSum _ fun i _ => hterm i]
  have h2 (i : Fin 5) : (∫ v, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) =
      if i = k then c i else 0 := by
    rw [integral_const_mul, linBasis_orthonormal hm0 htemp i k]
    by_cases h : i = k <;> simp [h]
  simp_rw [h2]
  simp

/-- Hydrodynamic functions are annihilated by the linearized operator. -/
private lemma lin_hyd_L_zero {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp)
    (c : Fin 5 → ℝ) (x : Torus3) (v : Vec3) :
    linOpL (maxwellian m0 u temp) (fun w => linHyd m0 temp u c (x, w)) v = 0 := by
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  let ψ : Vec3 → ℝ := fun v => ∑ i : Fin 5, c i * linBasis m0 temp u i v
  have hψm : Measurable ψ := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable)
  have hψb (v : Vec3) : |ψ v| ≤ ((∑ i : Fin 5, |c i|) * Ce) * ang v ^ 2 := by
    calc |∑ i : Fin 5, c i * linBasis m0 temp u i v|
        ≤ ∑ i : Fin 5, |c i * linBasis m0 temp u i v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 5, |c i| * (Ce * ang v ^ 2) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd i v) (abs_nonneg _)
      _ = ((∑ i : Fin 5, |c i|) * Ce) * ang v ^ 2 := by rw [← Finset.sum_mul]; ring
  have hψinv (v w : Vec3) (σ : Sphere2) : ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1) := by
    unfold ψ
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold linBasis
    have hinv := linRawBasis_inv u temp i v w σ
    linear_combination c i * (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 *
      maxwellian m0 u temp w))⁻¹ * hinv
  exact lin_L_collision_invariant_zero hm0 htemp ψ hψm hψb hψinv v

/-- Splitting off the hydrodynamic part leaves a function with zero moments. -/
private lemma lin_hyd_split {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
      (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) →
      ∃ (c : Fin 5 → ℝ) (a : NearPhase → ℝ), Measurable a ∧ NearZeroMoments a ∧
        (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |a z| ≤ Cq * A) ∧
        ∀ z, g z = a z + linHyd m0 temp u c z := by
  let M := maxwellian m0 u temp
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  obtain ⟨Cx, hCx, hhyd⟩ := lin_hyd_xBound hm0 htemp (u := u)
  let Jw : ℝ := ∫ v : Vec3, nearWeight v
  have hJw : 0 ≤ Jw := integral_nonneg fun _ => by unfold nearWeight; positivity
  let C7 : ℝ := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
  have hC7 : 0 ≤ C7 := Real.sqrt_nonneg _
  let C1 : ℝ := Ce * C7 * Jw
  have hC1 : 0 ≤ C1 := by unfold C1; positivity
  refine ⟨1 + Cx * C1, by positivity, fun g A hA hgm hgb => ?_⟩
  have h7 {f : NearPhase → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfm : Measurable f)
      (hfb : ∀ z, linXWeight M z.2 * |f z| ≤ B) (z : NearPhase) : ang z.2 ^ (7 : ℝ) * |f z| ≤ C7 * B :=
    (lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hB
      (g := fun w => f (z.1, w))
      ⟨hfm.comp (measurable_const.prodMk measurable_id), fun w => hfb (z.1, w)⟩).2 z.2
  have hem (i : Fin 5) : Measurable (linBasis m0 temp u i) :=
    measurable_const.mul (linRawBasis_cont u temp i).measurable
  let c : Fin 5 → ℝ := linCoef m0 temp u g
  have hgi (i : Fin 5) := lin_moment_bound (by norm_num : (6 : ℝ) < 7) (mul_nonneg hC7 hA) hCe.le hgm
    (h7 hA hgm hgb) (hem i) (hbd i)
  have hc (i : Fin 5) : |c i| ≤ C1 * A := (hgi i).2.trans_eq (by unfold C1 Jw; ring)
  have hC1A : 0 ≤ C1 * A := mul_nonneg hC1 hA
  have hpb := hhyd c (C1 * A) hC1A hc
  have hpm := lin_hyd_meas m0 temp u c
  have hpi (i : Fin 5) := (lin_moment_bound (by norm_num : (6 : ℝ) < 7)
    (mul_nonneg hC7 (mul_nonneg hCx.le hC1A)) hCe.le hpm
    (h7 (mul_nonneg hCx.le hC1A) hpm hpb) (hem i) (hbd i)).1
  let a : NearPhase → ℝ := fun z => g z - linHyd m0 temp u c z
  have ham : Measurable a := hgm.sub hpm
  have hab (z : NearPhase) : linXWeight M z.2 * |a z| ≤ (1 + Cx * C1) * A := by
    have hw := (linXWeight_pos (maxwellian_pos hm0 htemp u z.2)).le
    calc linXWeight M z.2 * |g z - linHyd m0 temp u c z|
        ≤ linXWeight M z.2 * (|g z| + |linHyd m0 temp u c z|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ = linXWeight M z.2 * |g z| + linXWeight M z.2 * |linHyd m0 temp u c z| := mul_add _ _ _
      _ ≤ A + Cx * (C1 * A) := add_le_add (hgb z) (hpb z)
      _ = (1 + Cx * C1) * A := by ring
  have haA : 0 ≤ (1 + Cx * C1) * A := by positivity
  refine ⟨c, a, ham, ?_, hab, fun z => by unfold a; ring⟩
  rw [lin_zero_moments_iff hm0 htemp (by norm_num : (6 : ℝ) < 7) (mul_nonneg hC7 haA) ham
    (h7 haA ham hab) (u := u)]
  intro k
  have h1 : linCoef m0 temp u a k = linCoef m0 temp u g k - linCoef m0 temp u (linHyd m0 temp u c) k := by
    unfold linCoef
    rw [← integral_sub (hgi k).1 (hpi k)]
    exact integral_congr_ae (Eventually.of_forall fun z => by unfold a; ring)
  rw [h1, lin_hyd_coef hm0 htemp c k]
  exact sub_self _

end BoltzmannRelaxation
