-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Local/Global Projections, Separability, and Exponential `Y`-Decay -/

private noncomputable def linProjLoc (m0 temp : ℝ) (u : Vec3) (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (∑ i : Fin 5, (∫ w : Vec3, g w * linBasis m0 temp u i w) * linBasis m0 temp u i v) *
    maxwellian m0 u temp v

private noncomputable def linProjGlob (m0 temp : ℝ) (u : Vec3) (g : NearPhase → ℝ) (z : NearPhase) : ℝ :=
  (∑ i : Fin 5, (∫ y : NearPhase, g y * linBasis m0 temp u i y.2) * linBasis m0 temp u i z.2) *
    maxwellian m0 u temp z.2

private lemma linBasis_bound {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ i : Fin 5, ∀ v : Vec3, |linBasis m0 temp u i v| ≤ Ce * ang v ^ 2 := by
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  obtain ⟨Cb, hCb, hbd⟩ := linRawBasis_bound u temp
  let M := maxwellian m0 u temp
  let α : Fin 5 → ℝ := fun i => (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹
  let Amax : ℝ := ∑ i : Fin 5, α i
  have hAmax : 0 < Amax :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))) Finset.univ_nonempty
  refine ⟨Amax * Cb, mul_pos hAmax hCb, fun i v => ?_⟩
  unfold linBasis
  have hαi : 0 ≤ α i := (inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))).le
  have hle : α i ≤ Amax :=
    Finset.single_le_sum (fun j _ => (inv_pos.mpr (Real.sqrt_pos.mpr (hpos j))).le) (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg hαi]
  calc α i * |linRawBasis u temp i v|
      ≤ Amax * (Cb * ang v ^ 2) := mul_le_mul hle (hbd i v) (abs_nonneg _) hAmax.le
    _ = Amax * Cb * ang v ^ 2 := by ring

private lemma linBasis_xBound {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 5,
      LinXBound (maxwellian m0 u temp) C (fun v => linBasis m0 temp u i v * maxwellian m0 u temp v) := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  let K8 := nearEnvelope 8 (m0, u, temp)
  have hK8 : 0 < K8 := mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)
  refine ⟨Ce * Real.sqrt K8, mul_pos hCe (Real.sqrt_pos.mpr hK8), fun i => ?_⟩
  refine ⟨(measurable_const.mul (linRawBasis_cont u temp i).measurable).mul hMm, fun v => ?_⟩
  unfold linXWeight
  rw [abs_mul, abs_of_pos (hMp v)]
  have hsqrt : Real.sqrt (M v) * ang v ^ 4 ≤ Real.sqrt K8 := by
    have hM8 : ang v ^ (8 : ℝ) * M v ≤ K8 :=
      near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
    have hsq : (Real.sqrt (M v) * ang v ^ 4) ^ 2 = ang v ^ (8 : ℝ) * M v := by
      have ha := ang_pos v
      have hp : (ang v ^ 4) ^ 2 = ang v ^ (8 : ℝ) := by
        rw [← pow_mul, show (4 : ℕ) * 2 = 8 by norm_num, ← Real.rpow_natCast (ang v) 8]; norm_num
      rw [mul_pow, Real.sq_sqrt (hMp v).le, hp, mul_comm]
    have h1 := Real.sqrt_le_sqrt hM8
    rwa [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (ang_pos v).le 4))] at h1
  have hcancel : ang v ^ 2 / Real.sqrt (M v) * (|linBasis m0 temp u i v| * M v) =
      ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v) := by
    have hr := (Real.sqrt_pos.mpr (hMp v)).ne'
    have hsq : M v / Real.sqrt (M v) = Real.sqrt (M v) := by
      rw [div_eq_iff hr, Real.mul_self_sqrt (hMp v).le]
    calc ang v ^ 2 / Real.sqrt (M v) * (|linBasis m0 temp u i v| * M v)
        = ang v ^ 2 * |linBasis m0 temp u i v| * (M v / Real.sqrt (M v)) := by ring
      _ = ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v) := by rw [hsq]
  rw [hcancel]
  calc ang v ^ 2 * |linBasis m0 temp u i v| * Real.sqrt (M v)
      ≤ ang v ^ 2 * (Ce * ang v ^ 2) * Real.sqrt (M v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd i v) (sq_nonneg _)) (Real.sqrt_nonneg _)
    _ = Ce * (Real.sqrt (M v) * ang v ^ 4) := by ring
    _ ≤ Ce * Real.sqrt K8 := mul_le_mul_of_nonneg_left hsqrt hCe.le

set_option maxHeartbeats 1600000 in
private lemma linProjLoc_properties
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) {m0 temp : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ CP cgap : ℝ, 0 < CP ∧ 0 < cgap ∧
      ∀ (g : Vec3 → ℝ) (A : ℝ), 0 ≤ A → LinXBound M A g →
        LinXBound M (CP * A) (linProjLoc m0 temp u g) ∧
        (∀ v, linOpL M (linProjLoc m0 temp u g) v = 0) ∧
        (∀ v, linOpL M (fun w => g w - linProjLoc m0 temp u g w) v = linOpL M g v) ∧
        (Integrable (fun v => nu M v * g v ^ 2 / M v) →
          Integrable (fun v => nu M v * (g v - linProjLoc m0 temp u g v) ^ 2 / M v) ∧
          cgap * (∫ v : Vec3, nu M v * (g v - linProjLoc m0 temp u g v) ^ 2 / M v) ≤
            ∫ v : Vec3, (nu M v * g v ^ 2 / M v - linOpK M g v * g v / M v)) := by
  intro M
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  obtain ⟨Cx, hCx, hxb⟩ := linBasis_xBound hm0 htemp (u := u)
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  obtain ⟨_, ⟨cgap, hcgap, hgap⟩⟩ := lem_grad hZ5 hCIP m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hνm : Measurable (nu M) := by
    unfold nu
    exact (show Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  let J := ∫ w : Vec3, nearWeight w
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold nearWeight; positivity
  let C7 := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
  have hC7 : 0 ≤ C7 := Real.sqrt_nonneg _
  let KM7 := nearEnvelope 7 (m0, u, temp)
  have hKM7 : 0 ≤ KM7 := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hM7 : NearVBound 7 KM7 M := by
    refine ⟨hMm, fun v => ?_⟩
    rw [abs_of_pos (hMp v)]
    exact near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
  let CP : ℝ := 5 * (Ce * C7 * J + 1) * Cx
  have hCP : 0 < CP := by unfold CP; positivity
  refine ⟨CP, cgap, hCP, hcgap, fun g A hA hg => ?_⟩
  let c : Fin 5 → ℝ := fun i => ∫ w : Vec3, g w * linBasis m0 temp u i w
  have hc_int (i : Fin 5) : Integrable (fun w : Vec3 => g w * linBasis m0 temp u i w) := by
    have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hg
    refine (nearWeight_integrable.const_mul (Ce * (C7 * A))).mono'
      (hg.1.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable)).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    calc |g w| * |linBasis m0 temp u i w|
        ≤ |g w| * (Ce * ang w ^ 2) := mul_le_mul_of_nonneg_left (hbd i w) (abs_nonneg _)
      _ = Ce * (|g w| * ang w ^ 2) := by ring
      _ ≤ Ce * (C7 * A * nearWeight w) :=
          mul_le_mul_of_nonneg_left
            (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg hC7 hA) w (g w) (h7.2 w)) hCe.le
      _ = Ce * (C7 * A) * nearWeight w := by ring
  have hc_bd (i : Fin 5) : |c i| ≤ Ce * C7 * J * A := by
    have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hg
    calc |∫ w, g w * linBasis m0 temp u i w|
        ≤ ∫ w, |g w * linBasis m0 temp u i w| := abs_integral_le_integral_abs
      _ ≤ ∫ w, (Ce * (C7 * A)) * nearWeight w := by
          refine integral_mono (hc_int i).abs (nearWeight_integrable.const_mul _) fun w => ?_
          rw [abs_mul]
          calc |g w| * |linBasis m0 temp u i w|
              ≤ |g w| * (Ce * ang w ^ 2) := mul_le_mul_of_nonneg_left (hbd i w) (abs_nonneg _)
            _ = Ce * (|g w| * ang w ^ 2) := by ring
            _ ≤ Ce * (C7 * A * nearWeight w) :=
                mul_le_mul_of_nonneg_left
                  (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg hC7 hA) w (g w) (h7.2 w)) hCe.le
            _ = Ce * (C7 * A) * nearWeight w := by ring
      _ = Ce * C7 * J * A := by rw [integral_const_mul]; unfold J; ring
  have hP_x : LinXBound M (CP * A) (linProjLoc m0 temp u g) := by
    refine ⟨(Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable)).mul hMm, fun v => ?_⟩
    unfold linProjLoc
    have hrew : (∑ i : Fin 5, c i * linBasis m0 temp u i v) * M v =
        ∑ i : Fin 5, c i * (linBasis m0 temp u i v * M v) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    change linXWeight M v * |(∑ i : Fin 5, c i * linBasis m0 temp u i v) * M v| ≤ CP * A
    rw [hrew]
    calc linXWeight M v * |∑ i : Fin 5, c i * (linBasis m0 temp u i v * M v)|
        ≤ linXWeight M v * ∑ i : Fin 5, |c i * (linBasis m0 temp u i v * M v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (linXWeight_pos (hMp v)).le
      _ = ∑ i : Fin 5, |c i| * (linXWeight M v * |linBasis m0 temp u i v * M v|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
      _ ≤ ∑ _i : Fin 5, (Ce * C7 * J * A) * Cx :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hc_bd i) ((hxb i).2 v)
            (mul_nonneg (linXWeight_pos (hMp v)).le (abs_nonneg _)) (by positivity)
      _ = 5 * (Ce * C7 * J * A) * Cx := by simp; ring
      _ ≤ CP * A := by unfold CP; nlinarith [hCx, hA, hCe, hC7, hJ]
  let ψ : Vec3 → ℝ := fun v => ∑ i : Fin 5, c i * linBasis m0 temp u i v
  have hψm : Measurable ψ := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable)
  have hψb (v : Vec3) : |ψ v| ≤ (5 * (Ce * C7 * J * A) * Ce) * ang v ^ 2 := by
    calc |∑ i : Fin 5, c i * linBasis m0 temp u i v|
        ≤ ∑ i : Fin 5, |c i| * |linBasis m0 temp u i v| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : Fin 5, (Ce * C7 * J * A) * (Ce * ang v ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hc_bd i) (hbd i v) (abs_nonneg _) (by positivity)
      _ = (5 * (Ce * C7 * J * A) * Ce) * ang v ^ 2 := by simp; ring
  have hψinv (v w : Vec3) (σ : Sphere2) : ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1) := by
    unfold ψ
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold linBasis
    have hinv := linRawBasis_inv u temp i v w σ
    linear_combination c i * (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹ * hinv
  have hLP_zero (v : Vec3) : linOpL M (linProjLoc m0 temp u g) v = 0 :=
    lin_L_collision_invariant_zero hm0 htemp ψ hψm hψb hψinv v
  have hL_sub (v : Vec3) : linOpL M (fun w => g w - linProjLoc m0 temp u g w) v = linOpL M g v := by
    have hKsub := lin_K_sub hZ5 hm0 htemp hA (mul_nonneg hCP.le hA) hg hP_x v
    have hP0 := hLP_zero v
    unfold linOpL at hP0 ⊢
    rw [hKsub]
    linarith
  refine ⟨hP_x, hLP_zero, hL_sub, fun hnu_g => ?_⟩
  -- `g - P g` has zero `(1, v, |v|^2)` moments
  let h : Vec3 → ℝ := fun w => g w - linProjLoc m0 temp u g w
  have hh_x : LinXBound M ((1 + CP) * A) h := by
    refine ⟨hg.1.sub hP_x.1, fun v => ?_⟩
    calc linXWeight M v * |g v - linProjLoc m0 temp u g v|
        ≤ linXWeight M v * (|g v| + |linProjLoc m0 temp u g v|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (linXWeight_pos (hMp v)).le
      _ = linXWeight M v * |g v| + linXWeight M v * |linProjLoc m0 temp u g v| := mul_add _ _ _
      _ ≤ A + CP * A := add_le_add (hg.2 v) (hP_x.2 v)
      _ = (1 + CP) * A := by ring
  obtain ⟨hhi0, hhi1, hhi2, _, _⟩ := lin_xBound_integrable hm0 htemp (by unfold CP; positivity) hh_x
  have hP_nu_int : Integrable (fun v => nu M v * linProjLoc m0 temp u g v ^ 2 / M v) := by
    have h1 : ∀ v, nu M v * linProjLoc m0 temp u g v ^ 2 / M v ≤
        (2 * KM7 * J * (CP * A) ^ 2) * ang v ^ (-3 : ℝ) := by
      intro v
      have hνu : nu M v ≤ 2 * ang v * KM7 * J :=
        (le_abs_self _).trans (near_frequency_bound (by norm_num : (6 : ℝ) < 7) hKM7 hM7 v)
      have hP2 : linProjLoc m0 temp u g v ^ 2 / M v ≤ (CP * A) ^ 2 * ang v ^ (-4 : ℝ) := by
        have h2 := hP_x.2 v
        unfold linXWeight at h2
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, div_pow, Real.sq_sqrt (hMp v).le, sq_abs] at h3
        have ha := ang_pos v
        rw [Real.rpow_neg ha.le, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, le_div_iff₀ (pow_pos ha 4)]
        have heq : linProjLoc m0 temp u g v ^ 2 / M v * ang v ^ 4 =
            (ang v ^ 2) ^ 2 / M v * linProjLoc m0 temp u g v ^ 2 := by ring
        rw [heq]; exact h3
      have ha := ang_pos v
      rw [mul_div_assoc]
      calc nu M v * (linProjLoc m0 temp u g v ^ 2 / M v)
          ≤ (2 * ang v * KM7 * J) * ((CP * A) ^ 2 * ang v ^ (-4 : ℝ)) :=
            mul_le_mul hνu hP2 (div_nonneg (sq_nonneg _) (hMp v).le) (by positivity)
        _ = (2 * KM7 * J * (CP * A) ^ 2) * (ang v ^ (1 : ℝ) * ang v ^ (-4 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (2 * KM7 * J * (CP * A) ^ 2) * ang v ^ (-3 : ℝ) := by
            rw [← Real.rpow_add ha]; congr 2; ring
    have hnuP_m : Measurable (fun v => nu M v * linProjLoc m0 temp u g v ^ 2 / M v) :=
      (hνm.mul (hP_x.1.pow_const 2)).div hMm
    -- Actually use `ang v ^ (-3.5)` or `M v` decay directly: `|P g v|^2 / M v = ψ v^2 * M v`, which is Gaussian!
    have hgauss : ∀ v, nu M v * linProjLoc m0 temp u g v ^ 2 / M v ≤
        (2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2 * nearEnvelope 9 (m0, u, temp)) * nearWeight v := by
      intro v
      have hνu : nu M v ≤ 2 * ang v * KM7 * J :=
        (le_abs_self _).trans (near_frequency_bound (by norm_num : (6 : ℝ) < 7) hKM7 hM7 v)
      have hPeq : linProjLoc m0 temp u g v ^ 2 / M v = ψ v ^ 2 * M v := by
        change (ψ v * M v) ^ 2 / M v = ψ v ^ 2 * M v
        field_simp [(hMp v).ne']
      rw [mul_div_assoc, hPeq]
      have hψ2 : ψ v ^ 2 ≤ (5 * (Ce * C7 * J * A) * Ce) ^ 2 * ang v ^ 4 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hψb v) 2
        rw [sq_abs, mul_pow] at h2
        simpa only [show (ang v ^ 2) ^ 2 = ang v ^ 4 by ring] using h2
      have hK9 : 0 ≤ nearEnvelope 9 (m0, u, temp) :=
        (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
      have hM9 : ang v ^ (9 : ℝ) * M v ≤ nearEnvelope 9 (m0, u, temp) :=
        near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
      have ha := ang_pos v
      have hnw : 0 < nearWeight v := by unfold nearWeight; positivity
      have h5 : ang v * ang v ^ 4 * M v ≤ nearEnvelope 9 (m0, u, temp) * nearWeight v := by
        have hstep : (ang v * ang v ^ 4 * M v) / nearWeight v ≤ nearEnvelope 9 (m0, u, temp) := by
          rw [div_eq_mul_inv, nearWeight_eq, Real.rpow_neg ha.le, inv_inv]
          have hp : ang v * ang v ^ 4 * ang v ^ (4 : ℝ) = ang v ^ (9 : ℝ) := by
            have h4 : ang v ^ (4 : ℝ) = ang v ^ (4 : ℕ) := by
              rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
            rw [h4, show ang v * ang v ^ 4 * ang v ^ 4 = ang v ^ (9 : ℕ) by ring,
              ← Real.rpow_natCast (ang v) 9]; norm_num
          calc ang v * ang v ^ 4 * M v * ang v ^ (4 : ℝ)
              = (ang v * ang v ^ 4 * ang v ^ (4 : ℝ)) * M v := by ring
            _ = ang v ^ (9 : ℝ) * M v := by rw [hp]
            _ ≤ nearEnvelope 9 (m0, u, temp) := hM9
        exact (div_le_iff₀ hnw).mp hstep
      have hC_nn : 0 ≤ 2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2 := by positivity
      calc nu M v * (ψ v ^ 2 * M v)
          ≤ (2 * ang v * KM7 * J) * (((5 * (Ce * C7 * J * A) * Ce) ^ 2 * ang v ^ 4) * M v) :=
            mul_le_mul hνu (mul_le_mul_of_nonneg_right hψ2 (hMp v).le)
              (mul_nonneg (sq_nonneg _) (hMp v).le)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ang_pos v).le) hKM7) hJ)
        _ = (2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2) * (ang v * ang v ^ 4 * M v) := by ring
        _ ≤ (2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2) * (nearEnvelope 9 (m0, u, temp) * nearWeight v) :=
            mul_le_mul_of_nonneg_left h5 hC_nn
        _ = (2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2 * nearEnvelope 9 (m0, u, temp)) * nearWeight v := by ring
    refine (nearWeight_integrable.const_mul
      (2 * KM7 * J * (5 * (Ce * C7 * J * A) * Ce) ^ 2 * nearEnvelope 9 (m0, u, temp))).mono'
      hnuP_m.aestronglyMeasurable ?_
    filter_upwards with v
    have hνnn : 0 ≤ nu M v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hνnn (sq_nonneg _)) (hMp v).le)]
    exact hgauss v
  have hnu_h : Integrable (fun v => nu M v * h v ^ 2 / M v) := by
    have hm : Measurable (fun v => nu M v * h v ^ 2 / M v) := (hνm.mul (hh_x.1.pow_const 2)).div hMm
    have hdom : Integrable (fun v => 2 * (nu M v * g v ^ 2 / M v) + 2 * (nu M v * linProjLoc m0 temp u g v ^ 2 / M v)) :=
      (hnu_g.const_mul 2).add (hP_nu_int.const_mul 2)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards with v
    have hνnn : 0 ≤ nu M v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hνnn (sq_nonneg _)) (hMp v).le)]
    have hsq : (g v - linProjLoc m0 temp u g v) ^ 2 ≤ 2 * g v ^ 2 + 2 * linProjLoc m0 temp u g v ^ 2 := by
      nlinarith [sq_nonneg (g v + linProjLoc m0 temp u g v)]
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hνnn) (hMp v).le
    refine h1.trans_eq ?_; ring
  -- Verify `∫ h * e_k = 0` for all `k : Fin 5`
  have hh_ek (k : Fin 5) : (∫ v : Vec3, h v * linBasis m0 temp u k v) = 0 := by
    obtain ⟨hraw_int, _, _⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
    have hterm_int (i : Fin 5) :
        Integrable (fun v => c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) := by
      have heq : (fun v => c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) =
          fun v => (c i * ((Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹ *
            (Real.sqrt (∫ w, linRawBasis u temp k w ^ 2 * M w))⁻¹)) *
            (linRawBasis u temp i v * linRawBasis u temp k v * M v) := by
        funext v; unfold linBasis M; ring
      rw [heq]; exact (hraw_int i k).const_mul _
    have hP_int : Integrable (fun v => linProjLoc m0 temp u g v * linBasis m0 temp u k v) := by
      have heq : (fun v => linProjLoc m0 temp u g v * linBasis m0 temp u k v) =
          fun v => ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v) := by
        funext v; unfold linProjLoc c M; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]; simp_rw [Fin.sum_univ_five]
      exact ((((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).add (hterm_int 3)).add (hterm_int 4)
    have hP_val : (∫ v, linProjLoc m0 temp u g v * linBasis m0 temp u k v) = c k := by
      have heq : (fun v => linProjLoc m0 temp u g v * linBasis m0 temp u k v) =
          fun v => ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v) := by
        funext v; unfold linProjLoc c M; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]
      have hsum_int : (∫ v, ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v)) =
          ∑ i : Fin 5, ∫ v, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v) := by
        simp_rw [Fin.sum_univ_five]
        have hi01 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linBasis m0 temp u k v * M v) +
            c 1 * (linBasis m0 temp u 1 v * linBasis m0 temp u k v * M v)) := (hterm_int 0).add (hterm_int 1)
        have hi012 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linBasis m0 temp u k v * M v) +
            c 1 * (linBasis m0 temp u 1 v * linBasis m0 temp u k v * M v) +
            c 2 * (linBasis m0 temp u 2 v * linBasis m0 temp u k v * M v)) := hi01.add (hterm_int 2)
        have hi0123 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linBasis m0 temp u k v * M v) +
            c 1 * (linBasis m0 temp u 1 v * linBasis m0 temp u k v * M v) +
            c 2 * (linBasis m0 temp u 2 v * linBasis m0 temp u k v * M v) +
            c 3 * (linBasis m0 temp u 3 v * linBasis m0 temp u k v * M v)) := hi012.add (hterm_int 3)
        rw [integral_add hi0123 (hterm_int 4), integral_add hi012 (hterm_int 3),
          integral_add hi01 (hterm_int 2), integral_add (hterm_int 0) (hterm_int 1)]
      rw [hsum_int]
      have hsum : ∑ i : Fin 5, ∫ v, c i * (linBasis m0 temp u i v * linBasis m0 temp u k v * M v) =
          ∑ i : Fin 5, if i = k then c i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, linBasis_orthonormal hm0 htemp i k]
        by_cases hik : i = k <;> simp [hik]
      rw [hsum]; simp
    have hsub_eq : (fun v => h v * linBasis m0 temp u k v) =
        fun v => g v * linBasis m0 temp u k v - linProjLoc m0 temp u g v * linBasis m0 temp u k v := by
      funext v; unfold h; ring
    rw [hsub_eq, integral_sub (hc_int k) hP_int, hP_val]
    exact sub_self _
  have hh_raw (k : Fin 5) : (∫ v : Vec3, h v * linRawBasis u temp k v) = 0 := by
    have hk := hh_ek k
    have heq : (fun v => h v * linBasis m0 temp u k v) =
        fun v => (Real.sqrt (∫ w, linRawBasis u temp k w ^ 2 * M w))⁻¹ * (h v * linRawBasis u temp k v) := by
      funext v; unfold linBasis M; ring
    rw [heq, integral_const_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (hpos k)).ne')
  have hh0 : (∫ v, h v) = 0 := by simpa only [linRawBasis, mul_one] using hh_raw 0
  have hh_coord (j : Fin 3) : (∫ v, h v * v j) = 0 := by
    have h1 := hh_raw ⟨j.1 + 1, by omega⟩
    have hbj : linRawBasis u temp ⟨j.1 + 1, by omega⟩ = fun v => v j - u j := by
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hbj] at h1
    have hvi : Integrable (fun v => h v * v j) := by
      let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      have hL := L.integrable_comp hhi1
      simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using hL
    have heq : (fun v => h v * (v j - u j)) = fun v => h v * v j - u j * h v := by funext v; ring
    rw [heq, integral_sub hvi (hhi0.const_mul _), integral_const_mul, hh0, mul_zero, sub_zero] at h1
    exact h1
  have hh1 : (∫ v, h v • v) = 0 := by
    ext j
    let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    have hL := L.integral_comp_comm hhi1
    simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hh_coord j] using hL.symm
  have hh2 : (∫ v, ‖v‖ ^ 2 * h v) = 0 := by
    have h4 := hh_raw 4
    dsimp only [linRawBasis] at h4
    have hvi (j : Fin 3) : Integrable (fun v => h v * v j) := by
      let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      have hL := L.integrable_comp hhi1
      simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using hL
    have hexp (v : Vec3) : h v * (‖v - u‖ ^ 2 - 3 * temp) =
        ‖v‖ ^ 2 * h v - 2 * u 0 * (h v * v 0) - 2 * u 1 * (h v * v 1) - 2 * u 2 * (h v * v 2) +
          (‖u‖ ^ 2 - 3 * temp) * h v := by
      rw [norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]; ring
    simp_rw [hexp] at h4
    have hiA : Integrable (fun v => ‖v‖ ^ 2 * h v - 2 * u 0 * (h v * v 0)) :=
      hhi2.sub ((hvi 0).const_mul _)
    have hiB : Integrable (fun v => ‖v‖ ^ 2 * h v - 2 * u 0 * (h v * v 0) - 2 * u 1 * (h v * v 1)) :=
      hiA.sub ((hvi 1).const_mul _)
    have hiC : Integrable (fun v => ‖v‖ ^ 2 * h v - 2 * u 0 * (h v * v 0) - 2 * u 1 * (h v * v 1) -
        2 * u 2 * (h v * v 2)) := hiB.sub ((hvi 2).const_mul _)
    rw [integral_add hiC (hhi0.const_mul _), integral_sub hiB ((hvi 2).const_mul _),
      integral_sub hiA ((hvi 1).const_mul _), integral_sub hhi2 ((hvi 0).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hh_coord 0, hh_coord 1, hh_coord 2, hh0] at h4
    linarith
  -- Apply `lem_grad` (ii) to `h = g - P g` and identify `-∫ L(h)*h/M = ∫ (ν g^2/M - K g * g / M)`
  have hgap_h := hgap h hh_x.1 hnu_h hh0 hh1 hh2
  have hcross_zero : (∫ v : Vec3, linOpL M h v * (linProjLoc m0 temp u g v / M v)) = 0 := by
    have h7nn : 0 ≤ Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp)) * ((1 + CP) * A) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hA)
    have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7)
      (mul_nonneg (by linarith) hA) hh_x
    have hterm_zero (i : Fin 5) : (∫ v : Vec3, linBasis m0 temp u i v * linOpL M h v) = 0 := by
      have hscaled := (lin_integral_mul_L_eq_zero (u := u) (by norm_num : (6 : ℝ) < 7) hm0 htemp
        h7nn h7
        (fun v => Ce⁻¹ * linBasis m0 temp u i v)
        (measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable))
        (fun v => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hCe)]
          calc Ce⁻¹ * |linBasis m0 temp u i v| ≤ Ce⁻¹ * (Ce * ang v ^ 2) :=
                mul_le_mul_of_nonneg_left (hbd i v) (inv_pos.mpr hCe).le
            _ = ang v ^ 2 := by field_simp [hCe.ne'])
        (fun v w σ => by
          unfold linBasis
          have hinv := linRawBasis_inv u temp i v w σ
          linear_combination Ce⁻¹ * (Real.sqrt (∫ w', linRawBasis u temp i w' ^ 2 * M w'))⁻¹ * hinv)).2
      have heq : (fun v => Ce⁻¹ * linBasis m0 temp u i v * linOpL M h v) =
          fun v => Ce⁻¹ * (linBasis m0 temp u i v * linOpL M h v) := by funext v; ring
      rw [heq, integral_const_mul] at hscaled
      exact (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hCe.ne')
    have hterm_i (i : Fin 5) : Integrable (fun v : Vec3 => c i * (linBasis m0 temp u i v * linOpL M h v)) := by
      have hi := (lin_integral_mul_L_eq_zero (u := u) (by norm_num : (6 : ℝ) < 7) hm0 htemp
        h7nn h7
        (fun v => Ce⁻¹ * linBasis m0 temp u i v)
        (measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable))
        (fun v => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hCe)]
          calc Ce⁻¹ * |linBasis m0 temp u i v| ≤ Ce⁻¹ * (Ce * ang v ^ 2) :=
                mul_le_mul_of_nonneg_left (hbd i v) (inv_pos.mpr hCe).le
            _ = ang v ^ 2 := by field_simp [hCe.ne'])
        (fun v w σ => by
          unfold linBasis
          have hinv := linRawBasis_inv u temp i v w σ
          linear_combination Ce⁻¹ * (Real.sqrt (∫ w', linRawBasis u temp i w' ^ 2 * M w'))⁻¹ * hinv)).1
      have heq : (fun v => c i * (linBasis m0 temp u i v * linOpL M h v)) =
          fun v => (c i * Ce) * (Ce⁻¹ * linBasis m0 temp u i v * linOpL M h v) := by
        funext v; field_simp [hCe.ne']
      rw [heq]; exact hi.const_mul _
    have heq : (fun v => linOpL M h v * (linProjLoc m0 temp u g v / M v)) =
        fun v => ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linOpL M h v) := by
      funext v; unfold linProjLoc c M
      rw [mul_div_cancel_right₀ _ (hMp v).ne', mul_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    simp_rw [Fin.sum_univ_five]
    have hi01 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linOpL M h v) +
        c 1 * (linBasis m0 temp u 1 v * linOpL M h v)) := (hterm_i 0).add (hterm_i 1)
    have hi012 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linOpL M h v) +
        c 1 * (linBasis m0 temp u 1 v * linOpL M h v) +
        c 2 * (linBasis m0 temp u 2 v * linOpL M h v)) := hi01.add (hterm_i 2)
    have hi0123 : Integrable (fun v => c 0 * (linBasis m0 temp u 0 v * linOpL M h v) +
        c 1 * (linBasis m0 temp u 1 v * linOpL M h v) +
        c 2 * (linBasis m0 temp u 2 v * linOpL M h v) +
        c 3 * (linBasis m0 temp u 3 v * linOpL M h v)) := hi012.add (hterm_i 3)
    rw [integral_add hi0123 (hterm_i 4), integral_add hi012 (hterm_i 3),
      integral_add hi01 (hterm_i 2), integral_add (hterm_i 0) (hterm_i 1),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hterm_zero 0, hterm_zero 1, hterm_zero 2, hterm_zero 3, hterm_zero 4]
    ring
  have hLg_eq : -(∫ v : Vec3, linOpL M h v * h v / M v) =
      ∫ v : Vec3, (nu M v * g v ^ 2 / M v - linOpK M g v * g v / M v) := by
    have hhi_L : Integrable (fun v => linOpL M h v * h v / M v) := by
      obtain ⟨_, hLi, _⟩ := grad_collision_identity m0 temp u hm0 htemp h
        ⟨hh_x.1, hnu_h, hh0, hh1, hh2⟩
        (grad_nu_integrable M hMp hMm (grad_gaussian_moment m0 temp u hm0 htemp)) hhi0 hhi1
      exact hLi
    have hP_int_cross : Integrable (fun v => linOpL M h v * (linProjLoc m0 temp u g v / M v)) := by
      have h7nn : 0 ≤ Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp)) * ((1 + CP) * A) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hA)
      have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7)
        (mul_nonneg (by linarith) hA) hh_x
      have hterm_i (i : Fin 5) : Integrable (fun v : Vec3 => c i * (linBasis m0 temp u i v * linOpL M h v)) := by
        have hi := (lin_integral_mul_L_eq_zero (u := u) (by norm_num : (6 : ℝ) < 7) hm0 htemp
          h7nn h7
          (fun v => Ce⁻¹ * linBasis m0 temp u i v)
          (measurable_const.mul (measurable_const.mul (linRawBasis_cont u temp i).measurable))
          (fun v => by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hCe)]
            calc Ce⁻¹ * |linBasis m0 temp u i v| ≤ Ce⁻¹ * (Ce * ang v ^ 2) :=
                  mul_le_mul_of_nonneg_left (hbd i v) (inv_pos.mpr hCe).le
              _ = ang v ^ 2 := by field_simp [hCe.ne'])
          (fun v w σ => by
            unfold linBasis
            have hinv := linRawBasis_inv u temp i v w σ
            linear_combination Ce⁻¹ * (Real.sqrt (∫ w', linRawBasis u temp i w' ^ 2 * M w'))⁻¹ * hinv)).1
        have heq : (fun v => c i * (linBasis m0 temp u i v * linOpL M h v)) =
            fun v => (c i * Ce) * (Ce⁻¹ * linBasis m0 temp u i v * linOpL M h v) := by
          funext v; field_simp [hCe.ne']
        rw [heq]; exact hi.const_mul _
      have heq : (fun v => linOpL M h v * (linProjLoc m0 temp u g v / M v)) =
          fun v => ∑ i : Fin 5, c i * (linBasis m0 temp u i v * linOpL M h v) := by
        funext v; unfold linProjLoc c M
        rw [mul_div_cancel_right₀ _ (hMp v).ne', mul_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]; simp_rw [Fin.sum_univ_five]
      exact ((((hterm_i 0).add (hterm_i 1)).add (hterm_i 2)).add (hterm_i 3)).add (hterm_i 4)
    have hsum_eq : (fun v => -(linOpL M h v * h v / M v + linOpL M h v * (linProjLoc m0 temp u g v / M v))) =
        fun v => nu M v * g v ^ 2 / M v - linOpK M g v * g v / M v := by
      funext v
      have h1 := hL_sub v
      change linOpL M h v = linOpL M g v at h1
      rw [h1]
      unfold h linOpL
      ring
    rw [← hsum_eq, integral_neg, integral_add hhi_L hP_int_cross, hcross_zero, add_zero]
  refine ⟨hnu_h, ?_⟩
  rw [← hLg_eq]
  exact hgap_h

private noncomputable def linSmoothStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 3 * x ^ 2 - 2 * x ^ 3 else 1

private lemma linSmoothStep_hasDerivAt (x : ℝ) :
    HasDerivAt linSmoothStep (if x ≤ 0 then 0 else if x ≤ 1 then 6 * x * (1 - x) else 0) x := by
  by_cases h0 : x < 0
  · rw [if_pos h0.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with y hy
    simp [linSmoothStep, hy.le]
  · by_cases h1 : 1 < x
    · rw [if_neg (by linarith), if_neg (not_le.mpr h1)]
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h1] with y hy
      simp [linSmoothStep, not_le.mpr (zero_lt_one.trans hy), not_le.mpr hy]
    · by_cases hx0 : x = 0
      · subst hx0
        simp only [le_refl, ↓reduceIte]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (div_pos hε (by norm_num : (0 : ℝ) < 5))))] with t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have hv0 : linSmoothStep 0 = 0 := by simp [linSmoothStep]
        rw [Real.dist_eq, sub_zero, zero_add, hv0, sub_zero]
        by_cases htle : t ≤ 0
        · simp [linSmoothStep, htle, hε]
        · push Not at htle
          have ht1 : t ≤ 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).2]
          simp only [linSmoothStep, not_le.mpr htle, ↓reduceIte, ht1, smul_eq_mul]
          have hcalc : t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = t * (3 - 2 * t) := by field_simp [htle.ne']
          rw [hcalc, abs_mul, abs_of_pos htle, abs_of_nonneg (by linarith)]
          have htε : t < ε / 5 := (abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).2
          nlinarith
      · by_cases hx1 : x = 1
        · subst hx1
          simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, le_refl, sub_self, mul_zero]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
            (div_pos hε (by norm_num : (0 : ℝ) < 5))))] with t ht
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [Real.dist_eq, sub_zero]
          have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
          have h1pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_half).1]
          have hv1 : linSmoothStep 1 = 1 := by norm_num [linSmoothStep]
          rw [hv1]
          by_cases htle : 1 + t ≤ 1
          · simp only [linSmoothStep, not_le.mpr h1pos, ↓reduceIte, htle, smul_eq_mul]
            by_cases ht0 : t = 0
            · simp [ht0, hε]
            · have hcalc : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = (-t) * (3 + 2 * t) := by
                field_simp [ht0]; ring
              rw [hcalc, abs_mul, abs_neg,
                abs_of_nonneg (show 0 ≤ 3 + 2 * t by linarith [(abs_lt.mp ht_half).1])]
              have htε : |t| < ε / 5 := lt_of_lt_of_le ht (min_le_right _ _)
              have h32 : 3 + 2 * t ≤ 4 := by linarith [(abs_lt.mp ht_half).2]
              nlinarith [abs_nonneg t]
          · simp [linSmoothStep, not_le.mpr h1pos, htle, hε]
        · have hx0' : 0 < x := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm hx0)
          have hx1' : x < 1 := lt_of_le_of_ne (not_lt.mp h1) hx1
          rw [if_neg (not_le.mpr hx0'), if_pos hx1'.le]
          have hd : HasDerivAt (fun y : ℝ => 3 * y ^ 2 - 2 * y ^ 3) (6 * x * (1 - x)) x := by
            have h1' := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
            convert h1' using 1; ring
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx0' hx1'] with y hy
          simp [linSmoothStep, not_le.mpr hy.1, hy.2.le]

private lemma linSmoothStep_contDiff : ContDiff ℝ 1 linSmoothStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (linSmoothStep_hasDerivAt x).differentiableAt, ?_⟩
  have hdeq : deriv linSmoothStep = fun x => if x ≤ 0 then 0 else if x ≤ 1 then 6 * x * (1 - x) else 0 :=
    funext fun x => (linSmoothStep_hasDerivAt x).deriv
  rw [hdeq]
  have h1 : Continuous (fun x : ℝ => if x ≤ 1 then 6 * x * (1 - x) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (fun x hx => by simp [hx])
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const (fun x hx => by simp [hx])

private noncomputable def linTimeCutoff (t : ℝ) : ℝ :=
  linSmoothStep (8 * (t - 1 / 8)) * linSmoothStep (8 * (7 / 8 - t))

private lemma linTimeCutoff_props :
    ContDiff ℝ 1 linTimeCutoff ∧
    tsupport linTimeCutoff ⊆ Ioo (0 : ℝ) 1 ∧
    (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), linTimeCutoff t = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold linTimeCutoff
    exact (linSmoothStep_contDiff.comp (by fun_prop)).mul (linSmoothStep_contDiff.comp (by fun_prop))
  · have hsub : Function.support linTimeCutoff ⊆ Icc (1 / 8 : ℝ) (7 / 8) := by
      intro t ht
      rw [Function.mem_support] at ht
      constructor
      · by_contra hlt; push Not at hlt
        apply ht; unfold linTimeCutoff linSmoothStep
        rw [if_pos (by linarith), zero_mul]
      · by_contra hgt; push Not at hgt
        apply ht; unfold linTimeCutoff linSmoothStep
        rw [if_pos (by linarith : 8 * (7 / 8 - t) ≤ 0), mul_zero]
    exact (closure_minimal hsub isClosed_Icc).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    have hs1 : linSmoothStep (8 * (t - 1 / 8)) = 1 := by
      unfold linSmoothStep
      have hge : 1 ≤ 8 * (t - 1 / 8) := by linarith [ht.1]
      rw [if_neg (by linarith)]
      split_ifs with hle
      · have he : 8 * (t - 1 / 8) = 1 := le_antisymm hle hge
        rw [he]; norm_num
      · rfl
    have hs2 : linSmoothStep (8 * (7 / 8 - t)) = 1 := by
      unfold linSmoothStep
      have hge : 1 ≤ 8 * (7 / 8 - t) := by linarith [ht.2]
      rw [if_neg (by linarith)]
      split_ifs with hle
      · have he : 8 * (7 / 8 - t) = 1 := le_antisymm hle hge
        rw [he]; norm_num
      · rfl
    change linSmoothStep (8 * (t - 1 / 8)) * linSmoothStep (8 * (7 / 8 - t)) = 1
    rw [hs1, hs2, mul_one]

set_option maxHeartbeats 1200000 in
/-- Separability of `Lp ℝ 2 ((volume.restrict (Ioo 0 1)).prod volume)` on `ℝ × NearPhase`. -/
private lemma lin_separable_L2_st :
    TopologicalSpace.SeparableSpace
      (Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure NearPhase))) := by
  classical
  let μ : Measure (ℝ × NearPhase) := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure NearPhase)
  let K : ℕ → Set (ℝ × NearPhase) := fun n =>
    Icc (0 : ℝ) 1 ×ˢ ((Set.univ : Set Torus3) ×ˢ Metric.closedBall (0 : Vec3) (n : ℝ))
  have hK_comp : ∀ n, IsCompact (K n) := fun n =>
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall (0 : Vec3) (n : ℝ)))
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n => (hK_comp n).isClosed.measurableSet
  have hK_fin : ∀ n, μ (K n) < ⊤ := fun n => by
    unfold μ K
    rw [Measure.prod_prod]
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) (Icc (0 : ℝ) 1) < ⊤ := by
      rw [Measure.restrict_apply measurableSet_Icc]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hvol : (volume : Measure NearPhase) (Set.univ ×ˢ Metric.closedBall (0 : Vec3) (n : ℝ)) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_univ, one_mul]
      exact measure_closedBall_lt_top
    exact ENNReal.mul_lt_top h1 hvol
  let indLp : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ := fun n F =>
    ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).toLp ((K n).indicator (F : ℝ × NearPhase → ℝ))
  have hDn : ∀ n : ℕ, ∃ S : Set (Lp ℝ 2 μ), S.Countable ∧
      ∀ F : Lp ℝ 2 μ, ∀ ε : ℝ, 0 < ε → ∃ G ∈ S, dist (indLp n F) G < ε := by
    intro n
    haveI : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
    let νn : Measure (K n) := μ.comap Subtype.val
    have hme := MeasurableEmbedding.subtypeVal (hK_meas n)
    haveI : IsFiniteMeasure νn := ⟨by
      have h1 : νn Set.univ = μ (Subtype.val '' (Set.univ : Set (K n))) :=
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => hme.measurableSet_image.mpr hs) _ MeasurableSet.univ
      rw [h1, Set.image_univ, Subtype.range_coe]
      exact hK_fin n⟩
    have h_dense_C := ContinuousMap.toLp_denseRange (α := K n) ℝ νn (p := 2) ℝ (by norm_num)
    obtain ⟨C0, hC0_cnt, hC0_dense⟩ := TopologicalSpace.exists_countable_dense C(K n, ℝ)
    let extFn : C(K n, ℝ) → (ℝ × NearPhase → ℝ) := fun φ x =>
      if hx : x ∈ K n then φ ⟨x, hx⟩ else 0
    have hext_memLp : ∀ φ : C(K n, ℝ), MemLp (extFn φ) 2 μ := by
      intro φ
      have hmeas : Measurable (extFn φ) :=
        Measurable.dite (f := fun x : K n => φ x) (g := fun _ : ((K n)ᶜ : Set _) => (0 : ℝ))
          φ.continuous.measurable measurable_const (hK_meas n)
      rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
      have hsupp : (fun x => extFn φ x ^ 2) = (K n).indicator (fun x => extFn φ x ^ 2) := by
        funext x; by_cases hx : x ∈ K n <;> simp [extFn, hx]
      rw [hsupp, integrable_indicator_iff (hK_meas n)]
      refine (integrableOn_const (C := ‖φ‖ ^ 2) (hK_fin n).ne).mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hK_meas n)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |extFn φ x| ≤ ‖φ‖ := by
        simp only [extFn, dif_pos hx]
        exact ContinuousMap.norm_coe_le_norm φ ⟨x, hx⟩
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    let toL2 : C(K n, ℝ) → Lp ℝ 2 μ := fun φ => (hext_memLp φ).toLp (extFn φ)
    refine ⟨toL2 '' C0, hC0_cnt.image toL2, fun F ε hε => ?_⟩
    let Fsub : K n → ℝ := fun x => (F : ℝ × NearPhase → ℝ) x.1
    have hmp_sub : MeasurePreserving (Subtype.val : K n → ℝ × NearPhase) νn (μ.restrict (K n)) := by
      refine ⟨measurable_subtypeVal, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_subtypeVal hs, Measure.restrict_apply hs]
      have hcomap := Measure.comap_apply (Subtype.val : K n → ℝ × NearPhase) Subtype.val_injective
        (fun t ht => hme.measurableSet_image.mpr ht) μ (measurable_subtypeVal hs)
      rw [hcomap, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hFsub_memLp : MemLp Fsub 2 νn :=
      ((Lp.memLp F).restrict (K n)).comp_measurePreserving hmp_sub
    let FsubLp : Lp ℝ 2 νn := hFsub_memLp.toLp Fsub
    have hcont_toLp : Continuous (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ) :=
      (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ).continuous
    have hdense_im : Dense (ContinuousMap.toLp (p := 2) (μ := νn) ℝ '' C0) :=
      h_dense_C.dense_image hcont_toLp hC0_dense
    rw [Metric.dense_iff] at hdense_im
    obtain ⟨y, hy_ball, ⟨φ, hφC0, rfl⟩⟩ := hdense_im FsubLp ε hε
    have hdist_sub : dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) < ε := by
      rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    refine ⟨toL2 φ, ⟨φ, hφC0, rfl⟩, ?_⟩
    have hdist_eq : dist (indLp n F) (toL2 φ) = dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖indLp n F - toL2 φ‖ ^ 2 = ‖FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have hl : (∫ x, inner ℝ ((indLp n F - toL2 φ : Lp ℝ 2 μ) x)
              ((indLp n F - toL2 φ : Lp ℝ 2 μ) x) ∂μ) =
            ∫ x in K n, ((F : ℝ × NearPhase → ℝ) x - extFn φ x) ^ 2 ∂μ := by
          rw [← integral_indicator (hK_meas n)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (indLp n F) (toL2 φ),
            ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).coeFn_toLp,
            (hext_memLp φ).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, ← sq]
          by_cases hx : x ∈ K n <;> simp [extFn, hx]
        have hr : (∫ x, inner ℝ ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x)
              ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x) ∂νn) =
            ∫ x : K n, (Fsub x - φ x) ^ 2 ∂νn := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ),
            hFsub_memLp.coeFn_toLp,
            ContinuousMap.coeFn_toLp (p := 2) (μ := νn) (𝕜 := ℝ) φ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, ← sq]
        rw [hl, hr, ← hmp_sub.integral_comp hme (fun x => ((F : ℝ × NearPhase → ℝ) x - extFn φ x) ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [Fsub, extFn, x.2]
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    rw [hdist_eq]; exact hdist_sub
  choose S hS_cnt hS_approx using hDn
  refine ⟨⟨⋃ n : ℕ, S n, Set.countable_iUnion hS_cnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro F ε hε
  have htail : Tendsto (fun n : ℕ => ∫ x, ((F : ℝ × NearPhase → ℝ) x -
      (K n).indicator (F : ℝ × NearPhase → ℝ) x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hF2 : Integrable (fun x => (F : ℝ × NearPhase → ℝ) x ^ 2) μ := (Lp.memLp F).integrable_sq
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n x => ((F : ℝ × NearPhase → ℝ) x - (K n).indicator (F : ℝ × NearPhase → ℝ) x) ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun x => (F : ℝ × NearPhase → ℝ) x ^ 2)
      (fun n => (((Lp.aestronglyMeasurable F).sub ((Lp.aestronglyMeasurable F).indicator (hK_meas n))).pow 2))
      hF2
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ K n <;> simp [hx, sq_nonneg])
      (by
        have hae : ∀ᵐ x : ℝ × NearPhase ∂μ, x.1 ∈ Ioo (0 : ℝ) 1 :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact Eventually.of_forall fun _ => hs)
        filter_upwards [hae] with x hx
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x.2.2‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hmem : x ∈ K n := ⟨⟨hx.1.le, hx.2.le⟩, trivial,
          by simp [Metric.mem_closedBall, dist_zero_right, hN.trans (Nat.cast_le.mpr hn)]⟩
        simp [hmem])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε))))
  obtain ⟨G, hG, hdistG⟩ := hS_approx N F (ε / 2) (half_pos hε)
  refine ⟨G, ?_, Set.mem_iUnion.mpr ⟨N, hG⟩⟩
  rw [Metric.mem_ball, dist_comm]
  have hdistN : dist F (indLp N F) < ε / 2 := by
    rw [dist_eq_norm]
    have hsq : ‖F - indLp N F‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ x, inner ℝ ((F - indLp N F : Lp ℝ 2 μ) x)
            ((F - indLp N F : Lp ℝ 2 μ) x) ∂μ) =
          ∫ x, ((F : ℝ × NearPhase → ℝ) x - (K N).indicator (F : ℝ × NearPhase → ℝ) x) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub F (indLp N F),
          ((Lp.memLp F).indicator (hK_meas N).nullMeasurableSet).coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2, RCLike.inner_apply, conj_trivial, ← sq]
      change (∫ x, inner ℝ ((F - indLp N F : Lp ℝ 2 μ) x) ((F - indLp N F : Lp ℝ 2 μ) x) ∂μ) < (ε / 2) ^ 2
      rw [heq]; exact hN N le_rfl
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at h1
  calc dist F G ≤ dist F (indLp N F) + dist (indLp N F) G := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdistN hdistG
    _ = ε := add_halves ε

/-! ### Semigroup Algebraic Properties and Weak `L²` Compactness -/

set_option maxHeartbeats 1400000 in
private lemma lin_semigroup_alg
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) {m0 temp Llin : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin)
    (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ)
    (hS : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g0 z| ≤ A) →
      Measurable (Function.uncurry (S g0)) ∧
      S g0 0 = g0 ∧
      (∀ t ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S g0 t z| ≤ (2 * A) * Real.exp (Llin * t)) ∧
      (∀ t ≥ 0, ∀ z : NearPhase,
        S g0 t z = nearDuh (nu (maxwellian m0 u temp) z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK (maxwellian m0 u temp) (fun w => S g0 s ((shift3D (s - t) z).1, w)) z.2) t) ∧
      (∀ z : NearPhase, ∀ t ≥ 0,
        IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp)
          (fun w => S g0 s ((shift3D s z).1, w)) z.2) volume 0 t ∧
        S g0 t (shift3D t z) =
          g0 z + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp)
            (fun w => S g0 s ((shift3D s z).1, w)) z.2)) :
    let M := maxwellian m0 u temp
    -- Scaling
    (∀ (c : ℝ) (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t ≥ 0, S (fun z => c * g0 z) t = fun z => c * S g0 t z) ∧
    -- Semigroup composition
    (∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ s ≥ 0, ∀ t ≥ 0, S g0 (s + t) = S (S g0 s) t) ∧
    -- Monotonicity of `Y`-energy
    (∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 →
        (∫ z : NearPhase, S g0 t2 z ^ 2 / M z.2) ≤ ∫ z : NearPhase, S g0 t1 z ^ 2 / M z.2) := by
  intro M
  obtain ⟨CP, cgap, hCP, hcgap, hPprop⟩ := linProjLoc_properties hZ5 hCIP hm0 htemp (u := u)
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hscale : ∀ (c : ℝ) (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t ≥ 0, S (fun z => c * g0 z) t = fun z => c * S g0 t z := by
    intro c g0 A hA hg0m hg0b t ht
    have hcg_b (z : NearPhase) : linXWeight M z.2 * |c * g0 z| ≤ |c| * A := by
      rw [abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hg0b z) (abs_nonneg c)
    obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS (fun z => c * g0 z) (|c| * A) (mul_nonneg (abs_nonneg c) hA)
      (measurable_const.mul hg0m) hcg_b
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS g0 A hA hg0m hg0b
    let f2 : ℝ → NearPhase → ℝ := fun r z => c * S g0 r z
    let B := (2 * |c| * A) * Real.exp (Llin * t)
    refine lin_mild_unique hZ5 hm0 htemp ht (B := B) (by positivity)
      (f1 := S (fun z => c * g0 z)) (f2 := f2) h1m (measurable_const.mul h2m)
      (fun r hr z => (h1b r hr.1 z).trans (by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        have hnn : 0 ≤ 2 * |c| * A := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hA
        calc 2 * (|c| * A) * Real.exp (Llin * r)
            = 2 * |c| * A * Real.exp (Llin * r) := by ring
          _ ≤ 2 * |c| * A * Real.exp (Llin * t) := mul_le_mul_of_nonneg_left hle hnn))
      (fun r hr z => by
        dsimp only [f2]
        rw [abs_mul, mul_left_comm]
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        have hnn : 0 ≤ 2 * |c| * A := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hA
        calc |c| * (linXWeight M z.2 * |S g0 r z|)
            ≤ |c| * ((2 * A) * Real.exp (Llin * r)) := mul_le_mul_of_nonneg_left (h2b r hr.1 z) (abs_nonneg c)
          _ = 2 * |c| * A * Real.exp (Llin * r) := by ring
          _ ≤ 2 * |c| * A * Real.exp (Llin * t) := mul_le_mul_of_nonneg_left hle hnn)
      (by funext z; simp [f2, h10, h20])
      (fun z r hr => by simpa only [h10] using h1c z r hr.1)
      (fun z r hr => by
        obtain ⟨hi, he⟩ := h2c z r hr.1
        have hLsmul (s : ℝ) (hs : s ∈ uIoc 0 r) :
            linOpL M (fun w => c * S g0 s ((shift3D s z).1, w)) z.2 =
              c * linOpL M (fun w => S g0 s ((shift3D s z).1, w)) z.2 := by
          rw [uIoc_of_le hr.1] at hs
          have hslice : LinXBound M (2 * A * Real.exp (Llin * s))
              (fun w => S g0 s ((shift3D s z).1, w)) :=
            ⟨h2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
              fun w => h2b s hs.1.le ((shift3D s z).1, w)⟩
          have hKs := lin_K_smul hZ5 hm0 htemp (by positivity) c hslice z.2
          unfold linOpL; rw [hKs]; ring
        refine ⟨(hi.const_mul c).congr fun s hs => (hLsmul s hs).symm, ?_⟩
        dsimp only [f2]
        rw [h20, he, mul_add, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        exact (hLsmul s (by rwa [uIoc_of_le hr.1])).symm)
      t ⟨ht, le_rfl⟩
  have hcomp : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ s ≥ 0, ∀ t ≥ 0, S g0 (s + t) = S (S g0 s) t := by
    intro g0 A hA hg0m hg0b s hs t ht
    obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS g0 A hA hg0m hg0b
    let As := (2 * A) * Real.exp (Llin * s)
    have hsm : Measurable (S g0 s) := h1m.comp (measurable_const.prodMk measurable_id)
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS (S g0 s) As (by positivity) hsm (h1b s hs)
    let f1 : ℝ → NearPhase → ℝ := fun r z => S g0 (s + r) z
    let B := (2 * As) * Real.exp (Llin * t)
    refine lin_mild_unique hZ5 hm0 htemp ht (by positivity)
      (f1 := f1) (f2 := S (S g0 s))
      (h1m.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)) h2m
      (fun r hr z => (h1b (s + r) (add_nonneg hs hr.1) z).trans (by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        calc 2 * A * Real.exp (Llin * (s + r))
            = (2 * A * Real.exp (Llin * s)) * Real.exp (Llin * r) := by
              rw [mul_add, Real.exp_add]; ring
          _ ≤ 2 * (2 * A * Real.exp (Llin * s)) * Real.exp (Llin * t) := by
              have h1 : 0 ≤ 2 * A * Real.exp (Llin * s) := by positivity
              have h2 : 0 ≤ Real.exp (Llin * r) := (Real.exp_pos _).le
              nlinarith))
      (fun r hr z => (h2b r hr.1 z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
      (by funext z; simp [f1, h20])
      (fun z r hr => by
        let z0 := shift3D (-s) z
        have hz_add (τ : ℝ) : shift3D τ z0 = shift3D (τ - s) z := by
          unfold z0; rw [near_shift_add]; congr 1; ring
        have hz_s : shift3D s z0 = z := by rw [hz_add s, sub_self, near_shift_zero]
        have hz_sr : shift3D (s + r) z0 = shift3D r z := by rw [hz_add (s + r), add_sub_cancel_left]
        obtain ⟨hi1, he1⟩ := h1c z0 s hs
        obtain ⟨hi2, he2⟩ := h1c z0 (s + r) (add_nonneg hs hr.1)
        have hi_seg : IntervalIntegrable
            (fun τ => linOpL M (fun w => S g0 τ ((shift3D (τ - s) z).1, w)) z.2) volume s (s + r) := by
          refine ((hi1.symm).trans hi2).congr fun τ _ => ?_
          change linOpL M (fun w => S g0 τ ((shift3D τ z0).1, w)) z0.2 = _
          rw [hz_add τ]; rfl
        have hi_shift : IntervalIntegrable
            (fun τ => linOpL M (fun w => S g0 (s + τ) ((shift3D τ z).1, w)) z.2) volume 0 r := by
          have hco := hi_seg.comp_add_right s
          have hco' : IntervalIntegrable
              (fun τ => linOpL M (fun w => S g0 (τ + s) ((shift3D (τ + s - s) z).1, w)) z.2) volume 0 r := by
            simpa only [sub_self, add_sub_cancel_left] using hco
          refine hco'.congr fun τ _ => ?_
          rw [add_sub_cancel_right, add_comm τ s]
        refine ⟨hi_shift, ?_⟩
        have hint : (∫ τ in (0 : ℝ)..r, linOpL M (fun w => S g0 (s + τ) ((shift3D τ z).1, w)) z.2) =
            (∫ τ in (0 : ℝ)..(s + r), linOpL M (fun w => S g0 τ ((shift3D τ z0).1, w)) z0.2) -
            (∫ τ in (0 : ℝ)..s, linOpL M (fun w => S g0 τ ((shift3D τ z0).1, w)) z0.2) := by
          have hl : (∫ τ in (0 : ℝ)..r, linOpL M (fun w => S g0 (s + τ) ((shift3D τ z).1, w)) z.2) =
              ∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((shift3D (τ - s) z).1, w)) z.2 := by
            have hfun : (fun τ => linOpL M (fun w => S g0 (s + τ) ((shift3D τ z).1, w)) z.2) =
                fun τ => linOpL M (fun w => S g0 (τ + s) ((shift3D (τ + s - s) z).1, w)) z.2 := by
              funext τ; rw [add_sub_cancel_right, add_comm s τ]
            rw [hfun, intervalIntegral.integral_comp_add_right
              (f := fun τ => linOpL M (fun w => S g0 τ ((shift3D (τ - s) z).1, w)) z.2) s]
            simp [add_comm]
          rw [hl]
          have hcg : (∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((shift3D (τ - s) z).1, w)) z.2) =
              ∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((shift3D τ z0).1, w)) z0.2 :=
            intervalIntegral.integral_congr fun τ _ => by rw [hz_add τ]; rfl
          rw [hcg]
          have hcomb := intervalIntegral.integral_add_adjacent_intervals hi1 ((hi1.symm).trans hi2)
          linarith
        dsimp only [f1]
        rw [add_zero, hint]
        rw [hz_s] at he1
        rw [hz_sr] at he2
        linarith)
      (fun z r hr => by simpa only [h20] using h2c z r hr.1)
      t ⟨ht, le_rfl⟩
  have hmono : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 →
        (∫ z : NearPhase, S g0 t2 z ^ 2 / M z.2) ≤ ∫ z : NearPhase, S g0 t1 z ^ 2 / M z.2 := by
    intro g0 A hA hg0m hg0b t1 t2 ht1 h12
    let τ := t2 - t1
    have hτ : 0 ≤ τ := sub_nonneg.mpr h12
    obtain ⟨h1m, _, h1b, _, _⟩ := hS g0 A hA hg0m hg0b
    let A1 := (2 * A) * Real.exp (Llin * t1)
    have h1sm : Measurable (S g0 t1) := h1m.comp (measurable_const.prodMk measurable_id)
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS (S g0 t1) A1 (by positivity) h1sm (h1b t1 ht1)
    have heq2 : S g0 t2 = S (S g0 t1) τ := by
      have hadd : t1 + τ = t2 := add_sub_cancel t1 t2
      rw [← hadd, hcomp g0 A hA hg0m hg0b t1 ht1 τ hτ]
    rw [heq2]
    let Bτ := (2 * A1) * Real.exp (Llin * τ)
    obtain ⟨hnu_i, hK_i, hid⟩ := lin_energy_identity hZ5 hm0 htemp (A := Bτ) (by positivity) hτ h2m
      (fun r hr z => (h2b r hr.1 z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
      (fun z r hr => by simpa only [h20] using h2c z r hr.1)
    rw [h20] at hid
    -- Show dissipation term `∫ s in Ioc 0 τ, ∫ z, (nu g^2/M - K g * g / M) ≥ 0`
    have hdiss_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) τ, ∫ z : NearPhase,
        (nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2 -
          linOpK M (fun w => S (S g0 t1) s (z.1, w)) z.2 * S (S g0 t1) s z / M z.2) := by
      have hsub_i : Integrable (fun p : ℝ × NearPhase =>
          nu M p.2.2 * S (S g0 t1) p.1 p.2 ^ 2 / M p.2.2 -
            linOpK M (fun w => S (S g0 t1) p.1 (p.2.1, w)) p.2.2 * S (S g0 t1) p.1 p.2 / M p.2.2)
          ((volume.restrict (Ioc (0 : ℝ) τ)).prod volume) := hnu_i.sub hK_i
      have hae_s : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc (0 : ℝ) τ)),
          s ∈ Ioc (0 : ℝ) τ ∧
          Integrable (fun z : NearPhase => nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2) ∧
          Integrable (fun z : NearPhase =>
            nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2 -
              linOpK M (fun w => S (S g0 t1) s (z.1, w)) z.2 * S (S g0 t1) s z / M z.2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          hnu_i.prod_right_ae, hsub_i.prod_right_ae] with s hs h1 h2
        exact ⟨hs, h1, h2⟩
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_s] with s ⟨hs, hnu_s, hsub_s⟩
      rw [Measure.volume_eq_prod, integral_prod _ hsub_s]
      refine integral_nonneg_of_ae ?_
      have hnu_x : ∀ᵐ x : Torus3 ∂volume,
          Integrable (fun v : Vec3 => nu M v * S (S g0 t1) s (x, v) ^ 2 / M v) := by
        rw [Measure.volume_eq_prod] at hnu_s
        exact hnu_s.prod_right_ae
      filter_upwards [hnu_x] with x hx
      have hslice : LinXBound M Bτ (fun w => S (S g0 t1) s (x, w)) :=
        ⟨h2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => (h2b s hs.1.le (x, w)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLlin.le)) (by positivity))⟩
      have hgap_x := ((hPprop _ Bτ (by positivity) hslice).2.2.2 hx).2
      have hnn : 0 ≤ cgap * ∫ v : Vec3, nu M v * (S (S g0 t1) s (x, v) -
          linProjLoc m0 temp u (fun w => S (S g0 t1) s (x, w)) v) ^ 2 / M v :=
        mul_nonneg hcgap.le (integral_nonneg fun v =>
          div_nonneg (mul_nonneg (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le)
            (sq_nonneg _)) (hMp v).le)
      exact hnn.trans hgap_x
    linarith
  exact ⟨hscale, hcomp, hmono⟩

set_option maxHeartbeats 1600000 in
/-- Weak sequential compactness in `L²((0, 1) × 𝕋³ × ℝ³, M⁻¹)` with exact pointwise-in-`t`
slice bound `∫⁻ (g t)^2 / M ≤ 1` for every `t ∈ [0, 1]`. -/
private lemma lin_weak_limit_Y
    {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp)
    (gn : ℕ → ℝ → NearPhase → ℝ)
    (hgn_m : ∀ n, Measurable (Function.uncurry (gn n)))
    (hgn_bd : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun z : NearPhase => gn n t z ^ 2 / maxwellian m0 u temp z.2) ∧
      (∫ z : NearPhase, gn n t z ^ 2 / maxwellian m0 u temp z.2) ≤ 1) :
    let M := maxwellian m0 u temp
    let μ01 : Measure (ℝ × NearPhase) := (volume.restrict (Ioo (0 : ℝ) 1)).prod volume
    ∃ (φ : ℕ → ℕ) (g : ℝ → NearPhase → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry g) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∫⁻ z : NearPhase, ENNReal.ofReal (g t z ^ 2 / M z.2)) ≤ 1) ∧
      (∀ ψ : ℝ × NearPhase → ℝ, MemLp ψ 2 μ01 →
        Tendsto (fun k => ∫ p : ℝ × NearPhase,
            (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01)
          atTop
          (𝓝 (∫ p : ℝ × NearPhase, (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01))) := by
  intro M μ01
  classical
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ01) := lin_separable_L2_st
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  let un : ℕ → ℝ × NearPhase → ℝ := fun n p => gn n p.1 p.2 / Real.sqrt (M p.2.2)
  have hun_m (n : ℕ) : Measurable (un n) := (hgn_m n).div (hMm.sqrt.comp measurable_snd.snd)
  have hun_sq_eq (n : ℕ) (p : ℝ × NearPhase) : un n p ^ 2 = gn n p.1 p.2 ^ 2 / M p.2.2 := by
    unfold un; rw [div_pow, Real.sq_sqrt (hMp p.2.2).le]
  have hun_memLp (n : ℕ) : MemLp (un n) 2 μ01 := by
    rw [memLp_two_iff_integrable_sq (hun_m n).aestronglyMeasurable]
    refine ⟨((hun_m n).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (fun p : ℝ × NearPhase => ENNReal.ofReal ‖un n p ^ 2‖) =
        fun p => ENNReal.ofReal (gn n p.1 p.2 ^ 2 / M p.2.2) := by
      funext p; rw [Real.norm_of_nonneg (sq_nonneg _), hun_sq_eq]
    have hm_prod : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal (gn n p.1 p.2 ^ 2 / M p.2.2)) :=
      ENNReal.measurable_ofReal.comp (((hgn_m n).pow_const 2).div (hMm.comp measurable_snd.snd))
    rw [hnorm, lintegral_prod _ hm_prod.aemeasurable]
    have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (gn n t z ^ 2 / M z.2)) ≤
        ∫⁻ _t in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      have hbd := hgn_bd n t ⟨ht.1.le, ht.2.le⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hbd.1 (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (hMp _).le)]
      exact (ENNReal.ofReal_le_ofReal hbd.2).trans_eq ENNReal.ofReal_one
    refine lt_of_le_of_lt hle ?_
    simp [Real.volume_Ioo]
  let uLp : ℕ → Lp ℝ 2 μ01 := fun n => (hun_memLp n).toLp (un n)
  have huLp_norm (n : ℕ) : ‖uLp n‖ ≤ 1 := by
    have hsq : ‖uLp n‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ p, inner ℝ ((uLp n : ℝ × NearPhase → ℝ) p) ((uLp n : ℝ × NearPhase → ℝ) p) ∂μ01) =
          ∫ t in Ioo (0 : ℝ) 1, ∫ z : NearPhase, gn n t z ^ 2 / M z.2 := by
        have h1 : (∫ p, inner ℝ ((uLp n : ℝ × NearPhase → ℝ) p) ((uLp n : ℝ × NearPhase → ℝ) p) ∂μ01) =
            ∫ p, un n p ^ 2 ∂μ01 := by
          refine integral_congr_ae ?_
          filter_upwards [(hun_memLp n).coeFn_toLp] with p hp
          rw [hp, RCLike.inner_apply, conj_trivial, ← sq]
        rw [h1, integral_prod _ (hun_memLp n).integrable_sq]
        refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun z => hun_sq_eq n (t, z)))
      rw [heq]
      have hl_int : IntegrableOn (fun t : ℝ => ∫ z : NearPhase, gn n t z ^ 2 / M z.2) (Ioo (0 : ℝ) 1) volume := by
        have h1 : Integrable (fun t : ℝ => ∫ z : NearPhase, un n (t, z) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (hun_memLp n).integrable_sq.integral_prod_left
        exact h1.congr (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun z => hun_sq_eq n (t, z)))
      calc (∫ t in Ioo (0 : ℝ) 1, ∫ z : NearPhase, gn n t z ^ 2 / M z.2)
          ≤ ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) :=
            setIntegral_mono_on hl_int (integrableOn_const (C := (1 : ℝ)) (by simp))
              measurableSet_Ioo fun t ht => (hgn_bd n t ⟨ht.1.le, ht.2.le⟩).2
        _ = 1 := by simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h1
  let toW : Lp ℝ 2 μ01 → WeakDual ℝ (Lp ℝ 2 μ01) :=
    fun F => (WeakDual.toStrongDual.symm : StrongDual ℝ (Lp ℝ 2 μ01) → _)
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ01) F)
  have hmem_ball (n : ℕ) : toW (uLp n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ01)) 1 := by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toW,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact huLp_norm n
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ01) 0 1 hmem_ball
  let uLim : Lp ℝ 2 μ01 := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ01)).symm (WeakDual.toStrongDual L)
  let um : ℝ × NearPhase → ℝ := (Lp.aestronglyMeasurable uLim).mk (uLim : ℝ × NearPhase → ℝ)
  have hum_m : Measurable um := (Lp.aestronglyMeasurable uLim).stronglyMeasurable_mk.measurable
  have hum_ae : (uLim : ℝ × NearPhase → ℝ) =ᵐ[μ01] um := (Lp.aestronglyMeasurable uLim).ae_eq_mk
  have hum_memLp : MemLp um 2 μ01 := (Lp.memLp uLim).ae_eq hum_ae
  have hweak : ∀ ψ : ℝ × NearPhase → ℝ, MemLp ψ 2 μ01 →
      Tendsto (fun k => ∫ p, un (φ k) p * ψ p ∂μ01) atTop (𝓝 (∫ p, um p * ψ p ∂μ01)) := by
    intro ψ hψ
    let ψLp : Lp ℝ 2 μ01 := hψ.toLp ψ
    have h1 : Tendsto (fun k => (toW (uLp (φ k))) ψLp) atTop (𝓝 (L ψLp)) :=
      ((WeakDual.continuous_eval continuous_id ψLp).tendsto L).comp hφ_lim
    have hL_eq : L ψLp = ∫ p, um p * ψ p ∂μ01 := by
      have h2 : L ψLp = (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ01) uLim) ψLp := by simp [uLim]
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hum_ae, hψ.coeFn_toLp] with p h1' h2'
      rw [h1', h2', RCLike.inner_apply, conj_trivial, mul_comm]
    have hstep_eq (k : ℕ) : (toW (uLp (φ k))) ψLp = ∫ p, un (φ k) p * ψ p ∂μ01 := by
      have h2 : (toW (uLp (φ k))) ψLp = (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ01) (uLp (φ k))) ψLp := rfl
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hun_memLp (φ k)).coeFn_toLp, hψ.coeFn_toLp] with p h1' h2'
      rw [h1', h2', RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hstep_eq, hL_eq] at h1
    exact h1
  -- Show for a.e. `t ∈ Ioo 0 1`, `∫⁻ z, ENNReal.ofReal (um (t, z) ^ 2) ≤ 1`
  have hE_le : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioo (0 : ℝ) 1 →
      (∫ t in E, ∫ z : NearPhase, um (t, z) ^ 2) ≤ volume.real E := by
    intro E hEm hEsub
    let ψ : ℝ × NearPhase → ℝ := fun p => if p.1 ∈ E then um p else 0
    have hψm : Measurable ψ := Measurable.ite (hEm.preimage measurable_fst) hum_m measurable_const
    have hψ_memLp : MemLp ψ 2 μ01 := by
      rw [memLp_two_iff_integrable_sq hψm.aestronglyMeasurable]
      refine hum_memLp.integrable_sq.mono' (hψm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hp : p.1 ∈ E <;> simp [ψ, hp, sq_nonneg]
    have hlim := hweak ψ hψ_memLp
    have hbd_k (k : ℕ) : (∫ p, un (φ k) p * ψ p ∂μ01) ≤
        Real.sqrt (volume.real E) * Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) := by
      let uE : ℝ × NearPhase → ℝ := fun p => if p.1 ∈ E then un (φ k) p else 0
      have huEm : Measurable uE := Measurable.ite (hEm.preimage measurable_fst) (hun_m (φ k)) measurable_const
      have huE_memLp : MemLp uE 2 μ01 := by
        rw [memLp_two_iff_integrable_sq huEm.aestronglyMeasurable]
        refine (hun_memLp (φ k)).integrable_sq.mono' (huEm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hp : p.1 ∈ E <;> simp [uE, hp, sq_nonneg]
      have hprod_eq : (∫ p, un (φ k) p * ψ p ∂μ01) = ∫ p, uE p * ψ p ∂μ01 :=
        integral_congr_ae (Eventually.of_forall fun p => by by_cases hp : p.1 ∈ E <;> simp [uE, ψ, hp])
      rw [hprod_eq]
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (huE_memLp.toLp uE) (hψ_memLp.toLp ψ))
      have hin : inner ℝ (huE_memLp.toLp uE) (hψ_memLp.toLp ψ) = ∫ p, uE p * ψ p ∂μ01 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [huE_memLp.coeFn_toLp, hψ_memLp.coeFn_toLp] with p h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      have hn1 : ‖huE_memLp.toLp uE‖ ^ 2 ≤ volume.real E := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq1 : (∫ p, inner ℝ ((huE_memLp.toLp uE : ℝ × NearPhase → ℝ) p)
              ((huE_memLp.toLp uE : ℝ × NearPhase → ℝ) p) ∂μ01) =
            ∫ t in E, ∫ z : NearPhase, gn (φ k) t z ^ 2 / M z.2 := by
          have ha : (∫ p, inner ℝ ((huE_memLp.toLp uE : ℝ × NearPhase → ℝ) p)
                ((huE_memLp.toLp uE : ℝ × NearPhase → ℝ) p) ∂μ01) = ∫ p, uE p ^ 2 ∂μ01 := by
            refine integral_congr_ae ?_
            filter_upwards [huE_memLp.coeFn_toLp] with p hp
            rw [RCLike.inner_apply, conj_trivial, hp, ← sq]
          rw [ha, integral_prod _ huE_memLp.integrable_sq]
          have hind : (fun t : ℝ => ∫ z : NearPhase, uE (t, z) ^ 2) =
              E.indicator (fun t => ∫ z : NearPhase, gn (φ k) t z ^ 2 / M z.2) := by
            funext t; by_cases ht : t ∈ E
            · simp only [Set.indicator_of_mem ht, uE, if_pos ht]
              exact integral_congr_ae (Eventually.of_forall fun z => hun_sq_eq (φ k) (t, z))
            · simp [Set.indicator_of_notMem ht, uE, ht]
          rw [hind, integral_indicator hEm, Measure.restrict_restrict hEm, Set.inter_eq_left.mpr hEsub]
        rw [heq1]
        have hEfin : volume E ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono hEsub) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
        calc (∫ t in E, ∫ z : NearPhase, gn (φ k) t z ^ 2 / M z.2)
            ≤ ∫ _t in E, (1 : ℝ) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (C := (1 : ℝ)) hEfin) hEm fun t ht =>
                (hgn_bd (φ k) t ⟨(hEsub ht).1.le, (hEsub ht).2.le⟩).2
              have h1 : IntegrableOn (fun t : ℝ => ∫ z : NearPhase, un (φ k) (t, z) ^ 2) (Ioo (0 : ℝ) 1) volume :=
                (hun_memLp (φ k)).integrable_sq.integral_prod_left
              exact (h1.mono_set hEsub).congr (Eventually.of_forall fun t =>
                integral_congr_ae (Eventually.of_forall fun z => hun_sq_eq (φ k) (t, z)))
          _ = volume.real E := by simp
      have hn2 : ‖hψ_memLp.toLp ψ‖ = Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) := by
        have hsq : ‖hψ_memLp.toLp ψ‖ ^ 2 = ∫ p, ψ p ^ 2 ∂μ01 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hψ_memLp.coeFn_toLp] with p hp
          rw [RCLike.inner_apply, conj_trivial, hp, ← sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hin] at hcs
      have hn1' : ‖huE_memLp.toLp uE‖ ≤ Real.sqrt (volume.real E) := by
        have h1 := Real.sqrt_le_sqrt hn1
        rwa [Real.sqrt_sq (norm_nonneg _)] at h1
      exact hcs.trans (by rw [hn2]; exact mul_le_mul_of_nonneg_right hn1' (Real.sqrt_nonneg _))
    have hlim_le : (∫ p, um p * ψ p ∂μ01) ≤ Real.sqrt (volume.real E) * Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) :=
      le_of_tendsto hlim (Eventually.of_forall hbd_k)
    have hψ_eq : (∫ p, um p * ψ p ∂μ01) = ∫ p, ψ p ^ 2 ∂μ01 :=
      integral_congr_ae (Eventually.of_forall fun p => by by_cases hp : p.1 ∈ E <;> simp [ψ, hp, sq])
    have hψ_int_eq : (∫ p, ψ p ^ 2 ∂μ01) = ∫ t in E, ∫ z : NearPhase, um (t, z) ^ 2 := by
      rw [integral_prod _ hψ_memLp.integrable_sq]
      have hind : (fun t : ℝ => ∫ z : NearPhase, ψ (t, z) ^ 2) =
          E.indicator (fun t => ∫ z : NearPhase, um (t, z) ^ 2) := by
        funext t; by_cases ht : t ∈ E <;> simp [ψ, ht]
      rw [hind, integral_indicator hEm, Measure.restrict_restrict hEm, Set.inter_eq_left.mpr hEsub]
    rw [hψ_eq] at hlim_le
    rw [← hψ_int_eq]
    have hnn : 0 ≤ ∫ p, ψ p ^ 2 ∂μ01 := integral_nonneg fun _ => sq_nonneg _
    have hvol_nn : 0 ≤ volume.real E := ENNReal.toReal_nonneg
    by_cases hz : (∫ p, ψ p ^ 2 ∂μ01) = 0
    · rw [hz]; exact hvol_nn
    · have hpos : 0 < ∫ p, ψ p ^ 2 ∂μ01 := lt_of_le_of_ne hnn (Ne.symm hz)
      have hsq_le : Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) ≤ Real.sqrt (volume.real E) := by
        have h1 : Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) * Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) ≤
            Real.sqrt (volume.real E) * Real.sqrt (∫ p, ψ p ^ 2 ∂μ01) := by
          rwa [Real.mul_self_sqrt hnn]
        exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr hpos)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
      rwa [Real.sq_sqrt hnn, Real.sq_sqrt hvol_nn] at h2
  -- Deduce `∀ᵐ t ∂volume.restrict (Ioo 0 1), ∫⁻ z, ENNReal.ofReal (um (t, z) ^ 2) ≤ 1`
  have hm_um : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal (um p ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hum_m.pow_const 2)
  let S_good : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
    (∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)) ≤ 1}
  have hS_good_m : MeasurableSet S_good :=
    measurableSet_Ioo.inter (measurableSet_le hm_um.lintegral_prod_right measurable_const)
  have hS_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ∈ S_good := by
    have hbad_zero : (volume.restrict (Ioo (0 : ℝ) 1)) (S_goodᶜ) = 0 := by
      have hsub : S_goodᶜ ∩ Ioo (0 : ℝ) 1 =
          ⋃ m : ℕ, {t ∈ Ioo (0 : ℝ) 1 | ENNReal.ofReal (1 + (m + 1 : ℝ)⁻¹) ≤
            ∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)} := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, S_good, Set.mem_setOf_eq, not_and, not_le,
          Set.mem_iUnion]
        constructor
        · rintro ⟨h1, ht⟩
          have hgt : 1 < ∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2) := h1 ht
          by_cases htop : (∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)) = ⊤
          · exact ⟨0, ht, by rw [htop]; exact le_top⟩
          · have hlt : (1 : ℝ) < (∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)).toReal := by
              have hlt1 := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hgt
              simpa only [ENNReal.toReal_one] using hlt1
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            refine ⟨m, ht, ?_⟩
            have hstep : ENNReal.ofReal (1 + (m + 1 : ℝ)⁻¹) ≤
                ENNReal.ofReal ((∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)).toReal) :=
              ENNReal.ofReal_le_ofReal (by rw [one_div] at hm; linarith)
            rwa [ENNReal.ofReal_toReal htop] at hstep
        · rintro ⟨m, ht, hge⟩
          refine ⟨fun _ => lt_of_lt_of_le ?_ hge, ht⟩
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < m + 1)])
      rw [Measure.restrict_apply hS_good_m.compl, hsub]
      refine measure_iUnion_null fun m => ?_
      let Em : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | ENNReal.ofReal (1 + (m + 1 : ℝ)⁻¹) ≤
        ∫⁻ z : NearPhase, ENNReal.ofReal (um (t, z) ^ 2)}
      have hEm_m : MeasurableSet Em :=
        measurableSet_Ioo.inter (measurableSet_le measurable_const hm_um.lintegral_prod_right)
      have hEm_sub : Em ⊆ Ioo (0 : ℝ) 1 := fun _ h => h.1
      have hEm_fin : volume Em ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hEm_sub) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
      by_contra hne
      have hpos : 0 < volume.real Em := ENNReal.toReal_pos hne hEm_fin
      have hle := hE_le Em hEm_m hEm_sub
      have hge : (1 + (m + 1 : ℝ)⁻¹) * volume.real Em ≤ ∫ t in Em, ∫ z : NearPhase, um (t, z) ^ 2 := by
        have hslice_int : ∀ᵐ t : ℝ ∂(volume.restrict Em), Integrable (fun z : NearPhase => um (t, z) ^ 2) :=
          (Measure.restrict_mono hEm_sub le_rfl).absolutelyContinuous hum_memLp.integrable_sq.prod_right_ae
        have hge_ae : ∀ᵐ t : ℝ ∂(volume.restrict Em), 1 + (m + 1 : ℝ)⁻¹ ≤ ∫ z : NearPhase, um (t, z) ^ 2 := by
          filter_upwards [ae_restrict_mem hEm_m, hslice_int] with t ht hi
          have h1 := ht.2
          rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at h1
          exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h1
        have hEm_int : IntegrableOn (fun t : ℝ => ∫ z : NearPhase, um (t, z) ^ 2) Em volume :=
          (show IntegrableOn (fun t : ℝ => ∫ z : NearPhase, um (t, z) ^ 2) (Ioo (0 : ℝ) 1) volume from
            hum_memLp.integrable_sq.integral_prod_left).mono_set hEm_sub
        have h2 := setIntegral_mono_ae_restrict (integrableOn_const (C := 1 + (m + 1 : ℝ)⁻¹) hEm_fin)
          hEm_int hge_ae
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
        exact h2
      have hinv_pos : 0 < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    exact ae_iff.mpr hbad_zero
  -- Define clean representative `g` equal to `√M * um` on `S_good` and `0` elsewhere
  let g : ℝ → NearPhase → ℝ := fun t z => if t ∈ S_good then Real.sqrt (M z.2) * um (t, z) else 0
  have hgm : Measurable (Function.uncurry g) :=
    Measurable.ite (hS_good_m.preimage measurable_fst) ((hMm.sqrt.comp measurable_snd.snd).mul hum_m) measurable_const
  have hg_slice (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (∫⁻ z : NearPhase, ENNReal.ofReal (g t z ^ 2 / M z.2)) ≤ 1 := by
    by_cases htg : t ∈ S_good
    · have heq : (fun z : NearPhase => ENNReal.ofReal (g t z ^ 2 / M z.2)) =
          fun z => ENNReal.ofReal (um (t, z) ^ 2) := by
        funext z; simp only [g, if_pos htg, mul_pow, Real.sq_sqrt (hMp z.2).le,
          mul_div_cancel_left₀ _ (hMp z.2).ne']
      rw [heq]; exact htg.2
    · simp [g, htg]
  have hg_ae : (fun p : ℝ × NearPhase => g p.1 p.2 / Real.sqrt (M p.2.2)) =ᵐ[μ01] um := by
    have hprod_ae : ∀ᵐ p : ℝ × NearPhase ∂μ01, p.1 ∈ S_good :=
      (Measure.ae_prod_iff_ae_ae (hS_good_m.preimage measurable_fst)).mpr
        (by filter_upwards [hS_ae] with t ht; exact Eventually.of_forall fun _ => ht)
    filter_upwards [hprod_ae] with p hp
    simp only [g, if_pos hp, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hMp p.2.2)).ne']
  refine ⟨φ, g, hφ_mono, hgm, hg_slice, fun ψ hψ => ?_⟩
  have hlim := hweak ψ hψ
  have hrhs : (∫ p, um p * ψ p ∂μ01) = ∫ p, (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01 :=
    integral_congr_ae (hg_ae.symm.mono fun p hp => by
      have hp' : um p = g p.1 p.2 / Real.sqrt (M p.2.2) := hp
      dsimp only; rw [hp'])
  rwa [hrhs] at hlim

end BoltzmannRelaxation
