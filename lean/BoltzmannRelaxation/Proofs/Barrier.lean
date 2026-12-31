-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

/-!
# Proof of Lemma 4.1 (`lem:barrier`, Section 4)

Pointwise Gaussian-tail barrier inequality for the hard-sphere gain operator:
there exist `R₂ ≥ 1` and an absolute constant `C > 0` such that for all `R ≥ R₂`, `C_* ≥ 0`,
every measurable `h : ℝ³ → ℝ` with `0 ≤ h ≤ Ψ_R`, and every `v ∈ ℝ³` with `|v| ≥ R`,
`Q⁺(h, h)(v) ≤ (1/2) ν_h(v) Ψ_R(v) + C C_* R⁻⁸ Ψ_R(v)`.

Uses only `ZhuCarlemanZ5` (eq. (3.5) / Zhu (4.1)) and elementary calculus on `ℝ³`.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

/-- Auxiliary integral `J(κ) = ∫₀^∞ u exp(-6 u² + 12 κ u) du` (Section 4). -/
noncomputable def barrierJ (κ : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u * Real.exp (-6 * u ^ 2 + 12 * κ * u)

lemma barrierJ_zero : barrierJ 0 = 1 / 12 := by
  unfold barrierJ
  simpa using integral_J_zero

/-- Orthogonality energy identity for Carleman points `a = v + sω`, `b = v + re` with `e ⊥ ω`:
`|a|² + |b|² = |v|² + |v + sω + re|²` and `|a|² = |v|² + s² + 2s(v·ω)` and `b·ω = v·ω`. -/
lemma carleman_pythagoras (v : Vec3) (ω : Sphere2) (θ s r : ℝ) :
    let a := v + s • ω.1
    let b := v + r • orthoDir ω θ
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖v + s • ω.1 + r • orthoDir ω θ‖ ^ 2 ∧
    ‖a‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 + 2 * s * inner ℝ v ω.1 ∧
    inner ℝ b ω.1 = inner ℝ v ω.1 := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  have he : ‖orthoDir ω θ‖ = 1 := orthoDir_norm ω θ
  have horth : inner ℝ (orthoDir ω θ) ω.1 = 0 := orthoDir_inner_eq_zero ω θ
  have horth' : inner ℝ ω.1 (orthoDir ω θ) = 0 := by rw [real_inner_comm]; exact horth
  have h1 : ‖v + s • ω.1‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 + 2 * s * inner ℝ v ω.1 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs, inner_smul_right]
    ring
  have h2 : ‖v + r • orthoDir ω θ‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 + 2 * r * inner ℝ v (orthoDir ω θ) := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, inner_smul_right]
    ring
  have h3 : ‖v + s • ω.1 + r • orthoDir ω θ‖ ^ 2 =
      ‖v‖ ^ 2 + s ^ 2 + r ^ 2 + 2 * s * inner ℝ v ω.1 + 2 * r * inner ℝ v (orthoDir ω θ) := by
    rw [norm_add_sq_real, h1, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
      inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right, horth']
    ring
  have h4 : inner ℝ (v + r • orthoDir ω θ) ω.1 = inner ℝ v ω.1 := by
    rw [inner_add_left, inner_smul_left, horth]
    ring
  exact ⟨by linarith [h1, h2, h3], h1, h4⟩

/-- Continuity of `barrierJ` at `0` gives a small absolute `κ ∈ (0, 1/4)` such that
`4 (1 - κ²)^{-3/2} exp(6 κ⁴) J(κ) (1 - κ)^{-2} ≤ 1 / 2`. -/
lemma exists_barrier_kappa :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧
      4 * (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ *
        (1 - κ) ^ (-2 : ℝ) ≤ 1 / 2 := by
  -- Dominator `Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2))` is integrable on `Ioi 0`
  have hdom_int : IntegrableOn (fun u : ℝ => Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2)))
      (Ioi 0) volume := by
    let F : ℝ → ℝ := fun u => -(1 / 6 : ℝ) * Real.exp (-3 * u ^ 2)
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-3 * u ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => -3 * s ^ 2) (-6 * u) u := by
        have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u)
        convert hpow.const_mul (-3 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-3 * s ^ 2))
          (Real.exp (-3 * u ^ 2) * (-6 * u)) u := h1.exp
      convert h2.const_mul (-(1 / 6 : ℝ)) using 1; ring
    have htend : Tendsto F atTop (nhds 0) := by
      have hsq : Tendsto (fun u : ℝ => 3 * u ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
      have hexp : Tendsto (fun u : ℝ => Real.exp (-(3 * u ^ 2))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      have hF : F = fun u => -(1 / 6 : ℝ) * Real.exp (-(3 * u ^ 2)) := by
        ext u; simp [F]
      rw [hF]
      simpa using hexp.const_mul (-(1 / 6 : ℝ))
    have hbase : IntegrableOn (fun u : ℝ => u * Real.exp (-3 * u ^ 2)) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
        (fun u hu => hderiv u (le_of_lt hu))
        (fun u hu => by have := mem_Ioi.mp hu; positivity) htend
    exact hbase.const_mul _
  have hJ_tend : Tendsto barrierJ (nhdsWithin 0 (Ioi 0)) (nhds (1 / 12)) := by
    rw [← barrierJ_zero]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2)))
    · exact Eventually.of_forall fun κ =>
        (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-6 * u ^ 2 + 12 * κ * u)).aestronglyMeasurable
    · have hmem : Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hmem] with κ hκ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_le : -6 * u ^ 2 + 12 * κ * u ≤ 3 / 4 + -3 * u ^ 2 := by
        have h1 : 12 * κ * u ≤ 3 * u := by nlinarith [hκ.2]
        nlinarith [sq_nonneg (u - 1 / 2)]
      calc u * Real.exp (-6 * u ^ 2 + 12 * κ * u)
          ≤ u * Real.exp (3 / 4 + -3 * u ^ 2) := by gcongr
        _ = Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2)) := by rw [Real.exp_add]; ring
    · exact hdom_int
    · filter_upwards with u
      have hcont : Continuous (fun κ : ℝ => u * Real.exp (-6 * u ^ 2 + 12 * κ * u)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let f : ℝ → ℝ := fun κ =>
    4 * (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ * (1 - κ) ^ (-2 : ℝ)
  have hf_tend : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (1 / 3)) := by
    have h1 : Tendsto (fun κ : ℝ => (1 - κ ^ 2) ^ (-(3 : ℝ) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun κ : ℝ => (1 - κ ^ 2) ^ (-(3 : ℝ) / 2)) 0 := by
        refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
        exact continuousAt_const.sub (continuousAt_id.pow 2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun κ : ℝ => Real.exp (6 * κ ^ 4)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun κ : ℝ => Real.exp (6 * κ ^ 4)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun κ : ℝ => (1 - κ) ^ (-2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun κ : ℝ => (1 - κ) ^ (-2 : ℝ)) 0 := by
        refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
        exact continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := ((((tendsto_const_nhds (x := (4 : ℝ))).mul h1).mul h2).mul hJ_tend).mul h3
    convert hprod using 1
    norm_num
  have hlt : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Ioi 0), f κ < 1 / 2 :=
    hf_tend.eventually (gt_mem_nhds (by norm_num))
  have hmem : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Ioi 0), κ ∈ Ioo (0 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨κ, hκmem, hκlt⟩ := (hmem.and hlt).exists
  exact ⟨κ, hκmem.1, hκmem.2, le_of_lt hκlt⟩

/-- Pointwise barrier ratio inequality (eq. (4.4) of the paper):
if `C_* ≥ 0`, `R ≥ 1`, `‖v‖ ≥ R`, `a = v + sω`, `‖a‖² ≥ ‖v‖² / 2`, `β = v · ω`, and
`z = max (1 - ‖a‖² / R²) 0`, then `0 ≤ z ≤ min (1/2) (β² / R²)` and
`Ψ_R(a) ≤ (‖v‖ / ‖a‖)³ exp(6 z²) exp(-6 (s² + 2sβ) / R²) Ψ_R(v)`. -/
lemma barrierPsi_ratio (Cstar R : ℝ) (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R)
    (v : Vec3) (hv : R ≤ ‖v‖) (ω : Sphere2) (s : ℝ)
    (ha_half : ‖v‖ ^ 2 / 2 ≤ ‖v + s • ω.1‖ ^ 2) :
    let a := v + s • ω.1
    let β := inner ℝ v ω.1
    let z := max (1 - ‖a‖ ^ 2 / R ^ 2) 0
    0 ≤ z ∧ z ≤ 1 / 2 ∧ z ≤ β ^ 2 / R ^ 2 ∧
    barrierPsi Cstar R a ≤
      (‖v‖ / ‖a‖) ^ 3 * Real.exp (6 * z ^ 2) *
        Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) * barrierPsi Cstar R v := by
  intro a β z
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R ^ 2 := by positivity
  have hvpos : 0 < ‖v‖ := by linarith
  have ha2 : ‖a‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 + 2 * s * β := (carleman_pythagoras v ω 0 s 0).2.1
  have ha_ge : ‖v‖ ^ 2 - β ^ 2 ≤ ‖a‖ ^ 2 := by
    have : 0 ≤ (s + β) ^ 2 := sq_nonneg _
    linarith [ha2]
  have ha_pos : 0 < ‖a‖ := by
    have h1 : 0 < ‖a‖ ^ 2 := by nlinarith
    exact lt_of_le_of_ne (norm_nonneg a) (fun h => by rw [← h, zero_pow two_ne_zero] at h1; linarith)
  have hz0 : 0 ≤ z := le_max_right _ _
  have hz_half : z ≤ 1 / 2 := by
    apply max_le _ (by norm_num)
    have h1 : 1 / 2 ≤ ‖a‖ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ hR2pos]
      nlinarith
    linarith
  have hz_beta : z ≤ β ^ 2 / R ^ 2 := by
    apply max_le _ (by positivity)
    have h1 : (‖v‖ ^ 2 - β ^ 2) / R ^ 2 ≤ ‖a‖ ^ 2 / R ^ 2 :=
      div_le_div_of_nonneg_right ha_ge (le_of_lt hR2pos)
    have h2 : 1 ≤ ‖v‖ ^ 2 / R ^ 2 := (one_le_div hR2pos).mpr (by nlinarith)
    have h3 : (‖v‖ ^ 2 - β ^ 2) / R ^ 2 = ‖v‖ ^ 2 / R ^ 2 - β ^ 2 / R ^ 2 := sub_div _ _ _
    linarith
  refine ⟨hz0, hz_half, hz_beta, ?_⟩
  -- Unified expression for `barrierPsi Cstar R v` since `R ≤ ‖v‖`
  have hv_psi : barrierPsi Cstar R v =
      Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
        Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1)) := by
    unfold barrierPsi
    split_ifs with hle
    · have hveq : ‖v‖ = R := le_antisymm hle hv
      rw [ang, hveq, div_self (ne_of_gt hRpos), div_self (ne_of_gt hR2pos)]
      simp
    · rfl
  have hexp_diff :
      Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) * Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1)) =
      Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)) := by
    rw [← Real.exp_add]
    congr 1
    have : ‖a‖ ^ 2 - ‖v‖ ^ 2 = s ^ 2 + 2 * s * β := by linarith [ha2]
    field_simp
    linarith [ha2]
  by_cases haR : ‖a‖ ≤ R
  · -- Case `‖a‖ ≤ R`
    have ha_psi : barrierPsi Cstar R a = Cstar * ang a ^ (-12 : ℝ) := by
      unfold barrierPsi; rw [ite_eq_left haR]
    have hz_eq : z = 1 - ‖a‖ ^ 2 / R ^ 2 := by
      have : ‖a‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one hR2pos).mpr (by nlinarith [norm_nonneg a])
      exact max_eq_left (by linarith)
    -- `ang a ^ (-12) ≤ angR R ^ (-12) * (R / ‖a‖) ^ 12`
    have hang_ratio : ang a ^ (-12 : ℝ) ≤ angR R ^ (-12 : ℝ) * (R / ‖a‖) ^ (12 : ℝ) := by
      have hangR_pos := angR_pos R
      have hanga_pos := ang_pos a
      have hsq : angR R ^ 2 * ‖a‖ ^ 2 ≤ ang a ^ 2 * R ^ 2 := by
        rw [angR_sq, ang_sq]
        nlinarith [norm_nonneg a]
      have h1 : angR R * ‖a‖ ≤ R * ang a := by
        have hpos1 : 0 ≤ angR R * ‖a‖ := by positivity
        have hpos2 : 0 ≤ R * ang a := by positivity
        nlinarith [sq_nonneg (R * ang a - angR R * ‖a‖)]
      have hdiv : angR R / ang a ≤ R / ‖a‖ := by
        rw [div_le_div_iff₀ hanga_pos ha_pos]
        exact h1
      have hpow : (angR R / ang a) ^ (12 : ℝ) ≤ (R / ‖a‖) ^ (12 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      rw [Real.div_rpow (le_of_lt hangR_pos) (le_of_lt hanga_pos)] at hpow
      have hmul : angR R ^ (12 : ℝ) ≤ ang a ^ (12 : ℝ) * (R / ‖a‖) ^ (12 : ℝ) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hanga_pos _)).mp hpow |>.trans_eq (mul_comm _ _)
      have hneg1 : ang a ^ (-12 : ℝ) = (ang a ^ (12 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hanga_pos)]
      have hneg2 : angR R ^ (-12 : ℝ) = (angR R ^ (12 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hangR_pos)]
      rw [hneg1, hneg2]
      have hposA : 0 < ang a ^ (12 : ℝ) := Real.rpow_pos_of_pos hanga_pos _
      have hposR : 0 < angR R ^ (12 : ℝ) := Real.rpow_pos_of_pos hangR_pos _
      rw [inv_mul_eq_div, inv_le_iff_one_le_mul₀ hposA, div_mul_eq_mul_div,
        one_le_div hposR, mul_comm]
      exact hmul
    -- `(R / ‖a‖) ^ 12 = (1 - z) ^ (-6) ≤ exp(6 z + 6 z²)`
    have hpow_exp : (R / ‖a‖) ^ (12 : ℝ) ≤
        Real.exp (6 * z ^ 2) * Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)) := by
      have h1mz : 1 - z = ‖a‖ ^ 2 / R ^ 2 := by linarith [hz_eq]
      have h1mz_pos : 0 < 1 - z := by rw [h1mz]; positivity
      have hlog := neg_log_one_sub_le hz0 hz_half
      have h6 : -6 * Real.log (1 - z) ≤ 6 * z + 6 * z ^ 2 := by linarith
      have hrw : (R / ‖a‖) ^ (12 : ℝ) = Real.exp (-6 * Real.log (1 - z)) := by
        rw [h1mz, Real.rpow_def_of_pos (by positivity)]
        congr 1
        have : Real.log (‖a‖ ^ 2 / R ^ 2) = -2 * Real.log (R / ‖a‖) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_div (ne_of_gt hRpos) (ne_of_gt ha_pos),
            Real.log_pow, Real.log_pow]
          push_cast; ring
        rw [this]; ring
      rw [hrw, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hz_eq]
    -- `(‖v‖ / ‖a‖) ^ 3 * (‖v‖ / R) ^ (-3) = (R / ‖a‖) ^ 3 ≥ 1`
    have hcub : 1 ≤ (‖v‖ / ‖a‖) ^ 3 * (‖v‖ / R) ^ (-3 : ℝ) := by
      have hvr : (‖v‖ / R) ^ (-3 : ℝ) = ((‖v‖ / R) ^ (3 : ℕ))⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
      rw [hvr]
      have h1 : (‖v‖ / ‖a‖) ^ 3 * ((‖v‖ / R) ^ 3)⁻¹ = (R / ‖a‖) ^ 3 := by
        field_simp
      rw [h1]
      exact one_le_pow₀ ((one_le_div ha_pos).mpr haR)
    rw [ha_psi, hv_psi]
    have hangR_pos := angR_pos R
    have hA : ang a ^ (-12 : ℝ) ≤
        angR R ^ (-12 : ℝ) * (Real.exp (6 * z ^ 2) * Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1))) :=
      le_trans hang_ratio (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
    have hB : Cstar * ang a ^ (-12 : ℝ) ≤
        ((‖v‖ / ‖a‖) ^ 3 * (‖v‖ / R) ^ (-3 : ℝ)) *
          (Cstar * angR R ^ (-12 : ℝ) *
            (Real.exp (6 * z ^ 2) * Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)))) := by
      calc Cstar * ang a ^ (-12 : ℝ)
          ≤ 1 * (Cstar * angR R ^ (-12 : ℝ) *
              (Real.exp (6 * z ^ 2) * Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)))) := by
            rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hA hCstar
        _ ≤ _ := mul_le_mul_of_nonneg_right hcub (by positivity)
    calc Cstar * ang a ^ (-12 : ℝ)
        ≤ ((‖v‖ / ‖a‖) ^ 3 * (‖v‖ / R) ^ (-3 : ℝ)) *
            (Cstar * angR R ^ (-12 : ℝ) *
              (Real.exp (6 * z ^ 2) * Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)))) := hB
      _ = (‖v‖ / ‖a‖) ^ 3 * Real.exp (6 * z ^ 2) *
            (Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) *
              Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))) *
            (Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ)) := by
            rw [hexp_diff]; ring
      _ = (‖v‖ / ‖a‖) ^ 3 * Real.exp (6 * z ^ 2) *
            Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) *
            (Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
              Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))) := by ring
  · -- Case `‖a‖ > R`: exact equality with `z = 0`!
    push Not at haR
    have ha_psi : barrierPsi Cstar R a =
        Cstar * angR R ^ (-12 : ℝ) * (‖a‖ / R) ^ (-3 : ℝ) *
          Real.exp (-6 * (‖a‖ ^ 2 / R ^ 2 - 1)) := by
      unfold barrierPsi; rw [ite_eq_right (not_le_of_gt haR)]
    have hz_eq : z = 0 := by
      have : 1 < ‖a‖ ^ 2 / R ^ 2 := (one_lt_div hR2pos).mpr (by nlinarith)
      exact max_eq_right (by linarith)
    have hcub : (‖a‖ / R) ^ (-3 : ℝ) = (‖v‖ / ‖a‖) ^ 3 * (‖v‖ / R) ^ (-3 : ℝ) := by
      have h1 : (‖a‖ / R) ^ (-3 : ℝ) = ((‖a‖ / R) ^ (3 : ℕ))⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
      have h2 : (‖v‖ / R) ^ (-3 : ℝ) = ((‖v‖ / R) ^ (3 : ℕ))⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
      rw [h1, h2]
      field_simp
    rw [ha_psi, hv_psi, hz_eq, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
      hcub, ← hexp_diff]
    apply le_of_eq
    ring

/-- Helper 1D exponential integral `∫₀^∞ exp(-c u) du = 1 / c` for `c > 0`. -/
lemma lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * u))) = ENNReal.ofReal (1 / c) := by
  let F : ℝ → ℝ := fun u => -(1 / c) * Real.exp (-c * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -c * s) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    convert (h1.exp).const_mul (-(1 / c)) using 1
    field_simp
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => c * u) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have h2 : Tendsto (fun u : ℝ => Real.exp (-(c * u))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hF : F = fun u => -(1 / c) * Real.exp (-(c * u)) := by
      ext u; simp [F, neg_mul]
    rw [hF]; simpa using h2.const_mul (-(1 / c))
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu => hderiv u (le_of_lt hu))
      (fun u _ => (Real.exp_pos _).le) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => (Real.exp_pos _).le)]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt
    (fun u hu => hderiv u (le_of_lt hu)) hint htend
  rw [hval]
  simp [F]

/-- Helper 1D Gaussian-linear integral `∫₀^∞ u exp(-c u²) du = 1 / (2 c)` for `c > 0`. -/
lemma lintegral_mul_exp_neg_mul_sq_Ioi {c : ℝ} (hc : 0 < c) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-c * u ^ 2))) = ENNReal.ofReal (1 / (2 * c)) := by
  let F : ℝ → ℝ := fun u => -(1 / (2 * c)) * Real.exp (-c * u ^ 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-c * u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -c * s ^ 2) (-2 * c * u) u := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      convert hp.const_mul (-c) using 1; ring
    convert (h1.exp).const_mul (-(1 / (2 * c))) using 1
    field_simp
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => c * u ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun u : ℝ => Real.exp (-(c * u ^ 2))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hF : F = fun u => -(1 / (2 * c)) * Real.exp (-(c * u ^ 2)) := by
      ext u; simp [F, neg_mul]
    rw [hF]; simpa using h2.const_mul (-(1 / (2 * c)))
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-c * u ^ 2)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu => hderiv u (le_of_lt hu))
      (fun u hu => by have : 0 < u := hu; positivity) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have : 0 < u := hu; positivity)]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt
    (fun u hu => hderiv u (le_of_lt hu)) hint htend
  rw [hval]
  simp [F]

/-- Helper 1D shifted-Gaussian integral bound for Region 3:
for every `ζ ≥ 0`, `∫⁻ u > 0, ofReal (u * exp(-6 (u - ζ)²)) ≤ ofReal (1 / 6 + 2 * exp(1) * ζ)`. -/
lemma lintegral_shifted_gaussian_le {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-6 * (u - ζ) ^ 2))) ≤
      ENNReal.ofReal (1 / 6 + 2 * Real.exp 1 * ζ) := by
  have hstep1 :
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-6 * (u - ζ) ^ 2))) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal ((|u - ζ| + ζ) * Real.exp (-6 * (u - ζ) ^ 2)) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_) (setLIntegral_le_lintegral _ _)
    have hu0 : 0 < u := hu
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [le_abs_self (u - ζ)]
  refine le_trans hstep1 ?_
  rw [MeasureTheory.lintegral_sub_right_eq_self
    (fun t : ℝ => ENNReal.ofReal ((|t| + ζ) * Real.exp (-6 * t ^ 2))) ζ]
  -- Split `ℝ = Iic 0 ∪ Ioi 0` and use evenness
  have hsplit : (∫⁻ t : ℝ, ENNReal.ofReal ((|t| + ζ) * Real.exp (-6 * t ^ 2))) =
      ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ζ) * Real.exp (-6 * t ^ 2)) := by
    have hunion : (Set.univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
    rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi hdisj]
    have heven : (∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal ((|t| + ζ) * Real.exp (-6 * t ^ 2))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ζ) * Real.exp (-6 * t ^ 2)) := by
      have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio 0 := by
        ext x; simp only [mem_image, mem_Ioi, mem_Iio]
        exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← himg,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
          (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      simp [abs_of_pos ht0]
    have hpos : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((|t| + ζ) * Real.exp (-6 * t ^ 2))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ζ) * Real.exp (-6 * t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
    rw [heven, hpos, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [hsplit]
  have hadd : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ζ) * Real.exp (-6 * t ^ 2))) =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-6 * t ^ 2))) +
      ENNReal.ofReal ζ * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-6 * t ^ 2))) := by
    have hrw : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((t + ζ) * Real.exp (-6 * t ^ 2)) =
        ENNReal.ofReal (t * Real.exp (-6 * t ^ 2)) +
        ENNReal.ofReal ζ * ENNReal.ofReal (Real.exp (-6 * t ^ 2)) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hζ]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrw,
      lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
  rw [hadd, lintegral_mul_exp_neg_mul_sq_Ioi (by norm_num : (0 : ℝ) < 6)]
  have hexp_le : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-6 * t ^ 2))) ≤
      ENNReal.ofReal (Real.exp 1) := by
    calc (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-6 * t ^ 2)))
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-1 * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          nlinarith [sq_nonneg (t - 1 / 2)]
      _ = ENNReal.ofReal (Real.exp 1) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 * t)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (Real.exp 1) := by
          rw [lintegral_exp_neg_mul_Ioi zero_lt_one]; simp
  calc ENNReal.ofReal 2 * (ENNReal.ofReal (1 / (2 * 6)) +
        ENNReal.ofReal ζ * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-6 * t ^ 2)))
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 12) + ENNReal.ofReal ζ * ENNReal.ofReal (Real.exp 1)) := by
        gcongr; norm_num
    _ = ENNReal.ofReal (1 / 6 + 2 * Real.exp 1 * ζ) := by
        rw [← ENNReal.ofReal_mul hζ, ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

lemma barrierPsi_nonneg {Cstar R : ℝ} (hCstar : 0 ≤ Cstar) (hR : 0 < R) (w : Vec3) :
    0 ≤ barrierPsi Cstar R w := by
  unfold barrierPsi
  split_ifs
  · exact mul_nonneg hCstar (Real.rpow_nonneg (ang_pos w).le _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg hCstar (Real.rpow_nonneg (angR_pos R).le _))
      (Real.rpow_nonneg (div_nonneg (norm_nonneg w) hR.le) _)) (Real.exp_pos _).le

lemma measurable_ang : Measurable ang := by
  unfold ang angR
  fun_prop

lemma measurable_barrierPsi (Cstar R : ℝ) : Measurable (barrierPsi Cstar R) := by
  unfold barrierPsi
  refine Measurable.ite (measurableSet_le measurable_norm measurable_const) ?_ ?_
  · exact measurable_const.mul (measurable_ang.pow_const _)
  · exact (((measurable_const.mul ((measurable_norm.div_const R).pow_const _))).mul
      (Real.continuous_exp.measurable.comp (by fun_prop)))

/-- Helper 1D integral `∫₀^∞ (1 + ζ) max(1, ζ)⁻³ dζ ≤ 4` for Region 3. -/
lemma lintegral_zeta_tail_le :
    (∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ))) ≤ ENNReal.ofReal 4 := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi le_rfl
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have h1 : (∫⁻ ζ in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ))) ≤ ENNReal.ofReal 2 := by
    calc (∫⁻ ζ in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)))
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal 2 := by
          refine setLIntegral_mono' measurableSet_Ioc fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
          rw [max_eq_left hζ.2, Real.one_rpow, mul_one]; linarith [hζ.2]
      _ = ENNReal.ofReal 2 := by rw [setLIntegral_const, Real.volume_Ioc]; simp
  have h2 : (∫⁻ ζ in Ioi (1 : ℝ), ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ))) ≤ ENNReal.ofReal 2 := by
    calc (∫⁻ ζ in Ioi (1 : ℝ), ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)))
        ≤ ∫⁻ ζ in Ioi (1 : ℝ), ENNReal.ofReal (2 * ζ ^ (-2 : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
          have hζ1 : 1 < ζ := hζ
          rw [max_eq_right (le_of_lt hζ1)]
          have h1z : 1 + ζ ≤ 2 * ζ := by linarith
          have hpow : ζ * ζ ^ (-3 : ℝ) = ζ ^ (-2 : ℝ) := by
            nth_rw 1 [← Real.rpow_one ζ]
            rw [← Real.rpow_add (by linarith)]; norm_num
          calc (1 + ζ) * ζ ^ (-3 : ℝ)
              ≤ (2 * ζ) * ζ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right h1z (by positivity)
            _ = 2 * ζ ^ (-2 : ℝ) := by rw [mul_assoc, hpow]
      _ = ENNReal.ofReal 2 := by
          let F : ℝ → ℝ := fun ζ => -2 * ζ⁻¹
          have hderiv : ∀ ζ ∈ Ici (1 : ℝ), HasDerivAt F (2 * ζ ^ (-2 : ℝ)) ζ := by
            intro ζ hζ
            have hζ0 : ζ ≠ 0 := by linarith [mem_Ici.mp hζ]
            have h1 := (hasDerivAt_inv hζ0).const_mul (-2 : ℝ)
            convert h1 using 1
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [mem_Ici.mp hζ]),
              Real.rpow_natCast]
            ring
          have htend : Tendsto F atTop (nhds 0) := by
            have hinv : Tendsto (fun ζ : ℝ => ζ⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
            simpa [F] using hinv.const_mul (-2 : ℝ)
          have hint : IntegrableOn (fun ζ : ℝ => 2 * ζ ^ (-2 : ℝ)) (Ioi 1) volume :=
            integrableOn_Ioi_deriv_of_nonneg (hderiv 1 le_rfl).continuousAt.continuousWithinAt
              (fun ζ hζ => hderiv ζ (le_of_lt hζ))
              (fun ζ hζ => by have : 1 < ζ := hζ; positivity) htend
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ; have : 1 < ζ := hζ; positivity)]
          have hval := integral_Ioi_of_hasDerivAt_of_tendsto
            (hderiv 1 le_rfl).continuousAt.continuousWithinAt
            (fun ζ hζ => hderiv ζ (le_of_lt hζ)) hint htend
          rw [hval]; simp [F]
  calc (∫⁻ ζ in Ioc (0 : ℝ) 1, _) + (∫⁻ ζ in Ioi (1 : ℝ), _)
      ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add h1 h2
    _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `‖v - w‖ * barrierPsi Cstar R w` has finite Lebesgue integral on `ℝ³`. -/
lemma nuENN_barrierPsi_lt_top (Cstar R : ℝ) (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R) (v : Vec3) :
    nuENN (barrierPsi Cstar R) v < ⊤ := by
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R ^ 2 := by positivity
  set c := 6 / R ^ 2
  have hc : 0 < c := by positivity
  let B := Metric.closedBall (0 : Vec3) R
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  unfold nuENN
  rw [← lintegral_add_compl _ hB]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hle : (∫⁻ w in B, ENNReal.ofReal (‖v - w‖ * barrierPsi Cstar R w)) ≤
        ENNReal.ofReal ((‖v‖ + R) * Cstar) * volume B := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hB fun w hw => ENNReal.ofReal_le_ofReal ?_
      have hwR : ‖w‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
      have hpsi : barrierPsi Cstar R w ≤ Cstar := by
        unfold barrierPsi; rw [ite_eq_left hwR]
        have hang1 : 1 ≤ ang w := one_le_angR ‖w‖
        have hpow : ang w ^ (-12 : ℝ) ≤ 1 := by
          rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hang1)
        nlinarith
      have hdist : ‖v - w‖ ≤ ‖v‖ + R := le_trans (norm_sub_le v w) (by linarith)
      exact mul_le_mul hdist hpsi (barrierPsi_nonneg hCstar hRpos w) (by positivity)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
  · set K : ℝ := Cstar * Real.exp 6 * (‖v‖ + 1) * (1 + (4 / c) ^ 2) * Real.exp (1 / (2 * c))
    have hK : 0 ≤ K := by positivity
    have hpt : ∀ w ∈ Bᶜ, ENNReal.ofReal (‖v - w‖ * barrierPsi Cstar R w) ≤
        ENNReal.ofReal (K * Real.exp (-‖w‖)) / ENNReal.ofReal ‖(0 : Vec3) - w‖ := by
      intro w hw
      have hwR : R < ‖w‖ := by
        have : ¬ ‖w‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
        linarith
      have hw1 : 1 < ‖w‖ := lt_of_le_of_lt hR hwR
      have hwpos : 0 < ‖w‖ := by linarith
      rw [zero_sub, norm_neg, ← ENNReal.ofReal_div_of_pos hwpos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hwpos]
      have hpsi : barrierPsi Cstar R w ≤ Cstar * Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2) := by
        unfold barrierPsi; rw [ite_eq_right (not_le_of_gt hwR)]
        have hangR1 : 1 ≤ angR R := one_le_angR R
        have h1 : angR R ^ (-12 : ℝ) ≤ 1 := by
          rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hangR1)
        have h2 : (‖w‖ / R) ^ (-3 : ℝ) ≤ 1 := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ ((one_le_div hRpos).mpr (le_of_lt hwR)))
        have hexp : Real.exp (-6 * (‖w‖ ^ 2 / R ^ 2 - 1)) = Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [c]; field_simp; ring
        rw [hexp]
        have h12 : angR R ^ (-12 : ℝ) * (‖w‖ / R) ^ (-3 : ℝ) ≤ 1 := by
          calc angR R ^ (-12 : ℝ) * (‖w‖ / R) ^ (-3 : ℝ)
              ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = 1 := one_mul 1
        have hmul1 : Cstar * angR R ^ (-12 : ℝ) * (‖w‖ / R) ^ (-3 : ℝ) ≤ Cstar := by
          rw [mul_assoc]; nlinarith
        calc Cstar * angR R ^ (-12 : ℝ) * (‖w‖ / R) ^ (-3 : ℝ) * (Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2))
            ≤ Cstar * (Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hmul1 (by positivity)
          _ = Cstar * Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2) := by ring
      have hvw : ‖v - w‖ * ‖w‖ ≤ (‖v‖ + 1) * ‖w‖ ^ 2 := by
        have htri : ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
        have h1 : ‖v‖ + ‖w‖ ≤ (‖v‖ + 1) * ‖w‖ := by nlinarith [norm_nonneg v]
        calc ‖v - w‖ * ‖w‖ ≤ (‖v‖ + ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right htri (le_of_lt hwpos)
          _ ≤ ((‖v‖ + 1) * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (le_of_lt hwpos)
          _ = (‖v‖ + 1) * ‖w‖ ^ 2 := by ring
      have hquad : ‖w‖ ^ 2 ≤ (4 / c) * Real.exp (c * ‖w‖ ^ 2 / 4) := by
        have h1 := Real.add_one_le_exp (c * ‖w‖ ^ 2 / 4)
        have : c * ‖w‖ ^ 2 / 4 ≤ Real.exp (c * ‖w‖ ^ 2 / 4) := by linarith
        calc ‖w‖ ^ 2 = (4 / c) * (c * ‖w‖ ^ 2 / 4) := by field_simp
          _ ≤ (4 / c) * Real.exp (c * ‖w‖ ^ 2 / 4) := mul_le_mul_of_nonneg_left this (by positivity)
      have h4le : ‖w‖ ^ 2 * Real.exp (-c * ‖w‖ ^ 2) ≤
          (1 + (4 / c) ^ 2) * Real.exp (1 / (2 * c)) * Real.exp (-‖w‖) := by
        have h4c : 4 / c ≤ 1 + (4 / c) ^ 2 := by nlinarith [sq_nonneg (4 / c - 1)]
        have hexp2 : Real.exp (c * ‖w‖ ^ 2 / 4) * Real.exp (-c * ‖w‖ ^ 2) ≤
            Real.exp (1 / (2 * c)) * Real.exp (-‖w‖) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ (c * ‖w‖ - 1) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
          have halg : (c * ‖w‖ - 1) ^ 2 / (2 * c) = (c / 2) * ‖w‖ ^ 2 - ‖w‖ + 1 / (2 * c) := by
            field_simp; ring
          have : 0 ≤ (c / 2) * ‖w‖ ^ 2 - ‖w‖ + 1 / (2 * c) := by linarith
          nlinarith [sq_nonneg ‖w‖]
        calc ‖w‖ ^ 2 * Real.exp (-c * ‖w‖ ^ 2)
            ≤ ((4 / c) * Real.exp (c * ‖w‖ ^ 2 / 4)) * Real.exp (-c * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
          _ = (4 / c) * (Real.exp (c * ‖w‖ ^ 2 / 4) * Real.exp (-c * ‖w‖ ^ 2)) := by ring
          _ ≤ (1 + (4 / c) ^ 2) * (Real.exp (1 / (2 * c)) * Real.exp (-‖w‖)) :=
              mul_le_mul h4c hexp2 (by positivity) (by positivity)
          _ = (1 + (4 / c) ^ 2) * Real.exp (1 / (2 * c)) * Real.exp (-‖w‖) := by ring
      calc ‖v - w‖ * barrierPsi Cstar R w * ‖w‖
          = (‖v - w‖ * ‖w‖) * barrierPsi Cstar R w := by ring
        _ ≤ ((‖v‖ + 1) * ‖w‖ ^ 2) * (Cstar * Real.exp 6 * Real.exp (-c * ‖w‖ ^ 2)) :=
            mul_le_mul hvw hpsi (barrierPsi_nonneg hCstar hRpos w) (by positivity)
        _ = Cstar * Real.exp 6 * (‖v‖ + 1) * (‖w‖ ^ 2 * Real.exp (-c * ‖w‖ ^ 2)) := by ring
        _ ≤ Cstar * Real.exp 6 * (‖v‖ + 1) *
              ((1 + (4 / c) ^ 2) * Real.exp (1 / (2 * c)) * Real.exp (-‖w‖)) :=
            mul_le_mul_of_nonneg_left h4le (by positivity)
        _ = K * Real.exp (-‖w‖) := by dsimp [K]; ring
    have hle2 : (∫⁻ w in Bᶜ, ENNReal.ofReal (‖v - w‖ * barrierPsi Cstar R w)) ≤
        ∫⁻ w : Vec3, ENNReal.ofReal (K * Real.exp (-‖w‖)) / ENNReal.ofReal ‖(0 : Vec3) - w‖ :=
      le_trans (setLIntegral_mono' hB.compl hpt) (setLIntegral_le_lintegral _ _)
    refine lt_of_le_of_lt hle2 ?_
    rw [lintegral_div_norm_eq_sphere_radial 0 _ (by fun_prop)]
    have hinner : ∀ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (K * Real.exp (-‖(0 : Vec3) + s • ω.1‖))) ≤
        ENNReal.ofReal (K * 4) := by
      intro ω
      have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
      calc (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (K * Real.exp (-‖(0 : Vec3) + s • ω.1‖)))
          ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (K * 2) * ENNReal.ofReal (Real.exp (-(1 / 2) * s)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
            have hs0 : 0 < s := hs
            rw [zero_add, norm_smul, Real.norm_of_nonneg (le_of_lt hs0), hω, mul_one,
              ← ENNReal.ofReal_mul (le_of_lt hs0), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hs_exp : s ≤ 2 * Real.exp (s / 2) := by
              have := Real.add_one_le_exp (s / 2); linarith
            have hexp_split : Real.exp (-s) = Real.exp (-(s / 2)) * Real.exp (-(1 / 2) * s) := by
              rw [← Real.exp_add]; congr 1; ring
            have h1 : s * Real.exp (-s) ≤ 2 * Real.exp (-(1 / 2) * s) := by
              rw [hexp_split]
              calc s * (Real.exp (-(s / 2)) * Real.exp (-(1 / 2) * s))
                  ≤ (2 * Real.exp (s / 2)) * (Real.exp (-(s / 2)) * Real.exp (-(1 / 2) * s)) := by
                    gcongr
                _ = 2 * (Real.exp (s / 2) * Real.exp (-(s / 2))) * Real.exp (-(1 / 2) * s) := by ring
                _ = 2 * Real.exp (-(1 / 2) * s) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            calc s * (K * Real.exp (-s)) = K * (s * Real.exp (-s)) := by ring
              _ ≤ K * (2 * Real.exp (-(1 / 2) * s)) := mul_le_mul_of_nonneg_left h1 hK
              _ = K * 2 * Real.exp (-(1 / 2) * s) := by ring
        _ = ENNReal.ofReal (K * 2) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 / 2) * s)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (K * 4) := by
            rw [lintegral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine lt_of_le_of_lt (lintegral_mono hinner) ?_
    rw [lintegral_const, sphereArea_univ_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Carleman integrand restricted to `‖b‖ ≤ ‖a‖` and a predicate `P` on `b`. -/
noncomputable def barrierRegInt (h : Vec3 → ℝ) (v : Vec3) (P : Vec3 → Prop) [DecidablePred P]
    (ω : Sphere2) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
    if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ P (v + r • orthoDir ω θ)
    then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0

/-- **Region 1 bound (`‖b‖ ≤ κ R`)** for `lem:barrier`. -/
lemma lem_barrier_region1
    {κ Cstar R : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 1 / 4)
    (hκ_bound : 4 * (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ *
      (1 - κ) ^ (-2 : ℝ) ≤ 1 / 2)
    (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R)
    {h : Vec3 → ℝ} (hh : Measurable h) (hh0 : ∀ w, 0 ≤ h w) (hh_le : ∀ w, h w ≤ barrierPsi Cstar R w)
    {v : Vec3} (hv : R ≤ ‖v‖) :
    ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * barrierPsi Cstar R v) * nuENN h v := by
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R ^ 2 := by positivity
  have hvpos : 0 < ‖v‖ := by linarith
  have hpsi_nonneg : 0 ≤ barrierPsi Cstar R v := barrierPsi_nonneg hCstar hRpos v
  set A1 : ℝ := (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ * R ^ 2 * barrierPsi Cstar R v
  have hJκ_en : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)))) =
      ENNReal.ofReal (barrierJ κ * R ^ 2) := by
    have himg : (fun u : ℝ => R * u) '' Ioi (0 : ℝ) = Ioi 0 := by
      ext s; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ => by subst h; positivity, fun hs => ⟨s / R, by positivity, mul_div_cancel₀ s (ne_of_gt hRpos)⟩⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun u _ => by simpa using ((hasDerivAt_id' u).const_mul R).hasDerivWithinAt)
      (mul_right_injective₀ (ne_of_gt hRpos)).injOn]
    have hrw : ∀ u ∈ Ioi (0 : ℝ),
        ENNReal.ofReal |R| * ENNReal.ofReal ((R * u) * Real.exp (-6 * ((R * u) / R) ^ 2 + 12 * κ * ((R * u) / R))) =
        ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (u * Real.exp (-6 * u ^ 2 + 12 * κ * u)) := by
      intro u hu
      have hu0 : 0 < u := hu
      rw [abs_of_pos hRpos, mul_div_cancel_left₀ _ (ne_of_gt hRpos),
        ← ENNReal.ofReal_mul (le_of_lt hRpos), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hrw, lintegral_const_mul _ (by fun_prop)]
    have hJ_int : IntegrableOn (fun u : ℝ => u * Real.exp (-6 * u ^ 2 + 12 * κ * u)) (Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2))) (Ioi 0) volume := by
        refine ⟨(by fun_prop : Continuous fun u : ℝ => Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have : 0 < u := hu; positivity)]
        have hrw2 : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2))) =
            ENNReal.ofReal (Real.exp (3 / 4)) * ENNReal.ofReal (u * Real.exp (-3 * u ^ 2)) :=
          fun u _ => ENNReal.ofReal_mul (Real.exp_pos _).le
        rw [setLIntegral_congr_fun measurableSet_Ioi hrw2, lintegral_const_mul _ (by fun_prop),
          lintegral_mul_exp_neg_mul_sq_Ioi (by norm_num : (0 : ℝ) < 3)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_le : -6 * u ^ 2 + 12 * κ * u ≤ 3 / 4 + -3 * u ^ 2 := by
        have h1 : 12 * κ * u ≤ 3 * u := by nlinarith [hκ4]
        nlinarith [sq_nonneg (u - 1 / 2)]
      calc u * Real.exp (-6 * u ^ 2 + 12 * κ * u)
          ≤ u * Real.exp (3 / 4 + -3 * u ^ 2) := by gcongr
        _ = Real.exp (3 / 4) * (u * Real.exp (-3 * u ^ 2)) := by rw [Real.exp_add]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hJ_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; have : 0 < u := hu; positivity)]
    change ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (barrierJ κ) = _
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hreg1_pt : ∀ (ω : Sphere2) (θ : ℝ),
      barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ ≤ ENNReal.ofReal A1 *
        (∫⁻ r in Ioi (0 : ℝ),
          if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
    intro ω θ
    have hpt_sr : ∀ s ∈ Ioi (0 : ℝ), ∀ r ∈ Ioi (0 : ℝ),
        (if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ κ * R
          then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) ≤
        (ENNReal.ofReal ((1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierPsi Cstar R v) *
          ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)))) *
        (if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
      intro s hs r hr
      have hs0 : 0 < s := hs
      have hr0 : 0 < r := hr
      split_ifs with h1 h2
      · obtain ⟨_, hbκ⟩ := h1
        have hpyth := carleman_pythagoras v ω θ s r
        have ha_sq_ge : (1 - κ ^ 2) * ‖v‖ ^ 2 ≤ ‖v + s • ω.1‖ ^ 2 := by
          have hb2 : ‖v + r • orthoDir ω θ‖ ^ 2 ≤ κ ^ 2 * ‖v‖ ^ 2 := by
            have : ‖v + r • orthoDir ω θ‖ ≤ κ * ‖v‖ := le_trans hbκ (by nlinarith)
            nlinarith [norm_nonneg (v + r • orthoDir ω θ)]
          nlinarith [hpyth.1, sq_nonneg ‖v + s • ω.1 + r • orthoDir ω θ‖]
        have ha_half : ‖v‖ ^ 2 / 2 ≤ ‖v + s • ω.1‖ ^ 2 := by
          have hk2 : (1 / 2 : ℝ) ≤ 1 - κ ^ 2 := by nlinarith [hκ0, hκ4]
          nlinarith [ha_sq_ge, hk2, sq_nonneg ‖v‖]
        have hratio := barrierPsi_ratio Cstar R hCstar hR v hv ω s ha_half
        have hβ_le : |inner ℝ v ω.1| ≤ κ * R := by
          rw [← hpyth.2.2]
          have hcs := abs_real_inner_le_norm (v + r • orthoDir ω θ) ω.1
          have hω1 : ‖ω.1‖ = 1 := by simp [Sphere2]
          rw [hω1, mul_one] at hcs
          exact le_trans hcs hbκ
        have h1mk : 0 < 1 - κ ^ 2 := by nlinarith [hκ4]
        have ha_pos : 0 < ‖v + s • ω.1‖ := by
          have : 0 < ‖v + s • ω.1‖ ^ 2 := by nlinarith
          exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0, zero_pow two_ne_zero] at this; linarith)
        have hcub : (‖v‖ / ‖v + s • ω.1‖) ^ 3 ≤ (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) := by
          have hsq : (‖v‖ / ‖v + s • ω.1‖) ^ 2 ≤ (1 - κ ^ 2)⁻¹ := by
            rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h1mk]
            linarith
          have hrp := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hL : ((‖v‖ / ‖v + s • ω.1‖) ^ 2) ^ ((3 : ℝ) / 2) = (‖v‖ / ‖v + s • ω.1‖) ^ 3 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
          have hR' : ((1 - κ ^ 2)⁻¹) ^ ((3 : ℝ) / 2) = (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) := by
            rw [Real.inv_rpow (le_of_lt h1mk), ← Real.rpow_neg (le_of_lt h1mk)]; ring_nf
          linarith
        have hz_le : max (1 - ‖v + s • ω.1‖ ^ 2 / R ^ 2) 0 ≤ κ ^ 2 := by
          refine le_trans hratio.2.2.1 ?_
          rw [div_le_iff₀ hR2pos]
          have : (inner ℝ v ω.1) ^ 2 ≤ (κ * R) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ v ω.1)]
          nlinarith
        have hexp_z : Real.exp (6 * max (1 - ‖v + s • ω.1‖ ^ 2 / R ^ 2) 0 ^ 2) ≤ Real.exp (6 * κ ^ 4) := by
          apply Real.exp_le_exp.mpr
          have hz0 := hratio.1
          have : max (1 - ‖v + s • ω.1‖ ^ 2 / R ^ 2) 0 ^ 2 ≤ (κ ^ 2) ^ 2 := by nlinarith
          nlinarith
        have hexp_s : Real.exp (-6 * (s ^ 2 + 2 * s * inner ℝ v ω.1) / R ^ 2) ≤
            Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)) := by
          apply Real.exp_le_exp.mpr
          have h1' : -(κ * R) ≤ inner ℝ v ω.1 := (abs_le.mp hβ_le).1
          have h2' : -12 * s * inner ℝ v ω.1 ≤ 12 * s * (κ * R) := by nlinarith
          have h3' : -6 * (s ^ 2 + 2 * s * inner ℝ v ω.1) / R ^ 2 =
              -6 * (s / R) ^ 2 + (-12 * s * inner ℝ v ω.1) / R ^ 2 := by field_simp; ring
          have h4' : 12 * κ * (s / R) = (12 * s * (κ * R)) / R ^ 2 := by field_simp
          rw [h3', h4']; gcongr
        have hha : h (v + s • ω.1) ≤
            (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) *
              Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)) * barrierPsi Cstar R v := by
          refine le_trans (hh_le _) (le_trans hratio.2.2.2 ?_)
          gcongr
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod := mul_le_mul_of_nonneg_left hha (le_of_lt hs0)
        have hprod2 := mul_le_mul_of_nonneg_right hprod (mul_nonneg (le_of_lt hr0) (hh0 (v + r • orthoDir ω θ)))
        linarith [show (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierPsi Cstar R v *
            (s * Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R))) * (r * h (v + r • orthoDir ω θ)) =
          s * ((1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) *
            Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)) * barrierPsi Cstar R v) *
            (r * h (v + r • orthoDir ω θ)) by ring]
      · exact absurd h1.2 h2
      · simp
      · simp
    have h1mk : 0 < 1 - κ ^ 2 := by nlinarith [hκ4]
    calc barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ
        ≤ ∫⁻ s in Ioi (0 : ℝ),
            (ENNReal.ofReal ((1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierPsi Cstar R v) *
              ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * κ * (s / R)))) *
            (∫⁻ r in Ioi (0 : ℝ),
              if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
          unfold barrierRegInt
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          exact setLIntegral_mono' measurableSet_Ioi fun r hr => hpt_sr s hs r hr
      _ = ENNReal.ofReal A1 *
            (∫⁻ r in Ioi (0 : ℝ),
              if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
            hJκ_en, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [A1]; ring
  have hreg1_swap :
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (∫⁻ r in Ioi (0 : ℝ),
          if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0)) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ b : Vec3, (if ‖b‖ ≤ κ * R then ENNReal.ofReal (h b) else 0) / ENNReal.ofReal ‖v - b‖ := by
    let G : Vec3 → Vec3 → ℝ≥0∞ := fun _ e =>
      ∫⁻ r in Ioi (0 : ℝ), if ‖v + r • e‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • e)) else 0
    have hG_meas : Measurable (Function.uncurry G) := by
      refine Measurable.lintegral_prod_right ?_
      have hb : Measurable (fun q : (Vec3 × Vec3) × ℝ => v + q.2 • q.1.2) :=
        measurable_const.add (measurable_snd.smul (measurable_snd.comp measurable_fst))
      exact Measurable.ite (measurableSet_le hb.norm measurable_const)
        ((measurable_snd.mul (hh.comp hb)).ennreal_ofReal) measurable_const
    change (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G ω.1 (orthoDir ω θ)) ∂sphereArea) = _
    rw [sphere_ortho_swap G hG_meas]
    have hθ_const : ∀ ω : Sphere2,
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G (orthoDir ω θ) ω.1) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (if ‖v + r • ω.1‖ ≤ κ * R then ENNReal.ofReal (h (v + r • ω.1)) else 0) := by
      intro ω
      have hG0 : ∀ θ : ℝ, G (orthoDir ω θ) ω.1 =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (if ‖v + r • ω.1‖ ≤ κ * R then ENNReal.ofReal (h (v + r • ω.1)) else 0) := by
        intro θ; dsimp only [G]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        split_ifs
        · rw [ENNReal.ofReal_mul (le_of_lt hr)]
        · simp
      simp_rw [hG0]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    simp_rw [hθ_const]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_div_norm_eq_sphere_radial v _
        (Measurable.ite (measurableSet_le measurable_norm measurable_const) hh.ennreal_ofReal measurable_const)]
  have hreg1_ball :
      (∫⁻ b : Vec3, (if ‖b‖ ≤ κ * R then ENNReal.ofReal (h b) else 0) / ENNReal.ofReal ‖v - b‖) ≤
      ENNReal.ofReal ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ)) * nuENN h v := by
    unfold nuENN
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun b => ?_
    split_ifs with hb
    · have hvb : (1 - κ) * R ≤ ‖v - b‖ := by
        have h1 : ‖v‖ - ‖b‖ ≤ ‖v - b‖ := norm_sub_norm_le v b
        nlinarith
      have hvb_pos : 0 < ‖v - b‖ := by nlinarith [hκ4]
      have h1mk' : 0 < 1 - κ := by linarith
      rw [← ENNReal.ofReal_div_of_pos hvb_pos, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : 1 / ‖v - b‖ ≤ (1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ) * ‖v - b‖ := by
        rw [div_le_iff₀ hvb_pos]
        have hpow1 : (1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ) = ((1 - κ) * R) ^ (-2 : ℝ) := by
          rw [Real.mul_rpow (by linarith) (le_of_lt hRpos)]
        have hpow2 : ((1 - κ) * R) ^ (-2 : ℝ) = (((1 - κ) * R) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by nlinarith [hκ4]),
            Real.rpow_natCast]
        rw [hpow1, hpow2, mul_assoc, inv_mul_eq_div, one_le_div (by positivity)]
        have hpos_kr : 0 ≤ (1 - κ) * R := mul_nonneg (le_of_lt h1mk') (le_of_lt hRpos)
        nlinarith [hvb, hpos_kr]
      calc h b / ‖v - b‖ = (1 / ‖v - b‖) * h b := by ring
        _ ≤ ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ) * ‖v - b‖) * h b :=
            mul_le_mul_of_nonneg_right hinv (hh0 b)
        _ = (1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ) * (‖v - b‖ * h b) := by ring
    · simp
  have hA1_nonneg : 0 ≤ A1 := by
    have hJnn : 0 ≤ barrierJ κ :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => by have : 0 < u := hu; positivity
    have h1mk : 0 < 1 - κ ^ 2 := by nlinarith [hκ4]
    dsimp [A1]; positivity
  calc ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
        (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea))
      ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
          (ENNReal.ofReal A1 * (ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ)) * nuENN h v)))) := by
        gcongr
        calc (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea)
            ≤ ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal A1 *
                  (∫⁻ r in Ioi (0 : ℝ),
                    if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0)) ∂sphereArea :=
              lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioc fun θ _ => hreg1_pt ω θ
          _ = ENNReal.ofReal A1 *
                (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                  (∫⁻ r in Ioi (0 : ℝ),
                    if ‖v + r • orthoDir ω θ‖ ≤ κ * R then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0)) ∂sphereArea) := by
              simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal A1 * (ENNReal.ofReal (2 * Real.pi) *
                ∫⁻ b : Vec3, (if ‖b‖ ≤ κ * R then ENNReal.ofReal (h b) else 0) / ENNReal.ofReal ‖v - b‖) := by
              rw [hreg1_swap]
          _ ≤ ENNReal.ofReal A1 * (ENNReal.ofReal (2 * Real.pi) *
                (ENNReal.ofReal ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ)) * nuENN h v)) := by
              gcongr
    _ = ENNReal.ofReal ((1 / Real.pi) * 2 * A1 * (2 * Real.pi) * ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ))) *
          nuENN h v := by
        simp only [← mul_assoc]
        have h1 : 0 ≤ (1 / Real.pi) * 2 := by positivity
        have h2 : 0 ≤ (1 / Real.pi) * 2 * A1 := mul_nonneg h1 hA1_nonneg
        have h3 : 0 ≤ (1 / Real.pi) * 2 * A1 * (2 * Real.pi) := mul_nonneg h2 (by positivity)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1,
          ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h3]
        congr 2; ring
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * barrierPsi Cstar R v) * nuENN h v := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hRcancel : R ^ 2 * R ^ (-2 : ℝ) = 1 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hRpos),
            Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
        have hcoeff : (1 / Real.pi) * 2 * A1 * (2 * Real.pi) * ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ)) =
            (4 * (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ * (1 - κ) ^ (-2 : ℝ)) *
              barrierPsi Cstar R v := by
          dsimp only [A1]
          have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          calc (1 / Real.pi) * 2 * ((1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) *
                  barrierJ κ * R ^ 2 * barrierPsi Cstar R v) * (2 * Real.pi) *
                  ((1 - κ) ^ (-2 : ℝ) * R ^ (-2 : ℝ))
              = (4 * (1 - κ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (6 * κ ^ 4) * barrierJ κ * (1 - κ) ^ (-2 : ℝ)) *
                  (R ^ 2 * R ^ (-2 : ℝ)) * barrierPsi Cstar R v := by field_simp; ring
            _ = _ := by rw [hRcancel, mul_one]
        rw [hcoeff]; exact mul_le_mul_of_nonneg_right hκ_bound hpsi_nonneg

/-- **Region 2 bound (`κ R < ‖b‖ ≤ R`)** for `lem:barrier`. -/
lemma lem_barrier_region2
    {κ Cstar R : ℝ} (hκ0 : 0 < κ) (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R)
    {h : Vec3 → ℝ} (hh : Measurable h) (hh0 : ∀ w, 0 ≤ h w) (hh_le : ∀ w, h w ≤ barrierPsi Cstar R w)
    {v : Vec3} (hv : R ≤ ‖v‖) :
    let Creg2 : ℝ := 4 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (27 / 2) / 6 * (2 * Real.pi * κ ^ (-12 : ℝ))
    ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea)) ≤
      ENNReal.ofReal (Creg2 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
  intro Creg2
  have hRpos : 0 < R := by linarith
  have hvpos : 0 < ‖v‖ := by linarith
  have hpsi_nonneg : 0 ≤ barrierPsi Cstar R v := barrierPsi_nonneg hCstar hRpos v
  set A2 : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (27 / 2) / 6 * R ^ 2 * barrierPsi Cstar R v
  have hA2_nn : 0 ≤ A2 := by positivity
  have hs2_en : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)))) ≤
      ENNReal.ofReal (Real.exp 12 / 6 * R ^ 2) := by
    have himg : (fun u : ℝ => R * u) '' Ioi (0 : ℝ) = Ioi 0 := by
      ext s; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ => by subst h; positivity, fun hs => ⟨s / R, by positivity, mul_div_cancel₀ s (ne_of_gt hRpos)⟩⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun u _ => by simpa using ((hasDerivAt_id' u).const_mul R).hasDerivWithinAt)
      (mul_right_injective₀ (ne_of_gt hRpos)).injOn]
    calc (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal |R| *
          ENNReal.ofReal ((R * u) * Real.exp (-6 * ((R * u) / R) ^ 2 + 12 * ((R * u) / R))))
        ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp 12 * R ^ 2) *
            ENNReal.ofReal (u * Real.exp (-3 * u ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          have hu0 : 0 < u := hu
          rw [abs_of_pos hRpos, mul_div_cancel_left₀ _ (ne_of_gt hRpos),
            ← ENNReal.ofReal_mul (le_of_lt hRpos), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : Real.exp (-6 * u ^ 2 + 12 * u) ≤ Real.exp 12 * Real.exp (-3 * u ^ 2) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (u - 2)]
          calc R * (R * u * Real.exp (-6 * u ^ 2 + 12 * u))
              = R ^ 2 * u * Real.exp (-6 * u ^ 2 + 12 * u) := by ring
            _ ≤ R ^ 2 * u * (Real.exp 12 * Real.exp (-3 * u ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = Real.exp 12 * R ^ 2 * (u * Real.exp (-3 * u ^ 2)) := by ring
      _ = ENNReal.ofReal (Real.exp 12 * R ^ 2) * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-3 * u ^ 2)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (Real.exp 12 / 6 * R ^ 2) := by
          rw [lintegral_mul_exp_neg_mul_sq_Ioi (by norm_num : (0 : ℝ) < 3),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hreg2_pt : ∀ (ω : Sphere2) (θ : ℝ),
      barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ ≤ ENNReal.ofReal A2 *
        (∫⁻ r in Ioi (0 : ℝ),
          if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
          then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
    intro ω θ
    have hpt_sr : ∀ s ∈ Ioi (0 : ℝ), ∀ r ∈ Ioi (0 : ℝ),
        (if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧
            κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
          then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v) *
          ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)))) *
        (if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
          then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
      intro s hs r hr
      have hs0 : 0 < s := hs
      have hr0 : 0 < r := hr
      split_ifs with h1 h2
      · obtain ⟨hba, _, hbR⟩ := h1
        have hpyth := carleman_pythagoras v ω θ s r
        have ha_half : ‖v‖ ^ 2 / 2 ≤ ‖v + s • ω.1‖ ^ 2 := by
          nlinarith [hpyth.1, sq_nonneg ‖v + s • ω.1 + r • orthoDir ω θ‖,
            norm_nonneg (v + r • orthoDir ω θ), norm_nonneg (v + s • ω.1)]
        have hratio := barrierPsi_ratio Cstar R hCstar hR v hv ω s ha_half
        have hβ_le : |inner ℝ v ω.1| ≤ R := by
          rw [← hpyth.2.2]
          have hcs := abs_real_inner_le_norm (v + r • orthoDir ω θ) ω.1
          have hω1 : ‖ω.1‖ = 1 := by simp [Sphere2]
          rw [hω1, mul_one] at hcs; exact le_trans hcs hbR
        have ha_pos : 0 < ‖v + s • ω.1‖ := by
          have : 0 < ‖v + s • ω.1‖ ^ 2 := by nlinarith
          exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0, zero_pow two_ne_zero] at this; linarith)
        have hcub : (‖v‖ / ‖v + s • ω.1‖) ^ 3 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
          have hsq : (‖v‖ / ‖v + s • ω.1‖) ^ 2 ≤ 2 := by
            rw [div_pow, div_le_iff₀ (by positivity)]; linarith
          have hrp := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hL : ((‖v‖ / ‖v + s • ω.1‖) ^ 2) ^ ((3 : ℝ) / 2) = (‖v‖ / ‖v + s • ω.1‖) ^ 3 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
          linarith
        have hexp_z : Real.exp (6 * max (1 - ‖v + s • ω.1‖ ^ 2 / R ^ 2) 0 ^ 2) ≤ Real.exp (3 / 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hratio.1, hratio.2.1]
        have hexp_s : Real.exp (-6 * (s ^ 2 + 2 * s * inner ℝ v ω.1) / R ^ 2) ≤
            Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)) := by
          apply Real.exp_le_exp.mpr
          have h1' : -R ≤ inner ℝ v ω.1 := (abs_le.mp hβ_le).1
          have h2' : -12 * s * inner ℝ v ω.1 ≤ 12 * s * R := by nlinarith
          have h3' : -6 * (s ^ 2 + 2 * s * inner ℝ v ω.1) / R ^ 2 =
              -6 * (s / R) ^ 2 + (-12 * s * inner ℝ v ω.1) / R ^ 2 := by field_simp; ring
          have h4' : 12 * (s / R) = (12 * s * R) / R ^ 2 := by field_simp
          rw [h3', h4']; gcongr
        have hha : h (v + s • ω.1) ≤
            (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) *
              Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)) * barrierPsi Cstar R v := by
          refine le_trans (hh_le _) (le_trans hratio.2.2.2 ?_)
          gcongr
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod := mul_le_mul_of_nonneg_left hha (le_of_lt hs0)
        have hprod2 := mul_le_mul_of_nonneg_right hprod (mul_nonneg (le_of_lt hr0) (hh0 (v + r • orthoDir ω θ)))
        linarith [show (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v *
            (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R))) * (r * h (v + r • orthoDir ω θ)) =
          s * ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) *
            Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)) * barrierPsi Cstar R v) *
            (r * h (v + r • orthoDir ω θ)) by ring]
      · exact absurd h1.2 h2
      · simp
      · simp
    calc barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ
        ≤ ∫⁻ s in Ioi (0 : ℝ),
            (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v) *
              ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R)))) *
            (∫⁻ r in Ioi (0 : ℝ),
              if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
              then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
          unfold barrierRegInt
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          exact setLIntegral_mono' measurableSet_Ioi fun r hr => hpt_sr s hs r hr
      _ = (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v) *
            (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R))))) *
          (∫⁻ r in Ioi (0 : ℝ),
            if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
            then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal A2 *
            (∫⁻ r in Ioi (0 : ℝ),
              if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
              then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0) := by
          gcongr
          calc ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v) *
                (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s / R) ^ 2 + 12 * (s / R))))
              ≤ ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v) *
                  ENNReal.ofReal (Real.exp 12 / 6 * R ^ 2) := by gcongr
            _ = ENNReal.ofReal A2 := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; dsimp only [A2]
                have hexp : Real.exp (3 / 2) * Real.exp 12 = Real.exp (27 / 2) := by
                  rw [← Real.exp_add]; norm_num
                calc (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (3 / 2) * barrierPsi Cstar R v * (Real.exp 12 / 6 * R ^ 2)
                    = (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.exp (3 / 2) * Real.exp 12) / 6 * R ^ 2 * barrierPsi Cstar R v := by ring
                  _ = _ := by rw [hexp]
  have hreg2_swap :
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (∫⁻ r in Ioi (0 : ℝ),
          if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
          then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0)) ∂sphereArea) ≤
      ENNReal.ofReal (2 * Real.pi) *
        (ENNReal.ofReal (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) * ENNReal.ofReal (2 * Real.pi * R ^ 2)) := by
    let G2 : Vec3 → Vec3 → ℝ≥0∞ := fun _ e =>
      ∫⁻ r in Ioi (0 : ℝ),
        if κ * R < ‖v + r • e‖ ∧ ‖v + r • e‖ ≤ R then ENNReal.ofReal (r * h (v + r • e)) else 0
    have hG2_meas : Measurable (Function.uncurry G2) := by
      refine Measurable.lintegral_prod_right ?_
      have hb : Measurable (fun q : (Vec3 × Vec3) × ℝ => v + q.2 • q.1.2) :=
        measurable_const.add (measurable_snd.smul (measurable_snd.comp measurable_fst))
      exact Measurable.ite
        ((measurableSet_lt measurable_const hb.norm).inter (measurableSet_le hb.norm measurable_const))
        ((measurable_snd.mul (hh.comp hb)).ennreal_ofReal) measurable_const
    change (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G2 ω.1 (orthoDir ω θ)) ∂sphereArea) ≤ _
    rw [sphere_ortho_swap G2 hG2_meas]
    have hθ2 : ∀ ω : Sphere2,
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G2 (orthoDir ω θ) ω.1) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (if κ * R < ‖v + r • ω.1‖ ∧ ‖v + r • ω.1‖ ≤ R then ENNReal.ofReal (h (v + r • ω.1)) else 0) := by
      intro ω
      have hG0 : ∀ θ : ℝ, G2 (orthoDir ω θ) ω.1 =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (if κ * R < ‖v + r • ω.1‖ ∧ ‖v + r • ω.1‖ ≤ R then ENNReal.ofReal (h (v + r • ω.1)) else 0) := by
        intro θ; dsimp only [G2]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        split_ifs
        · rw [ENNReal.ofReal_mul (le_of_lt hr)]
        · simp
      simp_rw [hG0]; rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    simp_rw [hθ2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_div_norm_eq_sphere_radial v
        (fun b => if κ * R < ‖b‖ ∧ ‖b‖ ≤ R then ENNReal.ofReal (h b) else 0)
        (Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
          (measurableSet_le measurable_norm measurable_const)) hh.ennreal_ofReal measurable_const)]
    gcongr
    have hball : (∫⁻ b : Vec3, (if κ * R < ‖b‖ ∧ ‖b‖ ≤ R then ENNReal.ofReal (h b) else 0) / ENNReal.ofReal ‖v - b‖) ≤
        ENNReal.ofReal (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) *
          ∫⁻ b in Metric.closedBall (0 : Vec3) R, (ENNReal.ofReal ‖v - b‖)⁻¹ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun b => ?_
      split_ifs with hb
      · have hmem : b ∈ Metric.closedBall (0 : Vec3) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hb.2
        rw [Set.indicator_of_mem hmem, div_eq_mul_inv]
        gcongr
        have hpsi_b : h b ≤ Cstar * ang b ^ (-12 : ℝ) := by
          refine le_trans (hh_le b) ?_; unfold barrierPsi; rw [ite_eq_left hb.2]
        refine le_trans hpsi_b ?_
        have hang_ge : κ * R ≤ ang b := by
          have h1 : ‖b‖ ≤ ang b := by
            have := ang_sq b; nlinarith [norm_nonneg b, ang_pos b]
          linarith [hb.1]
        have hpow : ang b ^ (-12 : ℝ) ≤ (κ * R) ^ (-12 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hang_ge (by norm_num)
        rw [Real.mul_rpow (le_of_lt hκ0) (le_of_lt hRpos)] at hpow
        have : Cstar * ang b ^ (-12 : ℝ) ≤ Cstar * (κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hCstar
        linarith
      · simp
    calc (∫⁻ b : Vec3, (if κ * R < ‖b‖ ∧ ‖b‖ ≤ R then ENNReal.ofReal (h b) else 0) / ENNReal.ofReal ‖v - b‖)
        ≤ ENNReal.ofReal (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) *
            ∫⁻ b in Metric.closedBall (0 : Vec3) R, (ENNReal.ofReal ‖v - b‖)⁻¹ := hball
      _ ≤ ENNReal.ofReal (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) * ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
          gcongr; exact lintegral_ball_inv_norm_le v (le_of_lt hRpos)
  calc ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
        (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea))
      ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
          (ENNReal.ofReal A2 * (ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) * ENNReal.ofReal (2 * Real.pi * R ^ 2))))) := by
        gcongr
        calc (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea)
            ≤ ENNReal.ofReal A2 *
                (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                  (∫⁻ r in Ioi (0 : ℝ),
                    if κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
                    then ENNReal.ofReal (r * h (v + r • orthoDir ω θ)) else 0)) ∂sphereArea) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun ω => ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact setLIntegral_mono' measurableSet_Ioc fun θ _ => hreg2_pt ω θ
          _ ≤ _ := by gcongr
    _ ≤ ENNReal.ofReal (Creg2 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hRpow : R ^ 2 * R ^ (-12 : ℝ) * R ^ 2 = R ^ (-8 : ℝ) := by
          rw [show R ^ 2 = R ^ (2 : ℝ) by norm_num, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
          norm_num
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        apply le_of_eq
        dsimp only [A2, Creg2]
        calc 1 / Real.pi * 2 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (27 / 2) / 6 * R ^ 2 * barrierPsi Cstar R v) *
                (2 * Real.pi) * (Cstar * κ ^ (-12 : ℝ) * R ^ (-12 : ℝ)) * (2 * Real.pi * R ^ 2)
            = (4 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (27 / 2) / 6 * (2 * Real.pi * κ ^ (-12 : ℝ))) *
                Cstar * (R ^ 2 * R ^ (-12 : ℝ) * R ^ 2) * barrierPsi Cstar R v := by field_simp; ring
          _ = _ := by rw [hRpow]

/-- **Region 3 bound (`R < ‖b‖`)** for `lem:barrier`. -/
lemma lem_barrier_region3
    {Cstar R : ℝ} (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R)
    {h : Vec3 → ℝ} (hh0 : ∀ w, 0 ≤ h w) (hh_le : ∀ w, h w ≤ barrierPsi Cstar R w)
    {v : Vec3} (hv : R ≤ ‖v‖) :
    let Creg3 : ℝ := 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) * (Real.exp 6 / 6) * (16 * Real.pi)
    ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea)) ≤
      ENNReal.ofReal (Creg3 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
  intro Creg3
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R ^ 2 := by positivity
  have hvpos : 0 < ‖v‖ := by linarith
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hvpos)
  have hpsi_nonneg : 0 ≤ barrierPsi Cstar R v := barrierPsi_nonneg hCstar hRpos v
  have hω_bound : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) *
        (Real.exp 6 / 6) * Real.pi * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) *
      ENNReal.ofReal ((1 + |inner ℝ v ω.1| / R) * (max 1 (|inner ℝ v ω.1| / R)) ^ (-3 : ℝ)) := by
    intro ω
    set β := inner ℝ v ω.1
    set ζ := |β| / R
    have hζ0 : 0 ≤ ζ := by positivity
    have hs3 : (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2))) ≤
        ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ)) := by
      have himg : (fun u : ℝ => R * u) '' Ioi (0 : ℝ) = Ioi 0 := by
        ext s; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, h⟩ => by subst h; positivity, fun hs => ⟨s / R, by positivity, mul_div_cancel₀ s (ne_of_gt hRpos)⟩⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun u _ => by simpa using ((hasDerivAt_id' u).const_mul R).hasDerivWithinAt)
        (mul_right_injective₀ (ne_of_gt hRpos)).injOn]
      calc (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal |R| *
            ENNReal.ofReal ((R * u) * Real.exp (-6 * ((R * u) ^ 2 + 2 * (R * u) * β) / R ^ 2)))
          ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2)) *
              ENNReal.ofReal (u * Real.exp (-6 * (u - ζ) ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
            have hu0 : 0 < u := hu
            rw [abs_of_pos hRpos, ← ENNReal.ofReal_mul (le_of_lt hRpos),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp : Real.exp (-6 * ((R * u) ^ 2 + 2 * (R * u) * β) / R ^ 2) ≤
                Real.exp (6 * β ^ 2 / R ^ 2) * Real.exp (-6 * (u - ζ) ^ 2) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have hβζ : -β / R ≤ ζ := by
                dsimp [ζ]; exact div_le_div_of_nonneg_right (neg_le_abs β) (le_of_lt hRpos)
              have h1 : -6 * ((R * u) ^ 2 + 2 * (R * u) * β) / R ^ 2 = -6 * u ^ 2 + 12 * u * (-β / R) := by
                field_simp; ring
              have h2 : 6 * β ^ 2 / R ^ 2 + -6 * (u - ζ) ^ 2 = -6 * u ^ 2 + 12 * u * ζ := by
                dsimp [ζ]; rw [sub_sq, div_pow, sq_abs]; field_simp; ring
              rw [h1, h2]; nlinarith
            calc R * (R * u * Real.exp (-6 * ((R * u) ^ 2 + 2 * (R * u) * β) / R ^ 2))
                = R ^ 2 * u * Real.exp (-6 * ((R * u) ^ 2 + 2 * (R * u) * β) / R ^ 2) := by ring
              _ ≤ R ^ 2 * u * (Real.exp (6 * β ^ 2 / R ^ 2) * Real.exp (-6 * (u - ζ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
              _ = R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (u * Real.exp (-6 * (u - ζ) ^ 2)) := by ring
        _ = ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2)) *
              ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-6 * (u - ζ) ^ 2)) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2)) *
              ENNReal.ofReal (1 / 6 + 2 * Real.exp 1 * ζ) := by
            gcongr; exact lintegral_shifted_gaussian_le hζ0
        _ ≤ ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hlin : 1 / 6 + 2 * Real.exp 1 * ζ ≤ (1 / 6 + 2 * Real.exp 1) * (1 + ζ) := by
              nlinarith [Real.exp_pos 1]
            have := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2))
            linarith
    have hreg3_θ : ∀ θ : ℝ,
        barrierRegInt h v (fun b => R < ‖b‖) ω θ ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v *
            (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ))) *
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
             then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) := by
      intro θ
      have hpt_sr : ∀ s ∈ Ioi (0 : ℝ), ∀ r ∈ Ioi (0 : ℝ),
          (if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ R < ‖v + r • orthoDir ω θ‖
            then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) ≤
          (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v) *
            ENNReal.ofReal (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2))) *
          (ENNReal.ofReal r *
            (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
             then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) := by
        intro s hs r hr
        have hs0 : 0 < s := hs
        have hr0 : 0 < r := hr
        split_ifs with h1 h2
        · obtain ⟨hba, hbR⟩ := h1
          have hpyth := carleman_pythagoras v ω θ s r
          have ha_half : ‖v‖ ^ 2 / 2 ≤ ‖v + s • ω.1‖ ^ 2 := by
            nlinarith [hpyth.1, sq_nonneg ‖v + s • ω.1 + r • orthoDir ω θ‖,
              norm_nonneg (v + r • orthoDir ω θ), norm_nonneg (v + s • ω.1)]
          have hratio := barrierPsi_ratio Cstar R hCstar hR v hv ω s ha_half
          have haR : R < ‖v + s • ω.1‖ := lt_of_lt_of_le hbR hba
          have hz0 : max (1 - ‖v + s • ω.1‖ ^ 2 / R ^ 2) 0 = 0 := by
            have : 1 < ‖v + s • ω.1‖ ^ 2 / R ^ 2 := (one_lt_div hR2pos).mpr (by nlinarith)
            exact max_eq_right (by linarith)
          have ha_pos : 0 < ‖v + s • ω.1‖ := by linarith
          have hcub : (‖v‖ / ‖v + s • ω.1‖) ^ 3 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
            have hsq : (‖v‖ / ‖v + s • ω.1‖) ^ 2 ≤ 2 := by
              rw [div_pow, div_le_iff₀ (by positivity)]; linarith
            have hrp := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 3 / 2)
            have hL : ((‖v‖ / ‖v + s • ω.1‖) ^ 2) ^ ((3 : ℝ) / 2) = (‖v‖ / ‖v + s • ω.1‖) ^ 3 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
            linarith
          have hha : h (v + s • ω.1) ≤
              (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) * barrierPsi Cstar R v := by
            refine le_trans (hh_le _) (le_trans hratio.2.2.2 ?_)
            rw [hz0, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
            gcongr
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_of_lt hr0),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1' := mul_le_mul_of_nonneg_left hha (le_of_lt hs0)
          have h2' := mul_le_mul_of_nonneg_left (hh_le (v + r • orthoDir ω θ)) (le_of_lt hr0)
          have h3' := mul_le_mul h1' h2' (mul_nonneg (le_of_lt hr0) (hh0 _)) (by positivity)
          linarith [show (2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v *
              (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2)) * (r * barrierPsi Cstar R (v + r • orthoDir ω θ)) =
            s * ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2) * barrierPsi Cstar R v) *
              (r * barrierPsi Cstar R (v + r • orthoDir ω θ)) by ring]
        · exfalso; exact h2 (by nlinarith [h1.2])
        · simp
        · simp
      calc barrierRegInt h v (fun b => R < ‖b‖) ω θ
          ≤ ∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v) *
                ENNReal.ofReal (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2))) *
              (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
                (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
                 then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) := by
            unfold barrierRegInt
            refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
            rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            exact setLIntegral_mono' measurableSet_Ioi fun r hr => hpt_sr s hs r hr
        _ = (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v) *
              ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2))) *
            (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
              (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
               then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) := by
            rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        _ ≤ _ := by
            gcongr
            calc ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v) *
                  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-6 * (s ^ 2 + 2 * s * β) / R ^ 2))
                ≤ ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v) *
                    ENNReal.ofReal (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ)) := by gcongr
              _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
    let Fplane : ℝ → ℝ≥0∞ := fun u =>
      if R ^ 2 < u then
        ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (u / R ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-6 * (u / R ^ 2 - 1)))
      else 0
    have hFplane_meas : Measurable Fplane :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    have hplane_le :
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
             then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) ≤
        ENNReal.ofReal (Real.pi * Cstar * R ^ (-10 : ℝ) * (Real.exp 6 / 6) *
          Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ)) := by
      have hpt_plane : ∀ θ : ℝ, ∀ r ∈ Ioi (0 : ℝ),
          (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
            then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0) ≤
          Fplane (‖v + r • orthoDir ω θ‖ ^ 2) := by
        intro θ r _
        dsimp only [Fplane]
        split_ifs with hgt
        · refine ENNReal.ofReal_le_ofReal ?_
          have hbR : R < ‖v + r • orthoDir ω θ‖ := by
            nlinarith [norm_nonneg (v + r • orthoDir ω θ)]
          unfold barrierPsi; rw [ite_eq_right (not_le_of_gt hbR)]
          have hang : angR R ^ (-12 : ℝ) ≤ R ^ (-12 : ℝ) := by
            have hRle : R ≤ angR R := by
              have := angR_sq R; nlinarith [angR_pos R]
            exact Real.rpow_le_rpow_of_nonpos hRpos hRle (by norm_num)
          have hpow : (‖v + r • orthoDir ω θ‖ / R) ^ (-3 : ℝ) =
              (‖v + r • orthoDir ω θ‖ ^ 2 / R ^ 2) ^ (-(3 : ℝ) / 2) := by
            rw [← div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hpow]; gcongr
        · exact le_rfl
      calc (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
              (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
               then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0))
          ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * Fplane (‖v + r • orthoDir ω θ‖ ^ 2) :=
            setLIntegral_mono' measurableSet_Ioc fun θ _ =>
              setLIntegral_mono' measurableSet_Ioi fun r hr => by gcongr; exact hpt_plane θ r hr
        _ = ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (β ^ 2), Fplane u :=
            plane_radial_integral ω v Fplane hFplane_meas
        _ ≤ ENNReal.ofReal (Real.pi * Cstar * R ^ (-10 : ℝ) * (Real.exp 6 / 6) *
              Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ)) := by
            set M := max (R ^ 2) (β ^ 2)
            have hM_pos : 0 < M := lt_of_lt_of_le hR2pos (le_max_left _ _)
            have hM_pow : (M / R ^ 2) ^ (-(3 : ℝ) / 2) = (max 1 ζ) ^ (-3 : ℝ) := by
              have hM_div : M / R ^ 2 = (max 1 ζ) ^ 2 := by
                dsimp [M, ζ]
                rcases le_total R |β| with hle | hle
                · have h1 : R ^ 2 ≤ β ^ 2 := by rw [← sq_abs β]; nlinarith
                  have h2 : 1 ≤ |β| / R := (one_le_div hRpos).mpr hle
                  rw [max_eq_right h1, max_eq_right h2, div_pow, sq_abs]
                · have h1 : β ^ 2 ≤ R ^ 2 := by rw [← sq_abs β]; nlinarith [abs_nonneg β]
                  have h2 : |β| / R ≤ 1 := (div_le_one hRpos).mpr hle
                  rw [max_eq_left h1, max_eq_left h2, one_pow, div_self (ne_of_gt hR2pos)]
              rw [hM_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
            have hF_le : (∫⁻ u in Ioi (β ^ 2), Fplane u) ≤
                ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6) *
                  ∫⁻ u in Ioi M, ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * u)) := by
              have hsub : ∀ u ∈ Ioi (β ^ 2), Fplane u ≤
                  (Ioi M).indicator (fun u =>
                    ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6) *
                      ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * u))) u := by
                intro u hu
                dsimp only [Fplane]
                split_ifs with hgt
                · have huM : M < u := max_lt hgt hu
                  rw [Set.indicator_of_mem huM, ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hpow_le : (u / R ^ 2) ^ (-(3 : ℝ) / 2) ≤ (max 1 ζ) ^ (-3 : ℝ) := by
                    rw [← hM_pow]
                    exact Real.rpow_le_rpow_of_nonpos (by positivity)
                      (div_le_div_of_nonneg_right (le_of_lt huM) (le_of_lt hR2pos)) (by norm_num)
                  have hexp : Real.exp (-6 * (u / R ^ 2 - 1)) = Real.exp 6 * Real.exp (-(6 / R ^ 2) * u) := by
                    rw [← Real.exp_add]; congr 1; field_simp; ring
                  rw [hexp]
                  have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ Cstar * R ^ (-12 : ℝ))
                  have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.exp 6 * Real.exp (-(6 / R ^ 2) * u))
                  linarith
                · simp
              calc (∫⁻ u in Ioi (β ^ 2), Fplane u)
                  ≤ ∫⁻ u in Ioi (β ^ 2), (Ioi M).indicator (fun u =>
                      ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6) *
                        ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * u))) u :=
                    setLIntegral_mono' measurableSet_Ioi hsub
                _ = ∫⁻ u in Ioi M,
                      ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6) *
                        ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * u)) := by
                    rw [lintegral_indicator measurableSet_Ioi,
                      Measure.restrict_restrict measurableSet_Ioi,
                      inter_eq_self_of_subset_left (Ioi_subset_Ioi (le_max_right _ _))]
                _ = _ := lintegral_const_mul _ (by fun_prop)
            have hexp_tail : (∫⁻ u in Ioi M, ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * u))) =
                ENNReal.ofReal ((R ^ 2 / 6) * Real.exp (-(6 / R ^ 2) * M)) := by
              have himg : (fun t : ℝ => t + M) '' Ioi (0 : ℝ) = Ioi M := by
                ext u; simp only [mem_image, mem_Ioi]
                exact ⟨fun ⟨t, ht, h⟩ => by linarith, fun hu => ⟨u - M, by linarith, by ring⟩⟩
              rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
                (fun t _ => ((hasDerivAt_id' t).add_const M).hasDerivWithinAt)
                (add_left_injective M).injOn]
              have hrw : ∀ t ∈ Ioi (0 : ℝ),
                  ENNReal.ofReal |(1 : ℝ)| * ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * (t + M))) =
                  ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * M)) * ENNReal.ofReal (Real.exp (-(6 / R ^ 2) * t)) := by
                intro t _
                rw [abs_one, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                  ← Real.exp_add]
                congr 2; ring
              rw [setLIntegral_congr_fun measurableSet_Ioi hrw, lintegral_const_mul _ (by fun_prop),
                lintegral_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < 6 / R ^ 2),
                ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1; field_simp
            calc ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (β ^ 2), Fplane u
                ≤ ENNReal.ofReal Real.pi *
                    (ENNReal.ofReal (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6) *
                      ENNReal.ofReal ((R ^ 2 / 6) * Real.exp (-(6 / R ^ 2) * M))) := by
                  rw [← hexp_tail]; gcongr
              _ ≤ ENNReal.ofReal (Real.pi * Cstar * R ^ (-10 : ℝ) * (Real.exp 6 / 6) *
                    Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hM_exp : Real.exp (-(6 / R ^ 2) * M) ≤ Real.exp (-6 * β ^ 2 / R ^ 2) := by
                    apply Real.exp_le_exp.mpr
                    have hβM : β ^ 2 ≤ M := le_max_right _ _
                    have h6R : 0 ≤ 6 / R ^ 2 := by positivity
                    have : -(6 / R ^ 2) * M ≤ -(6 / R ^ 2) * β ^ 2 := by nlinarith
                    linarith [show -(6 / R ^ 2) * β ^ 2 = -6 * β ^ 2 / R ^ 2 by ring]
                  have hR10 : R ^ (-12 : ℝ) * R ^ 2 = R ^ (-10 : ℝ) := by
                    rw [show R ^ 2 = R ^ (2 : ℝ) by norm_num, ← Real.rpow_add hRpos]; norm_num
                  calc Real.pi * (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6 *
                          (R ^ 2 / 6 * Real.exp (-(6 / R ^ 2) * M)))
                      ≤ Real.pi * (Cstar * R ^ (-12 : ℝ) * (max 1 ζ) ^ (-3 : ℝ) * Real.exp 6 *
                          (R ^ 2 / 6 * Real.exp (-6 * β ^ 2 / R ^ 2))) := by gcongr
                    _ = Real.pi * Cstar * (R ^ (-12 : ℝ) * R ^ 2) * (Real.exp 6 / 6) *
                          Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ) := by ring
                    _ = _ := by rw [hR10]
    calc (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v *
            (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ))) *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
              (if R ^ 2 < ‖v + r • orthoDir ω θ‖ ^ 2
               then ENNReal.ofReal (barrierPsi Cstar R (v + r • orthoDir ω θ)) else 0)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' measurableSet_Ioc fun θ _ => hreg3_θ θ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v *
            (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ))) *
          ENNReal.ofReal (Real.pi * Cstar * R ^ (-10 : ℝ) * (Real.exp 6 / 6) *
            Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) *
            (Real.exp 6 / 6) * Real.pi * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) *
          ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp_cancel : Real.exp (6 * β ^ 2 / R ^ 2) * Real.exp (-6 * β ^ 2 / R ^ 2) = 1 := by
            rw [← Real.exp_add]; simp [neg_div]
          have hR8 : R ^ 2 * R ^ (-10 : ℝ) = R ^ (-8 : ℝ) := by
            rw [show R ^ 2 = R ^ (2 : ℝ) by norm_num, ← Real.rpow_add hRpos]; norm_num
          calc (2 : ℝ) ^ ((3 : ℝ) / 2) * barrierPsi Cstar R v *
                (R ^ 2 * Real.exp (6 * β ^ 2 / R ^ 2) * (1 / 6 + 2 * Real.exp 1) * (1 + ζ)) *
                (Real.pi * Cstar * R ^ (-10 : ℝ) * (Real.exp 6 / 6) *
                  Real.exp (-6 * β ^ 2 / R ^ 2) * (max 1 ζ) ^ (-3 : ℝ))
              = (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) * (Real.exp 6 / 6) *
                  Real.pi * Cstar * (R ^ 2 * R ^ (-10 : ℝ)) * barrierPsi Cstar R v *
                  (Real.exp (6 * β ^ 2 / R ^ 2) * Real.exp (-6 * β ^ 2 / R ^ 2)) *
                  ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)) := by ring
            _ = _ := by rw [hR8, hexp_cancel, mul_one]
  have hsphere3 :
      (∫⁻ ω : Sphere2,
        ENNReal.ofReal ((1 + |inner ℝ v ω.1| / R) * (max 1 (|inner ℝ v ω.1| / R)) ^ (-3 : ℝ))
        ∂sphereArea) ≤ ENNReal.ofReal (16 * Real.pi) := by
    rw [sphere_dot_uniform v hv_ne
      (fun β => ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ))) (by fun_prop)]
    have h1 : (∫⁻ β in Ioo (-‖v‖) ‖v‖, ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ))) ≤
        ENNReal.ofReal 2 * ∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + β / R) * (max 1 (β / R)) ^ (-3 : ℝ)) := by
      calc (∫⁻ β in Ioo (-‖v‖) ‖v‖, _)
          ≤ ∫⁻ β : ℝ, ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ)) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal 2 * ∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + β / R) * (max 1 (β / R)) ^ (-3 : ℝ)) := by
            have hunion : (Set.univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
            have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
            rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi hdisj]
            have heven : (∫⁻ β in Iic (0 : ℝ), ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ))) =
                ∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + β / R) * (max 1 (β / R)) ^ (-3 : ℝ)) := by
              have himg : (fun β : ℝ => -β) '' Ioi (0 : ℝ) = Iio 0 := by
                ext x; simp only [mem_image, mem_Ioi, mem_Iio]
                exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
              rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← himg,
                lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
                  (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
              refine setLIntegral_congr_fun measurableSet_Ioi fun β hβ => by simp [abs_of_pos hβ]
            have hpos : (∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ))) =
                ∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + β / R) * (max 1 (β / R)) ^ (-3 : ℝ)) :=
              setLIntegral_congr_fun measurableSet_Ioi fun β hβ => by rw [abs_of_pos hβ]
            rw [heven, hpos, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    have hsub : (∫⁻ β in Ioi (0 : ℝ), ENNReal.ofReal ((1 + β / R) * (max 1 (β / R)) ^ (-3 : ℝ))) =
        ENNReal.ofReal R * ∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)) := by
      have himg : (fun ζ : ℝ => R * ζ) '' Ioi (0 : ℝ) = Ioi 0 := by
        ext β; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨ζ, hζ, h⟩ => by subst h; positivity, fun hβ => ⟨β / R, by positivity, mul_div_cancel₀ β (ne_of_gt hRpos)⟩⟩
      conv_lhs => rw [← himg]
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun ζ _ => by simpa using ((hasDerivAt_id' ζ).const_mul R).hasDerivWithinAt)
        (mul_right_injective₀ (ne_of_gt hRpos)).injOn]
      have hrw : ∀ ζ ∈ Ioi (0 : ℝ),
          ENNReal.ofReal |R| * ENNReal.ofReal ((1 + (R * ζ) / R) * (max 1 ((R * ζ) / R)) ^ (-3 : ℝ)) =
          ENNReal.ofReal R * ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ)) := fun ζ _ => by
        rw [abs_of_pos hRpos, mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hrw, lintegral_const_mul _ (by fun_prop)]
    calc ENNReal.ofReal (2 * Real.pi / ‖v‖) *
          (∫⁻ β in Ioo (-‖v‖) ‖v‖, ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ)))
        ≤ ENNReal.ofReal (2 * Real.pi / ‖v‖) *
            (ENNReal.ofReal 2 * (ENNReal.ofReal R * ENNReal.ofReal 4)) := by
          gcongr
          calc (∫⁻ β in Ioo (-‖v‖) ‖v‖, ENNReal.ofReal ((1 + |β| / R) * (max 1 (|β| / R)) ^ (-3 : ℝ)))
              ≤ ENNReal.ofReal 2 * (ENNReal.ofReal R * ∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + ζ) * (max 1 ζ) ^ (-3 : ℝ))) := by
                rw [← hsub]; exact h1
            _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal R * ENNReal.ofReal 4) := by
                gcongr; exact lintegral_zeta_tail_le
      _ ≤ ENNReal.ofReal (16 * Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hRv : R / ‖v‖ ≤ 1 := (div_le_one hvpos).mpr hv
          calc 2 * Real.pi / ‖v‖ * (2 * (R * 4)) = 16 * Real.pi * (R / ‖v‖) := by ring
            _ ≤ 16 * Real.pi * 1 := mul_le_mul_of_nonneg_left hRv (by positivity)
            _ = 16 * Real.pi := mul_one _
  calc ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
        (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea))
      ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
          (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) *
            (Real.exp 6 / 6) * Real.pi * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) *
          ENNReal.ofReal (16 * Real.pi))) := by
        gcongr
        calc (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea)
            ≤ ∫⁻ ω : Sphere2,
                ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) *
                  (Real.exp 6 / 6) * Real.pi * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) *
                ENNReal.ofReal ((1 + |inner ℝ v ω.1| / R) * (max 1 (|inner ℝ v ω.1| / R)) ^ (-3 : ℝ)) ∂sphereArea :=
              lintegral_mono hω_bound
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) *
                (Real.exp 6 / 6) * Real.pi * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) *
              ∫⁻ ω : Sphere2,
                ENNReal.ofReal ((1 + |inner ℝ v ω.1| / R) * (max 1 (|inner ℝ v ω.1| / R)) ^ (-3 : ℝ)) ∂sphereArea :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (Creg3 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        dsimp only [Creg3]
        field_simp

/-- Half-Carleman integral restricted to `‖b‖ ≤ ‖a‖`. -/
noncomputable def barrierHalfK (h : Vec3 → ℝ) (v : Vec3) (ω e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
    if ‖v + r • e‖ ≤ ‖v + s • ω‖
    then ENNReal.ofReal (s * h (v + s • ω) * (r * h (v + r • e))) else 0

lemma measurable_barrierHalfK {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) :
    Measurable (Function.uncurry (barrierHalfK h v)) := by
  unfold Function.uncurry barrierHalfK
  refine Measurable.lintegral_prod_right (Measurable.lintegral_prod_right ?_)
  have ha : Measurable (fun q : ((Vec3 × Vec3) × ℝ) × ℝ => v + q.1.2 • q.1.1.1) :=
    measurable_const.add ((measurable_snd.comp measurable_fst).smul
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hb : Measurable (fun q : ((Vec3 × Vec3) × ℝ) × ℝ => v + q.2 • q.1.1.2) :=
    measurable_const.add (measurable_snd.smul
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  exact Measurable.ite (measurableSet_le hb.norm ha.norm)
    ((((measurable_snd.comp measurable_fst).mul (hh.comp ha)).mul
      (measurable_snd.mul (hh.comp hb))).ennreal_ofReal)
    measurable_const

lemma measurable_barrierRegInt {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3)
    (P : Vec3 → Prop) [DecidablePred P] (hP : MeasurableSet {x : Vec3 | P x}) :
    Measurable (Function.uncurry (barrierRegInt h v P)) := by
  unfold Function.uncurry barrierRegInt
  refine Measurable.lintegral_prod_right (Measurable.lintegral_prod_right ?_)
  have ha : Measurable (fun q : ((Sphere2 × ℝ) × ℝ) × ℝ => v + q.1.2 • q.1.1.1.1) :=
    measurable_const.add ((measurable_snd.comp measurable_fst).smul
      (continuous_subtypeVal.measurable.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))
  have hb : Measurable (fun q : ((Sphere2 × ℝ) × ℝ) × ℝ => v + q.2 • orthoDir q.1.1.1 q.1.1.2) :=
    measurable_const.add (measurable_snd.smul (measurable_orthoDir.comp (measurable_fst.comp measurable_fst)))
  exact Measurable.ite ((measurableSet_le hb.norm ha.norm).inter (hP.preimage hb))
    ((((measurable_snd.comp measurable_fst).mul (hh.comp ha)).mul
      (measurable_snd.mul (hh.comp hb))).ennreal_ofReal)
    measurable_const

lemma barrierHalfK_split_pt {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) (ω : Sphere2) (θ : ℝ) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ)))) ≤
    barrierHalfK h v ω.1 (orthoDir ω θ) + barrierHalfK h v (orthoDir ω θ) ω.1 := by
  have hswap_r : barrierHalfK h v (orthoDir ω θ) ω.1 =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
        if ‖v + s • ω.1‖ ≤ ‖v + r • orthoDir ω θ‖
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0 := by
    unfold barrierHalfK
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s _ =>
        setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      split_ifs
      · congr 1; ring
      · rfl
    · have ha : Measurable (fun p : ℝ × ℝ => v + p.1 • orthoDir ω θ) :=
        measurable_const.add (measurable_fst.smul measurable_const)
      have hb : Measurable (fun p : ℝ × ℝ => v + p.2 • ω.1) :=
        measurable_const.add (measurable_snd.smul measurable_const)
      exact (Measurable.ite (measurableSet_le hb.norm ha.norm)
        (((measurable_fst.mul (hh.comp ha)).mul (measurable_snd.mul (hh.comp hb))).ennreal_ofReal)
        measurable_const).aemeasurable
  rw [hswap_r]
  have h1_meas : Measurable (fun s : ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) := by
    refine Measurable.lintegral_prod_right ?_
    have ha : Measurable (fun p : ℝ × ℝ => v + p.1 • ω.1) :=
      measurable_const.add (measurable_fst.smul measurable_const)
    have hb : Measurable (fun p : ℝ × ℝ => v + p.2 • orthoDir ω θ) :=
      measurable_const.add (measurable_snd.smul measurable_const)
    exact Measurable.ite (measurableSet_le hb.norm ha.norm)
      (((measurable_fst.mul (hh.comp ha)).mul (measurable_snd.mul (hh.comp hb))).ennreal_ofReal)
      measurable_const
  unfold barrierHalfK
  rw [← lintegral_add_left h1_meas]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
  have hmr : Measurable (fun r : ℝ =>
      if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖
      then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) :=
    Measurable.ite (measurableSet_le (measurable_const.add (measurable_id.smul measurable_const)).norm measurable_const)
      ((measurable_const.mul (measurable_id.mul (hh.comp (measurable_const.add (measurable_id.smul measurable_const))))).ennreal_ofReal)
      measurable_const
  rw [← lintegral_add_left hmr]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
  rcases le_total ‖v + r • orthoDir ω θ‖ ‖v + s • ω.1‖ with hle | hle
  · rw [ite_eq_left hle]; exact le_self_add
  · rw [ite_eq_left hle]; exact le_add_self

lemma measurable_curry_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : Measurable (Function.uncurry f)) (a : α) : Measurable (f a) :=
  hf.comp (measurable_const.prodMk measurable_id)

lemma measurable_lintegral_uncurry {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a : α => ∫⁻ b, f a b ∂ν) :=
  hf.lintegral_prod_right

lemma measurable_sphere_ortho {F : Vec3 → Vec3 → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun ω : Sphere2 => fun θ : ℝ => F ω.1 (orthoDir ω θ)) :=
  hF.comp ((continuous_subtypeVal.measurable.comp measurable_fst).prodMk measurable_orthoDir)

lemma lintegral_add3_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g k : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, (f a + g a + k a) ∂μ) = (∫⁻ a, f a ∂μ) + (∫⁻ a, g a ∂μ) + (∫⁻ a, k a ∂μ) := by
  have hfg : Measurable (fun a => f a + g a) := hf.add hg
  rw [lintegral_add_left hfg, lintegral_add_left hf]

/-- Step 0 of `lem:barrier`: restricting Carleman integral to `‖b‖ ≤ ‖a‖` at cost of factor `2`. -/
lemma lem_barrier_symm_step
    {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ)))) ∂sphereArea) ≤
    ENNReal.ofReal 2 *
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        barrierHalfK h v ω.1 (orthoDir ω θ)) ∂sphereArea) := by
  have hhalfK_meas : Measurable (Function.uncurry (barrierHalfK h v)) := measurable_barrierHalfK hh v
  have hpair_meas := measurable_sphere_ortho hhalfK_meas
  have hmeas_half : Measurable (fun ω : Sphere2 =>
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v ω.1 (orthoDir ω θ)) :=
    measurable_lintegral_uncurry hpair_meas
  have hadd_θ : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (barrierHalfK h v ω.1 (orthoDir ω θ) + barrierHalfK h v (orthoDir ω θ) ω.1)) =
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v ω.1 (orthoDir ω θ)) +
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v (orthoDir ω θ) ω.1) := fun ω =>
    lintegral_add_left (measurable_curry_right hpair_meas ω) _
  calc (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ)))) ∂sphereArea)
      ≤ ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (barrierHalfK h v ω.1 (orthoDir ω θ) + barrierHalfK h v (orthoDir ω θ) ω.1)) ∂sphereArea :=
        lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioc fun θ _ => barrierHalfK_split_pt hh v ω θ
    _ = (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v ω.1 (orthoDir ω θ)) ∂sphereArea) +
        (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v (orthoDir ω θ) ω.1) ∂sphereArea) := by
        simp_rw [hadd_θ]; exact lintegral_add_left hmeas_half _
    _ = ENNReal.ofReal 2 * (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          barrierHalfK h v ω.1 (orthoDir ω θ)) ∂sphereArea) := by
        rw [← sphere_ortho_swap (barrierHalfK h v) hhalfK_meas, ← two_mul]; simp

lemma barrierHalfK_region_pt {κ R : ℝ} {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3)
    (ω : Sphere2) (θ : ℝ) :
    barrierHalfK h v ω.1 (orthoDir ω θ) ≤
      barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ +
      barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ +
      barrierRegInt h v (fun b => R < ‖b‖) ω θ := by
  have hms : ∀ (P : Vec3 → Prop) [DecidablePred P], MeasurableSet {x : Vec3 | P x} →
      Measurable (fun s : ℝ =>
        ∫⁻ r in Ioi (0 : ℝ),
          if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ P (v + r • orthoDir ω θ)
          then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) := by
    intro P _ hP
    refine Measurable.lintegral_prod_right ?_
    have ha : Measurable (fun p : ℝ × ℝ => v + p.1 • ω.1) :=
      measurable_const.add (measurable_fst.smul measurable_const)
    have hb : Measurable (fun p : ℝ × ℝ => v + p.2 • orthoDir ω θ) :=
      measurable_const.add (measurable_snd.smul measurable_const)
    exact Measurable.ite ((measurableSet_le hb.norm ha.norm).inter (hP.preimage hb))
      (((measurable_fst.mul (hh.comp ha)).mul (measurable_snd.mul (hh.comp hb))).ennreal_ofReal)
      measurable_const
  have hms1 := hms (fun b => ‖b‖ ≤ κ * R) (measurableSet_le measurable_norm measurable_const)
  have hms2 := hms (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R)
    ((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const))
  have hms12 : Measurable (fun s : ℝ =>
      (∫⁻ r in Ioi (0 : ℝ), if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ κ * R
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) +
      (∫⁻ r in Ioi (0 : ℝ), if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0)) := hms1.add hms2
  unfold barrierHalfK barrierRegInt
  rw [← lintegral_add_left hms1, ← lintegral_add_left hms12]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
  have hmr : ∀ (P : Vec3 → Prop) [DecidablePred P], MeasurableSet {x : Vec3 | P x} →
      Measurable (fun r : ℝ =>
        if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ P (v + r • orthoDir ω θ)
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) := by
    intro P _ hP
    have hb : Measurable (fun r : ℝ => v + r • orthoDir ω θ) :=
      measurable_const.add (measurable_id.smul measurable_const)
    exact Measurable.ite ((measurableSet_le hb.norm measurable_const).inter (hP.preimage hb))
      ((measurable_const.mul (measurable_id.mul (hh.comp hb))).ennreal_ofReal) measurable_const
  have hmr1 := hmr (fun b => ‖b‖ ≤ κ * R) (measurableSet_le measurable_norm measurable_const)
  have hmr2 := hmr (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R)
    ((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const))
  have hmr12 : Measurable (fun r : ℝ =>
      (if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ κ * R
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0) +
      (if ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖ ∧ κ * R < ‖v + r • orthoDir ω θ‖ ∧ ‖v + r • orthoDir ω θ‖ ≤ R
        then ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))) else 0)) := hmr1.add hmr2
  rw [← lintegral_add_left hmr1, ← lintegral_add_left hmr12]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
  by_cases hba : ‖v + r • orthoDir ω θ‖ ≤ ‖v + s • ω.1‖
  · by_cases h1 : ‖v + r • orthoDir ω θ‖ ≤ κ * R
    · simp only [hba, h1, and_self, ↓reduceIte]; exact le_trans le_self_add le_self_add
    · by_cases h2 : ‖v + r • orthoDir ω θ‖ ≤ R
      · simp only [hba, h1, lt_of_not_ge h1, h2, and_self, and_false, ↓reduceIte, zero_add]; exact le_self_add
      · simp only [hba, h1, h2, lt_of_not_ge h2, and_self, and_false, ↓reduceIte, add_zero, zero_add, le_refl]
  · simp [hba]

/-- Three-region decomposition of `barrierHalfK` (`‖b‖ ≤ κR`, `κR < ‖b‖ ≤ R`, `R < ‖b‖`). -/
lemma lem_barrier_region_split
    {κ R : ℝ} {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v ω.1 (orthoDir ω θ)) ∂sphereArea) ≤
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea) +
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea) +
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea) := by
  have h1m := measurable_barrierRegInt hh v (fun x => ‖x‖ ≤ κ * R) (measurableSet_le measurable_norm measurable_const)
  have h2m := measurable_barrierRegInt hh v (fun x => κ * R < ‖x‖ ∧ ‖x‖ ≤ R)
    ((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const))
  have hθ : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ +
         barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ +
         barrierRegInt h v (fun b => R < ‖b‖) ω θ)) =
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) +
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) +
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) := fun ω =>
    lintegral_add3_left (measurable_curry_right h1m ω) (measurable_curry_right h2m ω)
  calc (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierHalfK h v ω.1 (orthoDir ω θ)) ∂sphereArea)
      ≤ ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ +
           barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ +
           barrierRegInt h v (fun b => R < ‖b‖) ω θ)) ∂sphereArea :=
        lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioc fun θ _ => barrierHalfK_region_pt hh v ω θ
    _ = _ := by
        simp_rw [hθ]
        exact lintegral_add3_left
          (measurable_lintegral_uncurry (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) h1m)
          (measurable_lintegral_uncurry (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) h2m)

/-- Symmetry + 3-region split of the Carleman integral for `lem:barrier`. -/
lemma lem_barrier_carleman_split
    {κ R : ℝ} {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ)))) ∂sphereArea) ≤
    ENNReal.ofReal 2 *
      ((∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea) +
       (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea) +
       (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea)) :=
  le_trans (lem_barrier_symm_step hh v) (mul_le_mul_of_nonneg_left (lem_barrier_region_split (κ := κ) (R := R) hh v) zero_le)

/-- **Lemma 4.1 (`lem:barrier`, Section 4), proved from `ZhuCarlemanZ5` alone.** -/
theorem lem_barrier_proved (hZ5 : ZhuCarlemanZ5) :
    ∃ (R2 C : ℝ), 1 ≤ R2 ∧ 0 < C ∧
      ∀ (Cstar R : ℝ), 0 ≤ Cstar → R2 ≤ R →
        ∀ (h : Vec3 → ℝ), Measurable h →
          (∀ v, 0 ≤ h v) → (∀ v, h v ≤ barrierPsi Cstar R v) →
          ∀ v : Vec3, R ≤ ‖v‖ →
            Qplus h h v ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
              C * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v := by
  obtain ⟨κ, hκ0, hκ4, hκ_bound⟩ := exists_barrier_kappa
  set Creg2 : ℝ := 4 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (27 / 2) / 6 * (2 * Real.pi * κ ^ (-12 : ℝ))
  set Creg3 : ℝ := 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 6 + 2 * Real.exp 1) * (Real.exp 6 / 6) * (16 * Real.pi)
  refine ⟨1, Creg2 + Creg3, le_rfl, by positivity, ?_⟩
  intro Cstar R hCstar hR h hh hh0 hh_le v hv
  have hRpos : 0 < R := by linarith
  have hpsi_nonneg : 0 ≤ barrierPsi Cstar R v := barrierPsi_nonneg hCstar hRpos v
  have hnu_int : Integrable (fun w : Vec3 => ‖v - w‖ * h w) volume := by
    refine Integrable.mono' (g := fun w : Vec3 => ‖v - w‖ * barrierPsi Cstar R w) ?_
      ((continuous_const.sub continuous_id).norm.measurable.mul hh).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    · refine ⟨((continuous_const.sub continuous_id).norm.measurable.mul (measurable_barrierPsi Cstar R)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w =>
        mul_nonneg (norm_nonneg _) (barrierPsi_nonneg hCstar hRpos w))]
      exact nuENN_barrierPsi_lt_top Cstar R hCstar hR v
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh0 w))]
      exact mul_le_mul_of_nonneg_left (hh_le w) (norm_nonneg _)
  have hnu_eq : nuENN h v = ENNReal.ofReal (nu h v) := by
    unfold nuENN nu
    exact (ofReal_integral_eq_lintegral_ofReal hnu_int
      (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hh0 w))).symm
  have hQ_en : QplusENN h h v ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
        (Creg2 + Creg3) * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
    rw [hZ5 h h hh hh hh0 hh0 v]
    have hsplit := lem_barrier_carleman_split (κ := κ) (R := R) hh v
    have hReg1 := lem_barrier_region1 hκ0 hκ4 hκ_bound hCstar hR hh hh0 hh_le hv
    have hReg2 := lem_barrier_region2 hκ0 hCstar hR hh hh0 hh_le hv
    have hReg3 := lem_barrier_region3 hCstar hR hh0 hh_le hv
    have hnu_nn : 0 ≤ nu h v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hh0 w)
    calc ENNReal.ofReal (1 / Real.pi) *
          (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (s * h (v + s • ω.1) * (r * h (v + r • orthoDir ω θ)))) ∂sphereArea)
        ≤ ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
            ((∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea) +
             (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea) +
             (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea))) := by
          gcongr
      _ = ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
            (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => ‖b‖ ≤ κ * R) ω θ) ∂sphereArea)) +
          ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
            (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => κ * R < ‖b‖ ∧ ‖b‖ ≤ R) ω θ) ∂sphereArea)) +
          ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal 2 *
            (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), barrierRegInt h v (fun b => R < ‖b‖) ω θ) ∂sphereArea)) := by
          simp only [mul_add]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * barrierPsi Cstar R v) * nuENN h v +
          ENNReal.ofReal (Creg2 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) +
          ENNReal.ofReal (Creg3 * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) :=
          add_le_add (add_le_add hReg1 hReg2) hReg3
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
            (Creg2 + Creg3) * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) := by
          rw [hnu_eq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hQ_toReal : Qplus h h v ≤ (QplusENN h h v).toReal := by
    have hle_gen : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ),
        (∀ x, 0 ≤ g x) → (∫ x, g x ∂μ) ≤ (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal := by
      intro α _ μ g hg0
      by_cases hint : Integrable g μ
      · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hint.aestronglyMeasurable]
      · rw [integral_undef hint]; exact ENNReal.toReal_nonneg
    have hQ_ne_top : QplusENN h h v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ_en
    have hinner_le : ∀ w : Vec3,
        ENNReal.ofReal (∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb) ≤
        ∫⁻ σ : Sphere2, ENNReal.ofReal (‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1))) ∂sphereProb := fun w =>
      le_trans (ENNReal.ofReal_le_ofReal (hle_gen
        (fun σ : Sphere2 => ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)))
        fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hh0 _) (hh0 _))))
        ENNReal.ofReal_toReal_le
    have houter : Qplus h h v ≤
        (∫⁻ w : Vec3, ENNReal.ofReal (∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb)).toReal :=
      hle_gen (fun w : Vec3 => ∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb)
        fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hh0 _) (hh0 _))
    exact le_trans houter (ENNReal.toReal_mono hQ_ne_top (lintegral_mono hinner_le))
  have hRHS_nn : 0 ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
      (Creg2 + Creg3) * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v := by
    have hnu_nn : 0 ≤ nu h v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hh0 w)
    positivity
  calc Qplus h h v
      ≤ (QplusENN h h v).toReal := hQ_toReal
    _ ≤ (ENNReal.ofReal ((1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
          (Creg2 + Creg3) * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_en
    _ = (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
          (Creg2 + Creg3) * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v :=
        ENNReal.toReal_ofReal hRHS_nn

end BoltzmannRelaxation
