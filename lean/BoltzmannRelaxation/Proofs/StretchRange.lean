-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchHydro
public import BoltzmannRelaxation.Proofs.StretchVidav
public import BoltzmannRelaxation.Proofs.PartB_LinearContraction
public import BoltzmannRelaxation.Proofs.DiagonalAverage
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
import all BoltzmannRelaxation.Proofs.StretchHydro

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

private def v_LinS [sv : Stretch] (m0 : ℝ) (u : Vec3) (temp Llin : ℝ)
    (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ) : Prop :=
  ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g0 z| ≤ A) →
      Measurable (Function.uncurry (S g0)) ∧
      S g0 0 = g0 ∧
      (∀ t ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S g0 t z| ≤ (2 * A) * Real.exp (Llin * t)) ∧
      (∀ t ≥ 0, ∀ z : NearPhase,
        S g0 t z = nearDuh (nu (maxwellian m0 u temp) z.2) (g0 (v_shift3D (-t) z))
          (fun s => linOpK (maxwellian m0 u temp) (fun w => S g0 s ((v_shift3D (s - t) z).1, w)) z.2) t) ∧
      (∀ z : NearPhase, ∀ t ≥ 0,
        IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp)
          (fun w => S g0 s ((v_shift3D s z).1, w)) z.2) volume 0 t ∧
        S g0 t (v_shift3D t z) =
          g0 z + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp)
            (fun w => S g0 s ((v_shift3D s z).1, w)) z.2)

set_option maxHeartbeats 32000000 in
/-- Uniform unit-time `Y = L²(M⁻¹)` contraction on zero-moment initial data via
GLPS3DL2Diagonal velocity averaging + hydrodynamic transport rigidity (`lin_hydro_transport_zero`). -/
private lemma v_lin_Y_contraction
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2Diagonal)
    {m0 temp Llin : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin)
    (stretch_test : ∀ {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun k => (a k).factor) atTop (𝓝 b.factor))
    (s : ℝ) (ψ : ℝ × Torus3 × Vec3 → ℝ) (hψ : MemLp ψ 2 (volume : Measure (ℝ × Torus3 × Vec3))),
    Tendsto (fun k => eLpNorm
      (fun q : ℝ × Torus3 × Vec3 =>
        ψ (q.1 - s,@v_shift3D (a k) (-s) q.2) - ψ (q.1 - s,@v_shift3D b (-s) q.2))
      2 volume) atTop (𝓝 0))
    (dual_variable : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f ψ : ℕ → X → ℝ} {φ : X → ℝ} {y : ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ)
    (hb : ∀ k, ∫⁻ x, ENNReal.ofReal ((f k x)^2) ∂μ ≤ 1)
    (hφ : MemLp φ 2 μ) (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => ψ k x - φ x) 2 μ) atTop (𝓝 0))
    (hw : Tendsto (fun k => ∫ x, f k x * φ x ∂μ) atTop (𝓝 y)),
    Tendsto (fun k => ∫ x, f k x * ψ k x ∂μ) atTop (𝓝 y)) :
    let M := maxwellian m0 u temp
    ∃ d θ : ℝ, 1 ≤ d ∧ 0 < θ ∧ θ < 1 ∧
      ∀ [sv : Stretch], sv.factor ≤ 1+d →
      ∀ (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ), v_LinS m0 u temp Llin S →
      ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        NearZeroMoments g0 →
        (∫ z : NearPhase, S g0 1 z ^ 2 / M z.2) ≤ θ * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := by
  intro M
  classical
  obtain ⟨CP, cgap, hCP, hcgap, hPprop⟩ := linProjLoc_properties hZ5 hCIP hm0 htemp (u := u)
  obtain ⟨CL, hCL, hLbd⟩ := lin_L_L2_bound hZ5 hm0 htemp (u := u)
  obtain ⟨Ce, hCe, hbd_e⟩ := linBasis_bound hm0 htemp (u := u)
  obtain ⟨hraw_int, _, hraw_pos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMc : Continuous M := by unfold M maxwellian; fun_prop
  have hMm : Measurable M := hMc.measurable
  have hν_int := grad_nu_integrable M hMp hMm (grad_gaussian_moment m0 temp u hm0 htemp)
  obtain ⟨δ, hδ, hν_lo⟩ := grad_nu_lower M hMp hMc hν_int
  have hν_pos (v : Vec3) : 0 < nu M v := lt_of_lt_of_le hδ (hν_lo v)
  have hν_meas : Measurable (nu M) := by
    unfold nu
    exact (show Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  have he_cont (i : Fin 5) : Continuous (linBasis m0 temp u i) :=
    continuous_const.mul (linRawBasis_cont u temp i)
  have he_meas (i : Fin 5) : Measurable (linBasis m0 temp u i) := (he_cont i).measurable
  have he2M_int (i : Fin 5) : Integrable (fun v : Vec3 => linBasis m0 temp u i v ^ 2 * M v) := by
    have heq : (fun v : Vec3 => linBasis m0 temp u i v ^ 2 * M v) =
        fun v => ((Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹) ^ 2 *
          (linRawBasis u temp i v * linRawBasis u temp i v * M v) := by
      funext v; unfold linBasis M; ring
    rw [heq]; exact (hraw_int i i).const_mul _
  have he2M_val (i : Fin 5) : (∫ v : Vec3, linBasis m0 temp u i v ^ 2 * M v) = 1 := by
    have h1 := linBasis_orthonormal hm0 htemp (u := u) i i
    simpa only [↓reduceIte, sq] using h1
  -- Proof by contradiction
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ a : Stretch, a.factor ≤ 2 ∧
      ∃ S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ, @v_LinS a m0 u temp Llin S ∧
      ∃ g0 : NearPhase → ℝ, ∃ A : ℝ,
      0 ≤ A ∧ Measurable g0 ∧ (∀ z, linXWeight M z.2 * |g0 z| ≤ A) ∧
      NearZeroMoments g0 ∧
      (1 - (n + 2 : ℝ)⁻¹) * (∫ z : NearPhase, g0 z ^ 2 / M z.2) <
        ∫ z : NearPhase, S g0 1 z ^ 2 / M z.2 := fun n => by
    have h2 : (1:ℝ)+1 = 2 := by norm_num
    simpa only [h2] using hno 1 (1 - (n + 2 : ℝ)⁻¹) le_rfl
      (by have : (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith)
      (by have : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity); linarith)
  choose α hα hbads using hbad
  obtain ⟨r,hr,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (α n).factor) (fun n => show (α n).factor ∈ Icc (1:ℝ) 2 from ⟨(α n).ge,hα n⟩)
  let β : Stretch := ⟨r,hr.1⟩
  let a := fun n => α (σ n)
  have hat : Tendsto (fun n => (a n).factor) atTop (𝓝 β.factor) := hlim
  have ha2 (n) : (a n).factor ≤ 2 := hα (σ n)
  have hseq : ∀ n : ℕ,
      ∃ S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ, @v_LinS (a n) m0 u temp Llin S ∧
      ∃ g0 : NearPhase → ℝ, ∃ A : ℝ,
      0 ≤ A ∧ Measurable g0 ∧ (∀ z, linXWeight M z.2 * |g0 z| ≤ A) ∧
      NearZeroMoments g0 ∧
      (1 - (n + 2 : ℝ)⁻¹) * (∫ z : NearPhase, g0 z ^ 2 / M z.2) <
        ∫ z : NearPhase, S g0 1 z ^ 2 / M z.2 := by
    intro n
    obtain ⟨S,hS,g,A,hA,hgm,hgb,hgz,hlt⟩ := hbads (σ n)
    have hn : (n:ℝ) ≤ (σ n:ℝ) := by exact_mod_cast hσ.id_le n
    have hnn : 0 ≤ ∫ z : NearPhase, g z ^ 2 / M z.2 :=
      integral_nonneg fun z => div_nonneg (sq_nonneg _) (hMp z.2).le
    refine ⟨S,hS,g,A,hA,hgm,hgb,hgz,lt_of_le_of_lt ?_ hlt⟩
    apply mul_le_mul_of_nonneg_right _ hnn
    have hle := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+2)
      (show (n:ℝ)+2 ≤ (σ n:ℝ)+2 by linarith)
    simp only [one_div] at hle
    linarith
  choose S hS g0_raw A_raw hA_raw hg0_raw_m hg0_raw_b hg0_raw_zm hfail using hseq
  have halgebra (n : ℕ) := v_lin_semigroup_alg (speed := a n) hZ5 hCIP hm0 htemp hLlin (S n) (hS n)
  have hscale (n : ℕ) := (halgebra n).1
  have hmono (n : ℕ) := (halgebra n).2.2
  -- Strictly positive `L²(M⁻¹)` norm for each `g0_raw n`
  have hnorm_pos (n : ℕ) : 0 < ∫ z : NearPhase, g0_raw n z ^ 2 / M z.2 := by
    have hnn : 0 ≤ ∫ z : NearPhase, g0_raw n z ^ 2 / M z.2 :=
      integral_nonneg fun z => div_nonneg (sq_nonneg _) (hMp z.2).le
    by_contra hle; push Not at hle
    have h0 : (∫ z : NearPhase, g0_raw n z ^ 2 / M z.2) = 0 := le_antisymm hle hnn
    have hm1 := hmono n (g0_raw n) (A_raw n) (hA_raw n) (hg0_raw_m n) (hg0_raw_b n) 0 1 le_rfl zero_le_one
    have hS0 := (hS n (g0_raw n) (A_raw n) (hA_raw n) (hg0_raw_m n) (hg0_raw_b n)).2.1
    rw [hS0, h0] at hm1
    have hf := hfail n
    rw [h0, mul_zero] at hf
    linarith
  -- Normalize to unit `L²(M⁻¹)` norm
  let cn : ℕ → ℝ := fun n => (Real.sqrt (∫ z : NearPhase, g0_raw n z ^ 2 / M z.2))⁻¹
  have hcn_pos (n : ℕ) : 0 < cn n := inv_pos.mpr (Real.sqrt_pos.mpr (hnorm_pos n))
  let h0 : ℕ → NearPhase → ℝ := fun n z => cn n * g0_raw n z
  let An : ℕ → ℝ := fun n => cn n * A_raw n
  have hAn_nn (n : ℕ) : 0 ≤ An n := mul_nonneg (hcn_pos n).le (hA_raw n)
  have hh0_m (n : ℕ) : Measurable (h0 n) := measurable_const.mul (hg0_raw_m n)
  have hh0_b (n : ℕ) (z : NearPhase) : linXWeight M z.2 * |h0 n z| ≤ An n := by
    unfold h0 An
    rw [abs_mul, abs_of_pos (hcn_pos n), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg0_raw_b n z) (hcn_pos n).le
  have hh0_zm (n : ℕ) : NearZeroMoments (h0 n) := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (hg0_raw_zm n).1
      unfold mass3D at h1 ⊢
      unfold h0
      rw [integral_const_mul, h1, mul_zero]
    · unfold momentum3D h0
      have heq : (fun xv : NearPhase => (cn n * g0_raw n xv) • xv.2) =
          fun xv => cn n • (g0_raw n xv • xv.2) := by funext xv; rw [mul_smul]
      have h1 := (hg0_raw_zm n).2.1
      unfold momentum3D at h1
      rw [heq, integral_smul, h1, smul_zero]
    · unfold energy3D h0
      have heq : (fun xv : NearPhase => ‖xv.2‖ ^ 2 * (cn n * g0_raw n xv)) =
          fun xv => cn n * (‖xv.2‖ ^ 2 * g0_raw n xv) := by funext xv; ring
      have h1 := (hg0_raw_zm n).2.2
      unfold energy3D at h1
      rw [heq, integral_const_mul, h1, mul_zero]
  have hh0_norm (n : ℕ) : (∫ z : NearPhase, h0 n z ^ 2 / M z.2) = 1 := by
    have heq : (fun z : NearPhase => h0 n z ^ 2 / M z.2) =
        fun z => (cn n ^ 2) * (g0_raw n z ^ 2 / M z.2) := by funext z; unfold h0; ring
    rw [heq, integral_const_mul]
    unfold cn
    rw [inv_pow, Real.sq_sqrt (hnorm_pos n).le, inv_mul_cancel₀ (hnorm_pos n).ne']
  -- Define `gn n t z := if 0 ≤ t then S n (h0 n) t z else 0`
  let gn : ℕ → ℝ → NearPhase → ℝ := fun n t z => if 0 ≤ t then S n (h0 n) t z else 0
  have hgn_m (n : ℕ) : Measurable (Function.uncurry (gn n)) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      (hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)).1 measurable_const
  have hgn_eq_S (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : gn n t = S n (h0 n) t := by
    funext z; simp [gn, ht]
  have hgn_xbd (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      linXWeight M z.2 * |gn n t z| ≤ 2 * An n * Real.exp (Llin * t) := by
    rw [hgn_eq_S n ht]
    exact (hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)).2.2.1 t ht z
  have hgn_slice_int (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun z : NearPhase => gn n t z ^ 2 / M z.2) := by
    let B := 2 * An n * Real.exp (Llin * t)
    obtain ⟨hW_phase, _⟩ := near_lift_integral nearWeight
      (by unfold nearWeight; fun_prop) nearWeight_integrable
    refine (hW_phase.const_mul (B ^ 2)).mono'
      ((((hgn_m n).comp (measurable_const.prodMk measurable_id)).pow_const 2).div
        (hMm.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp z.2).le)]
    have hb := hgn_xbd n t ht z
    unfold linXWeight at hb
    have hsq := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, div_pow, Real.sq_sqrt (hMp z.2).le, sq_abs] at hsq
    have hnw : nearWeight z.2 = (ang z.2 ^ 4)⁻¹ := by
      rw [nearWeight_eq, Real.rpow_neg (ang_pos z.2).le,
        show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hnw, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (ang_pos z.2) 4)]
    have hrew : gn n t z ^ 2 / M z.2 * ang z.2 ^ 4 =
        (ang z.2 ^ 2) ^ 2 / M z.2 * gn n t z ^ 2 := by ring
    rwa [hrew]
  have hgn_1_ge (n : ℕ) : 1 - (n + 2 : ℝ)⁻¹ ≤ ∫ z : NearPhase, gn n 1 z ^ 2 / M z.2 := by
    rw [hgn_eq_S n zero_le_one,
      hscale n (cn n) (g0_raw n) (A_raw n) (hA_raw n) (hg0_raw_m n) (hg0_raw_b n) 1 zero_le_one]
    have heq : (fun z : NearPhase => (cn n * S n (g0_raw n) 1 z) ^ 2 / M z.2) =
        fun z => (cn n ^ 2) * (S n (g0_raw n) 1 z ^ 2 / M z.2) := by funext z; ring
    rw [heq, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left (hfail n).le (sq_nonneg (cn n))
    have h1 : cn n ^ 2 * ((1 - (n + 2 : ℝ)⁻¹) * ∫ z : NearPhase, g0_raw n z ^ 2 / M z.2) =
        1 - (n + 2 : ℝ)⁻¹ := by
      have hcn2 : cn n ^ 2 * ∫ z : NearPhase, g0_raw n z ^ 2 / M z.2 = 1 := by
        unfold cn; rw [inv_pow, Real.sq_sqrt (hnorm_pos n).le, inv_mul_cancel₀ (hnorm_pos n).ne']
      linear_combination (1 - (n + 2 : ℝ)⁻¹) * hcn2
    linarith
  have hgn_bd_t (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Integrable (fun z : NearPhase => gn n t z ^ 2 / M z.2) ∧
      (1 - (n + 2 : ℝ)⁻¹ ≤ ∫ z : NearPhase, gn n t z ^ 2 / M z.2) ∧
      (∫ z : NearPhase, gn n t z ^ 2 / M z.2) ≤ 1 := by
    refine ⟨hgn_slice_int n t ht.1, ?_, ?_⟩
    · have h1 := hmono n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n) t 1 ht.1 ht.2
      rw [← hgn_eq_S n zero_le_one, ← hgn_eq_S n ht.1] at h1
      exact (hgn_1_ge n).trans h1
    · have h2 := hmono n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n) 0 t le_rfl ht.1
      rw [(hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)).2.1, hh0_norm n, ← hgn_eq_S n ht.1] at h2
      exact h2
  -- Dissipation and source `Sn` bounds on `Ioo 0 1`
  let dn : ℕ → ℝ → NearPhase → ℝ := fun n t z =>
    gn n t z - linProjLoc m0 temp u (fun w => gn n t (z.1, w)) z.2
  have hdn_m (n : ℕ) : Measurable (Function.uncurry (dn n)) := by
    have hP_m : Measurable (fun p : ℝ × NearPhase =>
        linProjLoc m0 temp u (fun w => gn n p.1 (p.2.1, w)) p.2.2) := by
      unfold linProjLoc
      refine (Finset.measurable_sum _ fun i _ => ?_).mul (hMm.comp measurable_snd.snd)
      have hint_m : Measurable (fun p : ℝ × NearPhase =>
          ∫ w : Vec3, gn n p.1 (p.2.1, w) * linBasis m0 temp u i w) := by
        have hpr : Measurable (fun q : (ℝ × NearPhase) × Vec3 =>
            gn n q.1.1 (q.1.2.1, q.2) * linBasis m0 temp u i q.2) :=
          ((hgn_m n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
            ((he_meas i).comp measurable_snd)
        exact hpr.stronglyMeasurable.integral_prod_right.measurable
      exact hint_m.mul ((he_meas i).comp measurable_snd.snd)
    exact (hgn_m n).sub hP_m
  let Sn : ℕ → ℝ → NearPhase → ℝ := fun n t z =>
    linOpL M (fun w => gn n t (z.1, w)) z.2
  have hSn_m (n : ℕ) : Measurable (Function.uncurry (Sn n)) := by
    have hK_m := lin_K_meas_phase hZ5 hm0 htemp (hgn_m n) fun t x => by
      by_cases ht : 0 ≤ t
      · refine ⟨2 * An n * Real.exp (Llin * t), by have := hAn_nn n; positivity,
          (hgn_m n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => hgn_xbd n t ht (x, w)⟩
      · refine ⟨0, le_rfl, (hgn_m n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => by simp [gn, ht]⟩
    have heq : Function.uncurry (Sn n) = fun p : ℝ × NearPhase =>
        -(nu M p.2.2 * gn n p.1 p.2) + linOpK M (fun w => gn n p.1 (p.2.1, w)) p.2.2 := by
      funext p
      change -nu M p.2.2 * gn n p.1 p.2 + _ = _
      rw [neg_mul]
    rw [heq]
    exact (((hν_meas.comp measurable_snd.snd).mul (hgn_m n)).neg).add hK_m
  have hdiss_and_Sn (n : ℕ) :
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
          ENNReal.ofReal (nu M z.2 * dn n t z ^ 2 / M z.2)) ≤
        ENNReal.ofReal ((2 * cgap * (n + 2 : ℝ))⁻¹) ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
          ENNReal.ofReal (Sn n t z ^ 2 / (nu M z.2 * M z.2))) ≤
        ENNReal.ofReal (CL * (2 * cgap * (n + 2 : ℝ))⁻¹) := by
    let Bn : ℝ := 2 * An n * Real.exp (Llin * 1)
    have hBn_nn : 0 ≤ Bn := by have := hAn_nn n; positivity
    obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)
    obtain ⟨hnu_i, hK_i, hid⟩ := v_lin_energy_identity (speed := a n) hZ5 hm0 htemp (A := Bn) hBn_nn zero_le_one
      (g := S n (h0 n)) h1m
      (fun r hr z => (h1b r hr.1 z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by have := hAn_nn n; positivity)))
      (fun z r hr => by simpa only [h10] using h1c z r hr.1)
    rw [h10, hh0_norm n] at hid
    have hsub_i : Integrable (fun p : ℝ × NearPhase =>
        nu M p.2.2 * S n (h0 n) p.1 p.2 ^ 2 / M p.2.2 -
          linOpK M (fun w => S n (h0 n) p.1 (p.2.1, w)) p.2.2 * S n (h0 n) p.1 p.2 / M p.2.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := hnu_i.sub hK_i
    have hdiss_le : (∫ s in Ioc (0 : ℝ) 1, ∫ z : NearPhase,
        (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
          linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) ≤
        (2 * (n + 2 : ℝ))⁻¹ := by
      have hge := hgn_1_ge n
      rw [hgn_eq_S n zero_le_one] at hge
      have h2inv : (2 * (n + 2 : ℝ))⁻¹ = (n + 2 : ℝ)⁻¹ / 2 := by rw [mul_inv]; ring
      rw [h2inv]
      linarith
    -- Pointwise-in-`(s, x)` spectral gap and `lin_L_L2_bound`
    have hae_s : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        s ∈ Ioo (0 : ℝ) 1 ∧
        (∫⁻ z : NearPhase, ENNReal.ofReal (nu M z.2 * dn n s z ^ 2 / M z.2)) ≤
          ENNReal.ofReal (cgap⁻¹ * ∫ z : NearPhase,
            (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
              linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) ∧
        (∫⁻ z : NearPhase, ENNReal.ofReal (Sn n s z ^ 2 / (nu M z.2 * M z.2))) ≤
          ENNReal.ofReal (CL * cgap⁻¹ * ∫ z : NearPhase,
            (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
              linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) := by
      have hsub_oo : Integrable (fun p : ℝ × NearPhase =>
          nu M p.2.2 * S n (h0 n) p.1 p.2 ^ 2 / M p.2.2 -
            linOpK M (fun w => S n (h0 n) p.1 (p.2.1, w)) p.2.2 * S n (h0 n) p.1 p.2 / M p.2.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
        hsub_i.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)
      have hnu_oo : Integrable (fun p : ℝ × NearPhase => nu M p.2.2 * S n (h0 n) p.1 p.2 ^ 2 / M p.2.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
        hnu_i.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hnu_oo.prod_right_ae, hsub_oo.prod_right_ae]
        with s hs hnu_s hsub_s
      refine ⟨hs, ?_, ?_⟩
      · have hslice_x : ∀ᵐ x : Torus3 ∂volume,
            Integrable (fun v : Vec3 => nu M v * S n (h0 n) s (x, v) ^ 2 / M v) ∧
            Integrable (fun v : Vec3 =>
              nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v) := by
          rw [Measure.volume_eq_prod] at hnu_s hsub_s
          exact hnu_s.prod_right_ae.and hsub_s.prod_right_ae
        have hm_dn : Measurable (fun z : NearPhase => ENNReal.ofReal (nu M z.2 * dn n s z ^ 2 / M z.2)) :=
          ENNReal.measurable_ofReal.comp
            (((hν_meas.comp measurable_snd).mul (((hdn_m n).comp (measurable_const.prodMk measurable_id)).pow_const 2)).div
              (hMm.comp measurable_snd))
        rw [Measure.volume_eq_prod, lintegral_prod _ hm_dn.aemeasurable]
        have hstep_x : ∀ᵐ x : Torus3 ∂volume,
            (∫⁻ v : Vec3, ENNReal.ofReal (nu M v * dn n s (x, v) ^ 2 / M v)) ≤
            ENNReal.ofReal (cgap⁻¹ * ∫ v : Vec3,
              (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) := by
          filter_upwards [hslice_x] with x ⟨hnu_x, _⟩
          have hxb : LinXBound M Bn (fun w => S n (h0 n) s (x, w)) :=
            ⟨h1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
              fun w => (h1b s hs.1.le (x, w)).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hLlin.le)) (by have := hAn_nn n; positivity))⟩
          obtain ⟨hdn_int, hgap_x⟩ := (hPprop _ Bn hBn_nn hxb).2.2.2 hnu_x
          have hdn_eq : (∫⁻ v : Vec3, ENNReal.ofReal (nu M v * dn n s (x, v) ^ 2 / M v)) =
              ENNReal.ofReal (∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
                linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v) := by
            refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hdn_int
              (Eventually.of_forall fun v => div_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _)) (hMp v).le)).symm
            refine lintegral_congr fun v => ?_
            simp only [dn, gn, hs.1.le, ↓reduceIte]
            rfl
          rw [hdn_eq]
          exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hcgap).mpr hgap_x)
        calc (∫⁻ x : Torus3, ∫⁻ v : Vec3, ENNReal.ofReal (nu M v * dn n s (x, v) ^ 2 / M v))
            ≤ ∫⁻ x : Torus3, ENNReal.ofReal (cgap⁻¹ * ∫ v : Vec3,
                (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                  linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) :=
              lintegral_mono_ae hstep_x
          _ = ENNReal.ofReal (∫ x : Torus3, cgap⁻¹ * ∫ v : Vec3,
                (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                  linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) := by
              rw [ofReal_integral_eq_lintegral_ofReal]
              · rw [Measure.volume_eq_prod] at hsub_s
                exact hsub_s.integral_prod_left.const_mul cgap⁻¹
              · filter_upwards [hslice_x] with x ⟨hnu_x, _⟩
                have hxb : LinXBound M Bn (fun w => S n (h0 n) s (x, w)) :=
                  ⟨h1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
                    fun w => (h1b s hs.1.le (x, w)).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hLlin.le)) (by have := hAn_nn n; positivity))⟩
                have hgap_x := ((hPprop _ Bn hBn_nn hxb).2.2.2 hnu_x).2
                have hnn : 0 ≤ cgap * ∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
                    linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v :=
                  mul_nonneg hcgap.le (integral_nonneg fun v =>
                    div_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _)) (hMp v).le)
                exact mul_nonneg (inv_nonneg.mpr hcgap.le) (hnn.trans hgap_x)
          _ = ENNReal.ofReal (cgap⁻¹ * ∫ z : NearPhase,
                (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
                  linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) := by
              rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ hsub_s]
      · have hslice_x : ∀ᵐ x : Torus3 ∂volume,
            Integrable (fun v : Vec3 => nu M v * S n (h0 n) s (x, v) ^ 2 / M v) ∧
            Integrable (fun v : Vec3 =>
              nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v) := by
          rw [Measure.volume_eq_prod] at hnu_s hsub_s
          exact hnu_s.prod_right_ae.and hsub_s.prod_right_ae
        have hm_Sn : Measurable (fun z : NearPhase => ENNReal.ofReal (Sn n s z ^ 2 / (nu M z.2 * M z.2))) :=
          ENNReal.measurable_ofReal.comp
            ((((hSn_m n).comp (measurable_const.prodMk measurable_id)).pow_const 2).div
              ((hν_meas.comp measurable_snd).mul (hMm.comp measurable_snd)))
        rw [Measure.volume_eq_prod, lintegral_prod _ hm_Sn.aemeasurable]
        have hstep_x : ∀ᵐ x : Torus3 ∂volume,
            (∫⁻ v : Vec3, ENNReal.ofReal (Sn n s (x, v) ^ 2 / (nu M v * M v))) ≤
            ENNReal.ofReal (CL * cgap⁻¹ * ∫ v : Vec3,
              (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) := by
          filter_upwards [hslice_x] with x ⟨hnu_x, _⟩
          have hxb : LinXBound M Bn (fun w => S n (h0 n) s (x, w)) :=
            ⟨h1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
              fun w => (h1b s hs.1.le (x, w)).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hLlin.le)) (by have := hAn_nn n; positivity))⟩
          obtain ⟨hPx, _, hLsub, hgap_all⟩ := hPprop _ Bn hBn_nn hxb
          obtain ⟨hdn_int, hgap_x⟩ := hgap_all hnu_x
          have hdn_xb : LinXBound M ((1 + CP) * Bn) (fun w => S n (h0 n) s (x, w) -
              linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w) :=
            ⟨hxb.1.sub hPx.1, fun w => by
              calc linXWeight M w * |S n (h0 n) s (x, w) - linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w|
                  ≤ linXWeight M w * (|S n (h0 n) s (x, w)| + |linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w|) :=
                    mul_le_mul_of_nonneg_left (abs_sub _ _) (linXWeight_pos (hMp w)).le
                _ = linXWeight M w * |S n (h0 n) s (x, w)| + linXWeight M w * |linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w| := mul_add _ _ _
                _ ≤ Bn + CP * Bn := add_le_add (hxb.2 w) (hPx.2 w)
                _ = (1 + CP) * Bn := by ring⟩
          obtain ⟨hL_int, hL_le⟩ := hLbd _ ((1 + CP) * Bn) (by positivity) hdn_xb hdn_int
          have hSn_eq : (∫⁻ v : Vec3, ENNReal.ofReal (Sn n s (x, v) ^ 2 / (nu M v * M v))) =
              ENNReal.ofReal (∫ v : Vec3, linOpL M (fun w => S n (h0 n) s (x, w) -
                linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w) v ^ 2 / (nu M v * M v)) := by
            refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hL_int
              (Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (mul_nonneg (hν_pos v).le (hMp v).le))).symm
            refine lintegral_congr fun v => ?_
            have h1 : Sn n s (x, v) = linOpL M (fun w => S n (h0 n) s (x, w) -
                linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) w) v := by
              simp only [Sn, gn, hs.1.le, ↓reduceIte]
              exact (hLsub v).symm
            rw [h1]
          rw [hSn_eq]
          refine ENNReal.ofReal_le_ofReal (hL_le.trans ?_)
          have h2 : (∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
              linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v) ≤
              cgap⁻¹ * ∫ v : Vec3, (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v) :=
            (le_inv_mul_iff₀ hcgap).mpr hgap_x
          calc CL * ∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
                  linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v
              ≤ CL * (cgap⁻¹ * ∫ v : Vec3, (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                  linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) :=
                mul_le_mul_of_nonneg_left h2 hCL.le
            _ = CL * cgap⁻¹ * ∫ v : Vec3, (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                  linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v) := by ring
        calc (∫⁻ x : Torus3, ∫⁻ v : Vec3, ENNReal.ofReal (Sn n s (x, v) ^ 2 / (nu M v * M v)))
            ≤ ∫⁻ x : Torus3, ENNReal.ofReal (CL * cgap⁻¹ * ∫ v : Vec3,
                (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                  linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v)) :=
              lintegral_mono_ae hstep_x
          _ = ENNReal.ofReal (CL * cgap⁻¹ * ∫ z : NearPhase,
                (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
                  linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) := by
              have hfub : CL * cgap⁻¹ * ∫ z : NearPhase,
                  (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
                    linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2) =
                  ∫ x : Torus3, CL * cgap⁻¹ * ∫ v : Vec3,
                    (nu M v * S n (h0 n) s (x, v) ^ 2 / M v -
                      linOpK M (fun w => S n (h0 n) s (x, w)) v * S n (h0 n) s (x, v) / M v) := by
                rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ hsub_s]
              rw [hfub, ofReal_integral_eq_lintegral_ofReal]
              · rw [Measure.volume_eq_prod] at hsub_s
                exact hsub_s.integral_prod_left.const_mul (CL * cgap⁻¹)
              · filter_upwards [hslice_x] with x ⟨hnu_x, _⟩
                have hxb : LinXBound M Bn (fun w => S n (h0 n) s (x, w)) :=
                  ⟨h1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
                    fun w => (h1b s hs.1.le (x, w)).trans (mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hLlin.le)) (by have := hAn_nn n; positivity))⟩
                have hgap_x := ((hPprop _ Bn hBn_nn hxb).2.2.2 hnu_x).2
                have hnn : 0 ≤ cgap * ∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
                    linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v :=
                  mul_nonneg hcgap.le (integral_nonneg fun v =>
                    div_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _)) (hMp v).le)
                exact mul_nonneg (mul_nonneg hCL.le (inv_nonneg.mpr hcgap.le)) (hnn.trans hgap_x)
    have hIoo_eq_Ioc : (∫ s in Ioo (0 : ℝ) 1, ∫ z : NearPhase,
          (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
            linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2)) =
        ∫ s in Ioc (0 : ℝ) 1, ∫ z : NearPhase,
          (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
            linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2) :=
      integral_Ioc_eq_integral_Ioo.symm
    have hsub_left_int : IntegrableOn (fun s : ℝ => ∫ z : NearPhase,
          (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
            linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2))
        (Ioo (0 : ℝ) 1) volume :=
      (hsub_i.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)).integral_prod_left
    have hsub_nn_ae : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        0 ≤ ∫ z : NearPhase, (nu M z.2 * S n (h0 n) s z ^ 2 / M z.2 -
            linOpK M (fun w => S n (h0 n) s (z.1, w)) z.2 * S n (h0 n) s z / M z.2) := by
      have hnu_oo := hnu_i.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)
      have hsub_oo := hsub_i.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hnu_oo.prod_right_ae, hsub_oo.prod_right_ae]
        with s hs hnu_s hsub_s
      rw [Measure.volume_eq_prod, integral_prod _ hsub_s]
      refine integral_nonneg_of_ae ?_
      rw [Measure.volume_eq_prod] at hnu_s
      filter_upwards [hnu_s.prod_right_ae] with x hnu_x
      have hxb : LinXBound M Bn (fun w => S n (h0 n) s (x, w)) :=
        ⟨h1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => (h1b s hs.1.le (x, w)).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hLlin.le)) (by have := hAn_nn n; positivity))⟩
      have hgap_x := ((hPprop _ Bn hBn_nn hxb).2.2.2 hnu_x).2
      have hnn : 0 ≤ cgap * ∫ v : Vec3, nu M v * (S n (h0 n) s (x, v) -
          linProjLoc m0 temp u (fun w => S n (h0 n) s (x, w)) v) ^ 2 / M v :=
        mul_nonneg hcgap.le (integral_nonneg fun v =>
          div_nonneg (mul_nonneg (hν_pos v).le (sq_nonneg _)) (hMp v).le)
      exact hnn.trans hgap_x
    refine ⟨?_, ?_⟩
    · calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (nu M z.2 * dn n t z ^ 2 / M z.2))
          ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (cgap⁻¹ * ∫ z : NearPhase,
              (nu M z.2 * S n (h0 n) t z ^ 2 / M z.2 -
                linOpK M (fun w => S n (h0 n) t (z.1, w)) z.2 * S n (h0 n) t z / M z.2)) :=
            lintegral_mono_ae (hae_s.mono fun s hs => hs.2.1)
        _ = ENNReal.ofReal (cgap⁻¹ * ∫ t in Ioo (0 : ℝ) 1, ∫ z : NearPhase,
              (nu M z.2 * S n (h0 n) t z ^ 2 / M z.2 -
                linOpK M (fun w => S n (h0 n) t (z.1, w)) z.2 * S n (h0 n) t z / M z.2)) := by
            rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hsub_left_int.const_mul cgap⁻¹)
              (hsub_nn_ae.mono fun s hs => mul_nonneg (inv_nonneg.mpr hcgap.le) hs)]
        _ ≤ ENNReal.ofReal ((2 * cgap * (n + 2 : ℝ))⁻¹) := by
            rw [hIoo_eq_Ioc]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul := mul_le_mul_of_nonneg_left hdiss_le (inv_nonneg.mpr hcgap.le)
            refine hmul.trans_eq ?_; field_simp [hcgap.ne', (show (0 : ℝ) < n + 2 by positivity).ne']
    · calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (Sn n t z ^ 2 / (nu M z.2 * M z.2)))
          ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (CL * cgap⁻¹ * ∫ z : NearPhase,
              (nu M z.2 * S n (h0 n) t z ^ 2 / M z.2 -
                linOpK M (fun w => S n (h0 n) t (z.1, w)) z.2 * S n (h0 n) t z / M z.2)) :=
            lintegral_mono_ae (hae_s.mono fun s hs => hs.2.2)
        _ = ENNReal.ofReal (CL * cgap⁻¹ * ∫ t in Ioo (0 : ℝ) 1, ∫ z : NearPhase,
              (nu M z.2 * S n (h0 n) t z ^ 2 / M z.2 -
                linOpK M (fun w => S n (h0 n) t (z.1, w)) z.2 * S n (h0 n) t z / M z.2)) := by
            rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hsub_left_int.const_mul (CL * cgap⁻¹))
              (hsub_nn_ae.mono fun s hs => mul_nonneg (mul_nonneg hCL.le (inv_nonneg.mpr hcgap.le)) hs)]
        _ ≤ ENNReal.ofReal (CL * (2 * cgap * (n + 2 : ℝ))⁻¹) := by
            rw [hIoo_eq_Ioc]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul := mul_le_mul_of_nonneg_left hdiss_le (mul_nonneg hCL.le (inv_nonneg.mpr hcgap.le))
            refine hmul.trans_eq ?_; field_simp [hcgap.ne', (show (0 : ℝ) < n + 2 by positivity).ne']
  -- Extract weakly convergent subsequence via `lin_weak_limit_Y`
  let μ01 : Measure (ℝ × NearPhase) := (volume.restrict (Ioo (0 : ℝ) 1)).prod volume
  obtain ⟨φ, g, hφ_mono, hgm, hg_slice, hweak⟩ := lin_weak_limit_Y hm0 htemp gn hgn_m
    (fun n t ht => ⟨(hgn_bd_t n t ht).1, (hgn_bd_t n t ht).2.2⟩)
  -- Apply `hGLPS3` to `gn ∘ φ` and `g`
  have hGLPS_out : ∀ (ϕ : Vec3 → ℝ) (χ : ℝ → ℝ),
      Continuous ϕ → HasCompactSupport ϕ →
      ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => ∫⁻ tx in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3),
        ENNReal.ofReal ((χ tx.1 *
          ∫ v : Vec3, (gn (φ n) tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * ϕ v) ^ 2)) atTop (𝓝 0) := by
    exact hGLPS3 (fun k => @multiplier (a (φ k))) (fun k => stretch_in_range (ha2 (φ k)))
      m0 u temp hm0 htemp (fun k => gn (φ k)) g
      (fun k => hgn_m (φ k)) hgm
      (fun k t ht => by
        have hb := hgn_bd_t (φ k) t ht
        rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp z.2).le)]
        exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one)
      hg_slice
      (fun φv hφv_c hφv_cs ψ hψ_c => by
        -- Show `ψ(t,x) * φv(v) * √(M v) ∈ L²(μ01)` and match inner product
        let Ψ : ℝ × NearPhase → ℝ := fun p => ψ (p.1, p.2.1) * φv p.2.2 * Real.sqrt (M p.2.2)
        have hΨm : Measurable Ψ :=
          ((hψ_c.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
            (hφv_c.measurable.comp measurable_snd.snd)).mul (hMm.sqrt.comp measurable_snd.snd)
        obtain ⟨Cψ, hCψ⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_univ : IsCompact (Set.univ : Set Torus3))).exists_bound_of_continuousOn hψ_c.continuousOn
        obtain ⟨Cφ, hCφ⟩ := hφv_cs.exists_bound_of_continuous hφv_c
        obtain ⟨CM, hCM⟩ : ∃ CM : ℝ, ∀ v, M v ≤ CM :=
          ⟨nearEnvelope 0 (m0, u, temp), fun v => by
            have h1 := near_envelope_bound (q := 0) le_rfl (p := (m0, u, temp)) hm0 htemp v
            rw [Real.rpow_zero, one_mul] at h1
            exact h1⟩
        have hΨ_memLp : MemLp Ψ 2 μ01 := by
          rw [memLp_two_iff_integrable_sq hΨm.aestronglyMeasurable]
          have hKφ : IsCompact (tsupport φv) := hφv_cs
          have hvol_φ : volume (tsupport φv) < ⊤ := hKφ.measure_lt_top
          letI : IsProbabilityMeasure (volume : Measure Torus1) := ⟨by simp [Torus1]⟩
          let S_set : Set (ℝ × NearPhase) := Ioo (0 : ℝ) 1 ×ˢ (Set.univ ×ˢ tsupport φv)
          have hBm : MeasurableSet S_set :=
            measurableSet_Ioo.prod (MeasurableSet.univ.prod (isClosed_tsupport φv).measurableSet)
          have hBfin : μ01 S_set < ⊤ := by
            unfold μ01 S_set
            rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, Set.inter_self,
              Measure.volume_eq_prod, Measure.prod_prod, measure_univ, one_mul]
            exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hvol_φ
          -- Bound `Ψ p ^ 2` by `Ctot` on `Ioo 0 1 × univ × tsupport φv`
          let Ctot : ℝ := (max Cψ 0) ^ 2 * (max Cφ 0) ^ 2 * max CM 0
          have hdom_int : Integrable (S_set.indicator (fun _ => Ctot)) μ01 :=
            (integrableOn_const (C := Ctot) hBfin.ne).integrable_indicator hBm
          refine hdom_int.mono' (hΨm.pow_const 2).aestronglyMeasurable ?_
          have hae1 : ∀ᵐ p : ℝ × NearPhase ∂μ01, p.1 ∈ Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          filter_upwards [hae1] with p hp1
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hpv : p.2.2 ∈ tsupport φv
          · have hpS : p ∈ S_set := ⟨hp1, trivial, hpv⟩
            rw [Set.indicator_of_mem hpS]
            have h1 : |ψ (p.1, p.2.1)| ≤ max Cψ 0 :=
              (hCψ (p.1, p.2.1) ⟨⟨hp1.1.le, hp1.2.le⟩, trivial⟩).trans (le_max_left _ _)
            have h2 : |φv p.2.2| ≤ max Cφ 0 := (hCφ p.2.2).trans (le_max_left _ _)
            have h3 : M p.2.2 ≤ max CM 0 := (hCM p.2.2).trans (le_max_left _ _)
            unfold Ψ
            rw [mul_pow, mul_pow, Real.sq_sqrt (hMp p.2.2).le, ← sq_abs (ψ _), ← sq_abs (φv _)]
            exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
              (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _))
              h3 (hMp p.2.2).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          · have h0 : φv p.2.2 = 0 := image_eq_zero_of_notMem_tsupport hpv
            have hpS : p ∉ S_set := fun h => hpv h.2.2
            simp [Ψ, h0, Set.indicator_of_notMem hpS]
        have hlim := (hweak Ψ hΨ_memLp).sub_const (∫ p, (g p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p ∂μ01)
        rw [sub_self] at hlim
        refine hlim.congr fun k => ?_
        -- Identify `∫_{μ01} ((gn(φ k) - g)/√M) * Ψ` with `∫_{tx ∈ Ioo 0 1 × univ} ψ tx * ∫ v, (gn - g) * φv`
        have hL2 (f : ℝ → NearPhase → ℝ) (hfm : Measurable (Function.uncurry f))
            (hfb : ∀ t ∈ Icc (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (f t z ^ 2 / M z.2)) ≤ 1) :
            MemLp (fun p : ℝ × NearPhase => f p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
          have hqm : Measurable (fun p : ℝ × NearPhase => f p.1 p.2 / Real.sqrt (M p.2.2)) :=
            hfm.div (hMm.sqrt.comp measurable_snd.snd)
          rw [memLp_two_iff_integrable_sq hqm.aestronglyMeasurable]
          refine ⟨(hqm.pow_const 2).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_norm]
          have hm1 : Measurable (fun p : ℝ × NearPhase =>
              ENNReal.ofReal ‖(f p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖) :=
            ENNReal.measurable_ofReal.comp (hqm.pow_const 2).norm
          have hfub : (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ‖(f p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖ ∂μ01) =
              ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
                ENNReal.ofReal ‖(f t z / Real.sqrt (M z.2)) ^ 2‖ :=
            lintegral_prod _ hm1.aemeasurable
          have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
                ENNReal.ofReal ‖(f t z / Real.sqrt (M z.2)) ^ 2‖) ≤
              ∫⁻ _t in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hfb t ⟨ht.1.le, ht.2.le⟩)
            rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (hMp z.2).le]
          rw [hfub]
          exact lt_of_le_of_lt hle (by simp [Real.volume_Ioo])
        have hgn_L2 : MemLp (fun p : ℝ × NearPhase => gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
          hL2 (gn (φ k)) (hgn_m (φ k)) fun t ht => by
            have hb := hgn_bd_t (φ k) t ht
            rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp z.2).le)]
            exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one
        have hg_L2 : MemLp (fun p : ℝ × NearPhase => g p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
          hL2 g hgm hg_slice
        have hi1 : Integrable (fun p : ℝ × NearPhase =>
            (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p) μ01 := hgn_L2.integrable_mul hΨ_memLp
        have hi2 : Integrable (fun p : ℝ × NearPhase =>
            (g p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p) μ01 := hg_L2.integrable_mul hΨ_memLp
        change (∫ p, (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p ∂μ01) -
          (∫ p, (g p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p ∂μ01) = _
        rw [← integral_sub hi1 hi2]
        have hsimpl : (fun p : ℝ × NearPhase =>
            (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p - (g p.1 p.2 / Real.sqrt (M p.2.2)) * Ψ p) =
            fun p => ψ (p.1, p.2.1) * ((gn (φ k) p.1 p.2 - g p.1 p.2) * φv p.2.2) := by
          funext p
          have hr := (Real.sqrt_pos.mpr (hMp p.2.2)).ne'
          have hcancel (aa xx yy rr : ℝ) (hrr : rr ≠ 0) : aa / rr * (xx * yy * rr) = xx * (aa * yy) := by
            field_simp
          change _ / _ * (_ * _ * _) - _ / _ * (_ * _ * _) = _
          rw [hcancel _ _ _ _ hr, hcancel _ _ _ _ hr, sub_mul, mul_sub]
        have hsub_int : Integrable (fun p : ℝ × NearPhase =>
            ψ (p.1, p.2.1) * ((gn (φ k) p.1 p.2 - g p.1 p.2) * φv p.2.2)) μ01 := by
          rw [← hsimpl]; exact hi1.sub hi2
        rw [hsimpl]
        -- Fubini `((t, (x, v))) ↔ ((t, x), v)`
        let e : (ℝ × Torus3) × Vec3 ≃ᵐ ℝ × NearPhase :=
          MeasurableEquiv.prodAssoc
        have hmp_e : MeasurePreserving e
            ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3))).prod volume) μ01 := by
          have hres : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3)) =
              (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Torus3) := by
            rw [Measure.volume_eq_prod]
            exact (Measure.restrict_prod_eq_prod_univ _).symm
          rw [hres]
          exact MeasureTheory.measurePreserving_prodAssoc _ _ _
        have hcomp_int : Integrable (fun q : (ℝ × Torus3) × Vec3 =>
            ψ q.1 * ((gn (φ k) q.1.1 (q.1.2, q.2) - g q.1.1 (q.1.2, q.2)) * φv q.2))
            ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3))).prod volume) :=
          (hmp_e.integrable_comp_emb e.measurableEmbedding).mpr hsub_int
        have hassoc : (∫ p : ℝ × NearPhase,
              ψ (p.1, p.2.1) * ((gn (φ k) p.1 p.2 - g p.1 p.2) * φv p.2.2) ∂μ01) =
            ∫ q : (ℝ × Torus3) × Vec3,
              ψ q.1 * ((gn (φ k) q.1.1 (q.1.2, q.2) - g q.1.1 (q.1.2, q.2)) * φv q.2)
              ∂((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3))).prod volume) :=
          (hmp_e.integral_comp' (fun p : ℝ × NearPhase =>
            ψ (p.1, p.2.1) * ((gn (φ k) p.1 p.2 - g p.1 p.2) * φv p.2.2))).symm
        rw [hassoc, integral_prod _ hcomp_int]
        exact integral_congr_ae (Eventually.of_forall fun tx => integral_const_mul (ψ tx) _))
      ⟨fun k => Sn (φ k), fun k => hSn_m (φ k),
        fun k => Eventually.of_forall fun xv t ht => by
          obtain ⟨hi, he⟩ := (hS (φ k) (h0 (φ k)) (An (φ k)) (hAn_nn (φ k)) (hh0_m (φ k)) (hh0_b (φ k))).2.2.2.2 xv t ht.1
          have hSn_char (s : ℝ) (hs : 0 ≤ s) : Sn (φ k) s (@v_shift3D (a (φ k)) s xv) =
              linOpL (maxwellian m0 u temp) (fun w => S (φ k) (h0 (φ k)) s ((@v_shift3D (a (φ k)) s xv).1, w)) xv.2 := by
            change linOpL M (fun w => gn (φ k) s ((@v_shift3D (a (φ k)) s xv).1, w)) (@v_shift3D (a (φ k)) s xv).2 = _
            rw [hgn_eq_S (φ k) hs]
            rfl
          have hi' : IntervalIntegrable (fun s => Sn (φ k) s (@v_shift3D (a (φ k)) s xv)) volume 0 t := by
            refine hi.congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [uIoc_of_le ht.1] at hs
            exact (hSn_char s hs.1.le).symm
          refine ⟨hi', ?_⟩
          change gn (φ k) t (@v_shift3D (a (φ k)) t xv) =
            gn (φ k) 0 xv + ∫ s in (0:ℝ)..t, Sn (φ k) s (@v_shift3D (a (φ k)) s xv)
          rw [hgn_eq_S (φ k) ht.1, hgn_eq_S (φ k) le_rfl,
            (hS (φ k) (h0 (φ k)) (An (φ k)) (hAn_nn (φ k)) (hh0_m (φ k)) (hh0_b (φ k))).2.1, he]
          congr 1
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hSn_char s hs.1.le).symm,
        by
          have hbound_0 : Tendsto (fun k : ℕ => ENNReal.ofReal (CL * (2 * cgap * (φ k + 2 : ℝ))⁻¹)) atTop (𝓝 0) := by
            rw [← ENNReal.ofReal_zero]
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            have hinv : Tendsto (fun k : ℕ => ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
            have hrew : (fun k : ℕ => CL * (2 * cgap * (φ k + 2 : ℝ))⁻¹) =
                fun k => (CL * (2 * cgap)⁻¹) * ((φ k : ℝ) + 2)⁻¹ := by
              funext k; rw [mul_inv (2 * cgap), mul_assoc]
            rw [hrew]
            simpa only [mul_zero] using hinv.const_mul (CL * (2 * cgap)⁻¹)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_0
            (fun _ => bot_le) (fun k => (hdiss_and_Sn (φ k)).2)⟩
  -- Strong `L²` convergence of the 5 macroscopic coefficients on `Ioo (1/4) (3/4) × Torus3`
  let coeff : (ℝ → NearPhase → ℝ) → Fin 5 → ℝ → Torus3 → ℝ :=
    fun f i t x => ∫ v : Vec3, f t (x, v) * linBasis m0 temp u i v
  have hcoeff_m (f : ℝ → NearPhase → ℝ) (hfm : Measurable (Function.uncurry f)) (i : Fin 5) :
      Measurable (fun tx : ℝ × Torus3 => coeff f i tx.1 tx.2) := by
    have hpr : Measurable (fun q : (ℝ × Torus3) × Vec3 => f q.1.1 (q.1.2, q.2) * linBasis m0 temp u i q.2) :=
      (hfm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
        ((he_meas i).comp measurable_snd)
    exact hpr.stronglyMeasurable.integral_prod_right.measurable
  -- Helper: Cauchy-Schwarz `∫⁻ x, ofReal ((∫ v, f (x, v) * ψ v)^2) ≤ ofReal (∫ v, ψ v ^ 2 * M v)`
  have hcs_torus (f : NearPhase → ℝ) (hfm : Measurable f)
      (hfb : (∫⁻ z : NearPhase, ENNReal.ofReal (f z ^ 2 / M z.2)) ≤ 1)
      (ψ : Vec3 → ℝ) (hψm : Measurable ψ) (hψ2 : Integrable (fun v => ψ v ^ 2 * M v)) :
      (∫⁻ x : Torus3, ENNReal.ofReal ((∫ v : Vec3, f (x, v) * ψ v) ^ 2)) ≤
        ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := by
    have hB_nn : 0 ≤ ∫ v : Vec3, ψ v ^ 2 * M v :=
      integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hMp v).le
    have hfin_x : ∀ᵐ x : Torus3 ∂volume,
        (∫⁻ v : Vec3, ENNReal.ofReal (f (x, v) ^ 2 / M v)) < ⊤ := by
      have hm1 : Measurable (fun z : NearPhase => ENNReal.ofReal (f z ^ 2 / M z.2)) :=
        ENNReal.measurable_ofReal.comp ((hfm.pow_const 2).div (hMm.comp measurable_snd))
      have h1 : (∫⁻ x : Torus3, ∫⁻ v : Vec3, ENNReal.ofReal (f (x, v) ^ 2 / M v)) < ⊤ := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable] at hfb
        exact lt_of_le_of_lt hfb ENNReal.one_lt_top
      exact ae_lt_top hm1.lintegral_prod_right h1.ne
    have hstep : ∀ᵐ x : Torus3 ∂volume,
        ENNReal.ofReal ((∫ v : Vec3, f (x, v) * ψ v) ^ 2) ≤
        (∫⁻ v : Vec3, ENNReal.ofReal (f (x, v) ^ 2 / M v)) *
          ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := by
      filter_upwards [hfin_x] with x hx
      have hfx_m : Measurable (fun v => f (x, v)) := hfm.comp (measurable_const.prodMk measurable_id)
      have hfx_int : Integrable (fun v => f (x, v) ^ 2 / M v) := by
        refine ⟨((hfx_m.pow_const 2).div hMm).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        simpa only [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp _).le)] using hx
      have hcs := (lin_cs_vel hMp hfx_m hψm hfx_int hψ2).2
      rw [← ofReal_integral_eq_lintegral_ofReal hfx_int
        (Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (hMp v).le),
        ← ENNReal.ofReal_mul (integral_nonneg fun v => div_nonneg (sq_nonneg _) (hMp v).le)]
      exact ENNReal.ofReal_le_ofReal hcs
    calc (∫⁻ x : Torus3, ENNReal.ofReal ((∫ v : Vec3, f (x, v) * ψ v) ^ 2))
        ≤ ∫⁻ x : Torus3, (∫⁻ v : Vec3, ENNReal.ofReal (f (x, v) ^ 2 / M v)) *
            ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := lintegral_mono_ae hstep
      _ = (∫⁻ x : Torus3, ∫⁻ v : Vec3, ENNReal.ofReal (f (x, v) ^ 2 / M v)) *
            ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := by
          have hm1 : Measurable (fun z : NearPhase => ENNReal.ofReal (f z ^ 2 / M z.2)) :=
            ENNReal.measurable_ofReal.comp ((hfm.pow_const 2).div (hMm.comp measurable_snd))
          exact lintegral_mul_const _ hm1.lintegral_prod_right
      _ ≤ 1 * ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := by
          have hm1 : Measurable (fun z : NearPhase => ENNReal.ofReal (f z ^ 2 / M z.2)) :=
            ENNReal.measurable_ofReal.comp ((hfm.pow_const 2).div (hMm.comp measurable_snd))
          rw [Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable] at hfb
          exact mul_le_mul_of_nonneg_right hfb bot_le
      _ = ENNReal.ofReal (∫ v : Vec3, ψ v ^ 2 * M v) := one_mul _
  -- Deduce `∫⁻ t in Ioo (1/4) (3/4), ∫⁻ x, ofReal ((coeff (gn (φ k)) i t x - coeff g i t x)^2) → 0`
  have hcoeff_conv (i : Fin 5) :
      Tendsto (fun k : ℕ => ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
          ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))
        atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · exact ⟨0, fun _ _ => hεtop ▸ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    -- Tail `∫ v, (1 - η_R v)^2 * e_i v ^ 2 * M v → 0` as `R → ∞`
    let η : ℕ → Vec3 → ℝ := fun R v => max 0 (min 1 ((R : ℝ) + 1 - ‖v‖))
    have hη_cont (R : ℕ) : Continuous (η R) := by unfold η; fun_prop
    have hη_bd (R : ℕ) (v : Vec3) : 0 ≤ η R v ∧ η R v ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have htail_lim : Tendsto (fun R : ℕ => ∫ v : Vec3, ((1 - η R v) * linBasis m0 temp u i v) ^ 2 * M v)
        atTop (𝓝 0) := by
      have hdct := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Vec3))
        (F := fun (R : ℕ) (v : Vec3) => ((1 - η R v) * linBasis m0 temp u i v) ^ 2 * M v)
        (f := fun _ : Vec3 => (0 : ℝ))
        (bound := fun v => linBasis m0 temp u i v ^ 2 * M v)
        (fun R => ((((continuous_const.sub (hη_cont R)).mul (he_cont i)).pow 2).mul hMc).measurable.aestronglyMeasurable)
        (he2M_int i)
        (fun R => Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hMp v).le), mul_pow]
          have h01 : 0 ≤ 1 - η R v ∧ 1 - η R v ≤ 1 := ⟨by linarith [(hη_bd R v).2], by linarith [(hη_bd R v).1]⟩
          have hsq : (1 - η R v) ^ 2 ≤ 1 := by nlinarith
          have h1 := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (linBasis m0 temp u i v)) (hMp v).le)
          linarith)
        (Eventually.of_forall fun v => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖v‖)] with R hR
          have hge : (1 : ℝ) ≤ (R : ℝ) + 1 - ‖v‖ := by
            have h1 : ‖v‖ ≤ (R : ℝ) := (Nat.le_ceil ‖v‖).trans (Nat.cast_le.mpr hR)
            linarith
          have hη1 : η R v = 1 := by
            unfold η; rw [min_eq_left hge, max_eq_right zero_le_one]
          simp [hη1])
      simpa only [integral_zero] using hdct
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε.toReal / 16) (by positivity)
    have htail_R : (∫ v : Vec3, ((1 - η R v) * linBasis m0 temp u i v) ^ 2 * M v) < ε.toReal / 16 := by
      have h1 := hR R le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hMp v).le)] at h1
      exact h1
    let φR : Vec3 → ℝ := fun v => η R v * linBasis m0 temp u i v
    have hφR_c : Continuous φR := (hη_cont R).mul (he_cont i)
    have hφR_cs : HasCompactSupport φR := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) ((R : ℝ) + 1)) ?_
      intro v hv
      rw [Function.mem_support] at hv
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      apply hv; unfold φR η
      have hle0 : (R : ℝ) + 1 - ‖v‖ ≤ 0 := by linarith
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, zero_mul]
    obtain ⟨hχ_c, hχ_supp, hχ_one⟩ := linTimeCutoff_props
    have hGL := hGLPS_out φR linTimeCutoff hφR_c hφR_cs hχ_c hχ_supp
    obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp hGL) (ENNReal.ofReal (ε.toReal / 8))
      (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨K, fun k hk => ?_⟩
    -- Split `coeff(gn) - coeff(g) = (φR part) + (tail gn) - (tail g)` using `(a + b - c)^2 ≤ 3 a^2 + 3 b^2 + 3 c^2`
    let tail_fn : Vec3 → ℝ := fun v => (1 - η R v) * linBasis m0 temp u i v
    have htail_m : Measurable tail_fn := (measurable_const.sub (hη_cont R).measurable).mul (he_meas i)
    have htail_int : Integrable (fun v : Vec3 => tail_fn v ^ 2 * M v) := by
      refine (he2M_int i).mono' ((htail_m.pow_const 2).mul hMm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hMp v).le)]
      have h01 : 0 ≤ 1 - η R v ∧ 1 - η R v ≤ 1 := ⟨by linarith [(hη_bd R v).2], by linarith [(hη_bd R v).1]⟩
      have hsq : (1 - η R v) ^ 2 ≤ 1 := by nlinarith
      unfold tail_fn; rw [mul_pow]
      nlinarith [mul_nonneg (sq_nonneg (linBasis m0 temp u i v)) (hMp v).le]
    have hsplit_t (t : ℝ) (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
        (∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) ≤
        3 * (∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t *
            ∫ v : Vec3, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
        6 * ENNReal.ofReal (∫ v : Vec3, tail_fn v ^ 2 * M v) := by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hgn_x_fin : ∀ᵐ x : Torus3 ∂volume,
          Integrable (fun v : Vec3 => gn (φ k) t (x, v) ^ 2 / M v) := by
        have h1 := (hgn_bd_t (φ k) t ht01).1
        rw [Measure.volume_eq_prod] at h1
        exact h1.prod_right_ae
      have hg_x_fin : ∀ᵐ x : Torus3 ∂volume,
          Integrable (fun v : Vec3 => g t (x, v) ^ 2 / M v) := by
        have h1 := hg_slice t ht01
        have hm1 : Measurable (fun z : NearPhase => ENNReal.ofReal (g t z ^ 2 / M z.2)) :=
          ENNReal.measurable_ofReal.comp
            (((hgm.comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd))
        rw [Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable] at h1
        filter_upwards [ae_lt_top hm1.lintegral_prod_right (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne] with x hx
        refine ⟨(((hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2).div hMm).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        simpa only [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp _).le)] using hx
      have hφR2 : Integrable (fun v : Vec3 => φR v ^ 2 * M v) := by
        refine (he2M_int i).mono' ((hφR_c.measurable.pow_const 2).mul hMm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hMp v).le)]
        have hsq : η R v ^ 2 ≤ 1 := by nlinarith [(hη_bd R v).1, (hη_bd R v).2]
        unfold φR; rw [mul_pow]
        nlinarith [mul_nonneg (sq_nonneg (linBasis m0 temp u i v)) (hMp v).le]
      have hpt : ∀ᵐ x : Torus3 ∂volume,
          ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2) ≤
          3 * ENNReal.ofReal ((linTimeCutoff t * ∫ v : Vec3, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2) +
          3 * ENNReal.ofReal ((∫ v : Vec3, gn (φ k) t (x, v) * tail_fn v) ^ 2) +
          3 * ENNReal.ofReal ((∫ v : Vec3, g t (x, v) * tail_fn v) ^ 2) := by
        filter_upwards [hgn_x_fin, hg_x_fin] with x hgnx hgx
        have hgn_m_x : Measurable (fun v => gn (φ k) t (x, v)) :=
          (hgn_m (φ k)).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hg_m_x : Measurable (fun v => g t (x, v)) :=
          hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hi_gn_φ := (lin_cs_vel hMp hgn_m_x hφR_c.measurable hgnx hφR2).1
        have hi_gn_t := (lin_cs_vel hMp hgn_m_x htail_m hgnx htail_int).1
        have hi_g_φ := (lin_cs_vel hMp hg_m_x hφR_c.measurable hgx hφR2).1
        have hi_g_t := (lin_cs_vel hMp hg_m_x htail_m hgx htail_int).1
        have hde_gn : coeff (gn (φ k)) i t x =
            (∫ v, gn (φ k) t (x, v) * φR v) + ∫ v, gn (φ k) t (x, v) * tail_fn v := by
          unfold coeff
          rw [← integral_add hi_gn_φ hi_gn_t]
          refine integral_congr_ae (Eventually.of_forall fun v => by unfold φR tail_fn; ring)
        have hde_g : coeff g i t x =
            (∫ v, g t (x, v) * φR v) + ∫ v, g t (x, v) * tail_fn v := by
          unfold coeff
          rw [← integral_add hi_g_φ hi_g_t]
          refine integral_congr_ae (Eventually.of_forall fun v => by unfold φR tail_fn; ring)
        have hdiff_φ : (∫ v, gn (φ k) t (x, v) * φR v) - (∫ v, g t (x, v) * φR v) =
            ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v := by
          rw [← integral_sub hi_gn_φ hi_g_φ]
          refine integral_congr_ae (Eventually.of_forall fun v => by ring)
        have hχ1 : linTimeCutoff t = 1 := hχ_one t ⟨ht.1.le, ht.2.le⟩
        have hsq3 : (coeff (gn (φ k)) i t x - coeff g i t x) ^ 2 ≤
            3 * (linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2 +
            3 * (∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2 +
            3 * (∫ v, g t (x, v) * tail_fn v) ^ 2 := by
          rw [hχ1, one_mul, hde_gn, hde_g, ← hdiff_φ]
          set a := ∫ v, gn (φ k) t (x, v) * φR v
          set b := ∫ v, g t (x, v) * φR v
          set c := ∫ v, gn (φ k) t (x, v) * tail_fn v
          set d := ∫ v, g t (x, v) * tail_fn v
          nlinarith [sq_nonneg ((a - b) - c), sq_nonneg ((a - b) + d), sq_nonneg (c + d)]
        calc ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)
            ≤ ENNReal.ofReal (3 * (linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2 +
                3 * (∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2 +
                3 * (∫ v, g t (x, v) * tail_fn v) ^ 2) := ENNReal.ofReal_le_ofReal hsq3
          _ = 3 * ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2) +
              3 * ENNReal.ofReal ((∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2) +
              3 * ENNReal.ofReal ((∫ v, g t (x, v) * tail_fn v) ^ 2) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_mul (by norm_num)]
                norm_num
      have hgn_slice_le : (∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)) ≤ 1 := by
        have hb := hgn_bd_t (φ k) t ht01
        rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (hMp _).le)]
        exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one
      have htail1 := hcs_torus (gn (φ k) t) ((hgn_m (φ k)).comp (measurable_const.prodMk measurable_id))
        hgn_slice_le tail_fn htail_m htail_int
      have htail2 := hcs_torus (g t) (hgm.comp (measurable_const.prodMk measurable_id))
        (hg_slice t ht01) tail_fn htail_m htail_int
      calc (∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))
          ≤ ∫⁻ x : Torus3, (3 * ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2) +
              3 * ENNReal.ofReal ((∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2) +
              3 * ENNReal.ofReal ((∫ v, g t (x, v) * tail_fn v) ^ 2)) := lintegral_mono_ae hpt
        _ = 3 * (∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
            3 * (∫⁻ x : Torus3, ENNReal.ofReal ((∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2)) +
            3 * (∫⁻ x : Torus3, ENNReal.ofReal ((∫ v, g t (x, v) * tail_fn v) ^ 2)) := by
              have hm1 : Measurable (fun x : Torus3 => ENNReal.ofReal ((linTimeCutoff t *
                  ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) := by
                have hpr : Measurable (fun q : Torus3 × Vec3 => (gn (φ k) t (q.1, q.2) - g t (q.1, q.2)) * φR q.2) :=
                  ((((hgn_m (φ k)).comp (measurable_const.prodMk measurable_id)).sub
                    (hgm.comp (measurable_const.prodMk measurable_id))).mul (hφR_c.measurable.comp measurable_snd))
                exact ENNReal.measurable_ofReal.comp
                  ((measurable_const.mul hpr.stronglyMeasurable.integral_prod_right.measurable).pow_const 2)
              have hm2 : Measurable (fun x : Torus3 => ENNReal.ofReal ((∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2)) := by
                have hpr : Measurable (fun q : Torus3 × Vec3 => gn (φ k) t (q.1, q.2) * tail_fn q.2) :=
                  ((hgn_m (φ k)).comp (measurable_const.prodMk measurable_id)).mul (htail_m.comp measurable_snd)
                exact ENNReal.measurable_ofReal.comp (hpr.stronglyMeasurable.integral_prod_right.measurable.pow_const 2)
              have hm3 : Measurable (fun x : Torus3 => ENNReal.ofReal ((∫ v, g t (x, v) * tail_fn v) ^ 2)) := by
                have hpr : Measurable (fun q : Torus3 × Vec3 => g t (q.1, q.2) * tail_fn q.2) :=
                  (hgm.comp (measurable_const.prodMk measurable_id)).mul (htail_m.comp measurable_snd)
                exact ENNReal.measurable_ofReal.comp (hpr.stronglyMeasurable.integral_prod_right.measurable.pow_const 2)
              have hm1' : Measurable (fun x : Torus3 => 3 * ENNReal.ofReal ((linTimeCutoff t *
                  ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) := hm1.const_mul 3
              have hm12 : Measurable (fun x : Torus3 => 3 * ENNReal.ofReal ((linTimeCutoff t *
                  ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2) +
                  3 * ENNReal.ofReal ((∫ v, gn (φ k) t (x, v) * tail_fn v) ^ 2)) :=
                hm1'.add (hm2.const_mul 3)
              rw [lintegral_add_left hm12, lintegral_add_left hm1',
                lintegral_const_mul _ hm1, lintegral_const_mul _ hm2, lintegral_const_mul _ hm3]
        _ ≤ 3 * (∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
            3 * ENNReal.ofReal (∫ v, tail_fn v ^ 2 * M v) +
            3 * ENNReal.ofReal (∫ v, tail_fn v ^ 2 * M v) := by gcongr
        _ = 3 * (∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
            6 * ENNReal.ofReal (∫ v, tail_fn v ^ 2 * M v) := by ring
    have hGL_sub : (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
        ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) ≤
        ENNReal.ofReal (ε.toReal / 8) := by
      have hm_tx : Measurable (fun tx : ℝ × Torus3 => ENNReal.ofReal ((linTimeCutoff tx.1 *
          ∫ v, (gn (φ k) tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * φR v) ^ 2)) := by
        have hpr : Measurable (fun q : (ℝ × Torus3) × Vec3 =>
            (gn (φ k) q.1.1 (q.1.2, q.2) - g q.1.1 (q.1.2, q.2)) * φR q.2) :=
          (((hgn_m (φ k)).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
            (hgm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).mul
            (hφR_c.measurable.comp measurable_snd)
        exact ENNReal.measurable_ofReal.comp
          (((hχ_c.continuous.measurable.comp measurable_fst).mul
            hpr.stronglyMeasurable.integral_prod_right.measurable).pow_const 2)
      have hprod_eq : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : Torus3,
            ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) =
          ∫⁻ tx in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3),
            ENNReal.ofReal ((linTimeCutoff tx.1 * ∫ v, (gn (φ k) tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * φR v) ^ 2) := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
          lintegral_prod _ hm_tx.aemeasurable]
      have hmono_int : (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) ≤
          ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : Torus3,
            ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2) :=
        lintegral_mono_set (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact hmono_int.trans (hprod_eq ▸ hK k hk)
    calc (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))
        ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4),
            (3 * (∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t *
                ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
              6 * ENNReal.ofReal (∫ v, tail_fn v ^ 2 * M v)) :=
          setLIntegral_mono' measurableSet_Ioo hsplit_t
      _ = 3 * (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((linTimeCutoff t * ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) +
          (6 * ENNReal.ofReal (∫ v, tail_fn v ^ 2 * M v)) * volume (Ioo (1 / 4 : ℝ) (3 / 4)) := by
          have hm_inner : Measurable (fun t : ℝ => ∫⁻ x : Torus3, ENNReal.ofReal ((linTimeCutoff t *
              ∫ v, (gn (φ k) t (x, v) - g t (x, v)) * φR v) ^ 2)) := by
            have hpr : Measurable (fun q : (ℝ × Torus3) × Vec3 =>
                (gn (φ k) q.1.1 (q.1.2, q.2) - g q.1.1 (q.1.2, q.2)) * φR q.2) :=
              (((hgn_m (φ k)).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
                (hgm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).mul
                (hφR_c.measurable.comp measurable_snd)
            have hm_tx : Measurable (fun tx : ℝ × Torus3 => ENNReal.ofReal ((linTimeCutoff tx.1 *
                ∫ v, (gn (φ k) tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * φR v) ^ 2)) :=
              ENNReal.measurable_ofReal.comp
                (((hχ_c.continuous.measurable.comp measurable_fst).mul
                  hpr.stronglyMeasurable.integral_prod_right'.measurable).pow_const 2)
            exact hm_tx.lintegral_prod_right'
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm_inner,
            setLIntegral_const]
      _ ≤ 3 * ENNReal.ofReal (ε.toReal / 8) +
          (6 * ENNReal.ofReal (ε.toReal / 16)) * ENNReal.ofReal (1 / 2) := by
          have hvol : volume (Ioo (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 2) := by
            rw [Real.volume_Ioo]; norm_num
          rw [hvol]
          gcongr
      _ ≤ ε := by
          have hcalc : (3 : ℝ≥0∞) * ENNReal.ofReal (ε.toReal / 8) +
              (6 * ENNReal.ofReal (ε.toReal / 16)) * ENNReal.ofReal (1 / 2) =
              ENNReal.ofReal ((3 / 8 + 3 / 16) * ε.toReal) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          rw [hcalc]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_toReal hεtop)
  -- Step A: Lower bound `∑ i, ∫⁻ t in J, ∫⁻ x, ofReal (coeff g i t x ^ 2) ≥ ofReal (3 / 160)` on `J = Ioo (1/4) (5/8)`
  let J : Set ℝ := Ioo (1 / 4 : ℝ) (5 / 8)
  have hJ_sub : J ⊆ Ioo (1 / 4 : ℝ) (3 / 4) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hJ_sub01 : J ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcoeff_g_pos : ENNReal.ofReal (3 / 160) ≤
      ∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2) := by
    -- For each `k`, on `J`, `3/8 * (1 - 1/(φ k + 2)) ≤ 2 * (5 * ∑ i ∫⁻ coeff(gn)^2) + 2 * ∫⁻ dn^2/M`
    have hk_le (k : ℕ) :
        ENNReal.ofReal ((3 / 8 : ℝ) * (1 - (φ k + 2 : ℝ)⁻¹)) ≤
        20 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
        20 * (∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
          ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) +
        2 * ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹) := by
      have hLHS : ENNReal.ofReal ((3 / 8 : ℝ) * (1 - (φ k + 2 : ℝ)⁻¹)) ≤
          ∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2) := by
        have hvolJ : volume J = ENNReal.ofReal (3 / 8) := by
          unfold J; rw [Real.volume_Ioo]; norm_num
        have hconst : ENNReal.ofReal ((3 / 8 : ℝ) * (1 - (φ k + 2 : ℝ)⁻¹)) =
            ∫⁻ _t in J, ENNReal.ofReal (1 - (φ k + 2 : ℝ)⁻¹) := by
          rw [setLIntegral_const, hvolJ, ← ENNReal.ofReal_mul (by
            have : (φ k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith), mul_comm]
        rw [hconst]
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have hb := hgn_bd_t (φ k) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (hMp _).le)]
        exact ENNReal.ofReal_le_ofReal hb.2.1
      -- Split `gn^2 / M ≤ 2 * (P gn)^2 / M + 2 * dn^2 / M`
      have hsplit_gn : (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)) ≤
          10 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
          2 * (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
        have hpt (t : ℝ) (z : NearPhase) :
            ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2) ≤
            10 * (∑ i : Fin 5, ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2))) +
            2 * ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2) := by
          have h1 : gn (φ k) t z ^ 2 / M z.2 ≤
              2 * (linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 ^ 2 / M z.2) +
              2 * (dn (φ k) t z ^ 2 / M z.2) := by
            have hsum : gn (φ k) t z = linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 + dn (φ k) t z := by
              unfold dn; ring
            rw [hsum]
            have hsq : (linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 + dn (φ k) t z) ^ 2 ≤
                2 * linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 ^ 2 + 2 * dn (φ k) t z ^ 2 := by
              nlinarith [sq_nonneg (linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 - dn (φ k) t z)]
            exact (div_le_div_of_nonneg_right hsq (hMp z.2).le).trans_eq (by ring)
          have h2 : linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 ^ 2 / M z.2 ≤
              5 * ∑ i : Fin 5, coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2) := by
            unfold linProjLoc coeff
            have hcancel : ((∑ i : Fin 5, (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) *
                linBasis m0 temp u i z.2) * M z.2) ^ 2 / M z.2 =
                (∑ i : Fin 5, (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) *
                linBasis m0 temp u i z.2) ^ 2 * M z.2 := by
              field_simp [(hMp z.2).ne']
            rw [hcancel]
            have hcs5 : (∑ i : Fin 5, (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) *
                linBasis m0 temp u i z.2) ^ 2 ≤
                5 * ∑ i : Fin 5, ((∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) *
                linBasis m0 temp u i z.2) ^ 2 := by
              have hsq (aa : Fin 5 → ℝ) : (∑ i : Fin 5, aa i) ^ 2 ≤ 5 * ∑ i : Fin 5, aa i ^ 2 := by
                have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) (fun _ => (1 : ℝ)) aa
                simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_ofNat, mul_one] using h1
              exact hsq fun i => (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) * linBasis m0 temp u i z.2
            calc (∑ i : Fin 5, (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) * linBasis m0 temp u i z.2) ^ 2 * M z.2
                ≤ (5 * ∑ i : Fin 5, ((∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) * linBasis m0 temp u i z.2) ^ 2) * M z.2 :=
                  mul_le_mul_of_nonneg_right hcs5 (hMp z.2).le
              _ = 5 * ∑ i : Fin 5, (∫ w, gn (φ k) t (z.1, w) * linBasis m0 temp u i w) ^ 2 *
                    (linBasis m0 temp u i z.2 ^ 2 * M z.2) := by
                  rw [mul_assoc, Finset.sum_mul]
                  congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          have hcomb : gn (φ k) t z ^ 2 / M z.2 ≤
              10 * (∑ i : Fin 5, coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2)) +
              2 * (dn (φ k) t z ^ 2 / M z.2) := by linarith
          calc ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)
              ≤ ENNReal.ofReal (10 * (∑ i : Fin 5, coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2)) +
                  2 * (dn (φ k) t z ^ 2 / M z.2)) := ENNReal.ofReal_le_ofReal hcomb
            _ = 10 * (∑ i : Fin 5, ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2))) +
                2 * ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2) := by
                have hterm_nn (i : Fin 5) : 0 ≤ coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2) :=
                  mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hMp z.2).le)
                rw [ENNReal.ofReal_add
                    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hterm_nn i))
                    (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (hMp z.2).le)),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm_nn i),
                  ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        have hstep_t (t : ℝ) :
            (∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)) ≤
            10 * (∑ i : Fin 5, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
            2 * (∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
          have hm_i (i : Fin 5) : Measurable (fun z : NearPhase =>
              ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2))) :=
            ENNReal.measurable_ofReal.comp
              ((((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).comp (measurable_const.prodMk measurable_fst)).pow_const 2).mul
                ((((he_meas i).comp measurable_snd).pow_const 2).mul (hMm.comp measurable_snd)))
          have hm_dn_t : Measurable (fun z : NearPhase => ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) :=
            ENNReal.measurable_ofReal.comp
              ((((hdn_m (φ k)).comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd))
          have hterm_eq (i : Fin 5) :
              (∫⁻ z : NearPhase, ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2))) =
              ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2) := by
            rw [Measure.volume_eq_prod, lintegral_prod _ (hm_i i).aemeasurable]
            refine lintegral_congr fun x => ?_
            have heq : (fun v : Vec3 => ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2 * (linBasis m0 temp u i v ^ 2 * M v))) =
                fun v => ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2) * ENNReal.ofReal (linBasis m0 temp u i v ^ 2 * M v) := by
              funext v; rw [ENNReal.ofReal_mul (sq_nonneg _)]
            have hm_bas : Measurable (fun v : Vec3 => ENNReal.ofReal (linBasis m0 temp u i v ^ 2 * M v)) :=
              ENNReal.measurable_ofReal.comp (((he_meas i).pow_const 2).mul hMm)
            change (∫⁻ v : Vec3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2 * (linBasis m0 temp u i v ^ 2 * M v))) = _
            rw [heq, lintegral_const_mul _ hm_bas,
              ← ofReal_integral_eq_lintegral_ofReal (he2M_int i)
                (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hMp v).le),
              he2M_val i, ENNReal.ofReal_one, mul_one]
          calc (∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2))
              ≤ ∫⁻ z : NearPhase, (10 * (∑ i : Fin 5, ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 *
                  (linBasis m0 temp u i z.2 ^ 2 * M z.2))) +
                  2 * ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := lintegral_mono (hpt t)
            _ = 10 * (∑ i : Fin 5, ∫⁻ z : NearPhase, ENNReal.ofReal (coeff (gn (φ k)) i t z.1 ^ 2 *
                  (linBasis m0 temp u i z.2 ^ 2 * M z.2))) +
                2 * (∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
                rw [lintegral_add_right _ (hm_dn_t.const_mul 2),
                  lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm_i i),
                  lintegral_finsetSum _ (fun i _ => hm_i i),
                  lintegral_const_mul _ hm_dn_t]
            _ = 10 * (∑ i : Fin 5, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
                2 * (∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
                rw [Finset.sum_congr rfl fun i _ => hterm_eq i]
        have hm_ci (i : Fin 5) : Measurable (fun t : ℝ => ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) := by
          have hm_tx : Measurable (fun tx : ℝ × Torus3 => ENNReal.ofReal (coeff (gn (φ k)) i tx.1 tx.2 ^ 2)) :=
            ENNReal.measurable_ofReal.comp ((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).pow_const 2)
          exact hm_tx.lintegral_prod_right'
        have hm_dn_all : Measurable (fun t : ℝ => ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
          have hm_tz : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal (dn (φ k) p.1 p.2 ^ 2 / M p.2.2)) :=
            ENNReal.measurable_ofReal.comp (((hdn_m (φ k)).pow_const 2).div (hMm.comp measurable_snd.snd))
          exact hm_tz.lintegral_prod_right'
        calc (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2))
            ≤ ∫⁻ t in J, (10 * (∑ i : Fin 5, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
                2 * (∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2))) :=
              lintegral_mono hstep_t
          _ = 10 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
              2 * (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) := by
              rw [lintegral_add_right _ (hm_dn_all.const_mul 2),
                lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm_ci i),
                lintegral_finsetSum _ (fun i _ => hm_ci i),
                lintegral_const_mul _ hm_dn_all]
      -- Bound `coeff(gn)^2 ≤ 2 * coeff(g)^2 + 2 * (coeff(gn) - coeff(g))^2`
      have htri (i : Fin 5) :
          (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) ≤
          2 * (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
          2 * (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
        have hstep (t : ℝ) :
            (∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) ≤
            2 * (∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
            2 * (∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
          have h1 (x : Torus3) : ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2) ≤
              2 * ENNReal.ofReal (coeff g i t x ^ 2) +
              2 * ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2) := by
            have hsq : coeff (gn (φ k)) i t x ^ 2 ≤
                2 * coeff g i t x ^ 2 + 2 * (coeff (gn (φ k)) i t x - coeff g i t x) ^ 2 := by
              nlinarith [sq_nonneg (coeff (gn (φ k)) i t x - 2 * coeff g i t x)]
            calc ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)
                ≤ ENNReal.ofReal (2 * coeff g i t x ^ 2 + 2 * (coeff (gn (φ k)) i t x - coeff g i t x) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hsq
              _ = 2 * ENNReal.ofReal (coeff g i t x ^ 2) +
                  2 * ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2) := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity),
                    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          have hmA : Measurable (fun x : Torus3 => ENNReal.ofReal (coeff g i t x ^ 2)) :=
            ENNReal.measurable_ofReal.comp (((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).pow_const 2)
          have hmB : Measurable (fun x : Torus3 => ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) :=
            ENNReal.measurable_ofReal.comp
              (((((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).comp (measurable_const.prodMk measurable_id)).sub
                ((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)))).pow_const 2)
          calc (∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2))
              ≤ ∫⁻ x : Torus3, (2 * ENNReal.ofReal (coeff g i t x ^ 2) +
                  2 * ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := lintegral_mono h1
            _ = 2 * (∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
                2 * (∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
                rw [lintegral_add_right _ (hmB.const_mul 2), lintegral_const_mul _ hmA, lintegral_const_mul _ hmB]
        have hmA' : Measurable (fun t : ℝ => ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) := by
          have hm_tx : Measurable (fun tx : ℝ × Torus3 => ENNReal.ofReal (coeff g i tx.1 tx.2 ^ 2)) :=
            ENNReal.measurable_ofReal.comp ((hcoeff_m g hgm i).pow_const 2)
          exact hm_tx.lintegral_prod_right'
        have hmB' : Measurable (fun t : ℝ => ∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
          have hm_tx : Measurable (fun tx : ℝ × Torus3 =>
              ENNReal.ofReal ((coeff (gn (φ k)) i tx.1 tx.2 - coeff g i tx.1 tx.2) ^ 2)) :=
            ENNReal.measurable_ofReal.comp
              (((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).sub (hcoeff_m g hgm i)).pow_const 2)
          exact hm_tx.lintegral_prod_right'
        calc (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2))
            ≤ ∫⁻ t in J, (2 * (∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
                2 * (∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))) := lintegral_mono hstep
          _ = 2 * (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
              2 * (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
              rw [lintegral_add_right _ (hmB'.const_mul 2), lintegral_const_mul _ hmA', lintegral_const_mul _ hmB']
          _ ≤ 2 * (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
              2 * (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
                ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
              exact add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono_set hJ_sub))
      -- Bound `∫⁻ t in J, ∫⁻ z, ofReal (dn^2 / M) ≤ ofReal (δ⁻¹ * (2 * cgap * (φ k + 2))⁻¹)`
      have hdn_J : (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) ≤
          ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹) := by
        have hstep (t : ℝ) (z : NearPhase) :
            ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2) ≤
            ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ δ⁻¹ * nu M z.2 := by
            rw [inv_mul_eq_div, one_le_div hδ]; exact hν_lo z.2
          have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (dn (φ k) t z)) (hMp z.2).le)
          linarith [show δ⁻¹ * nu M z.2 * (dn (φ k) t z ^ 2 / M z.2) =
              δ⁻¹ * (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) by ring]
        have hm_nu_dn : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal (nu M p.2.2 * dn (φ k) p.1 p.2 ^ 2 / M p.2.2)) :=
          ENNReal.measurable_ofReal.comp
            (((hν_meas.comp measurable_snd.snd).mul ((hdn_m (φ k)).pow_const 2)).div (hMm.comp measurable_snd.snd))
        calc (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2))
            ≤ ∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) :=
              lintegral_mono fun t => lintegral_mono fun z => hstep t z
          _ = ENNReal.ofReal δ⁻¹ * ∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) := by
              have hin (t : ℝ) : (∫⁻ z : NearPhase, ENNReal.ofReal δ⁻¹ *
                  ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2)) =
                  ENNReal.ofReal δ⁻¹ * ∫⁻ z : NearPhase, ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) := by
                have hm_z : Measurable (fun z : NearPhase =>
                    ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2)) :=
                  ENNReal.measurable_ofReal.comp
                    (((hν_meas.comp measurable_snd).mul
                      (((hdn_m (φ k)).comp (measurable_const.prodMk measurable_id)).pow_const 2)).div
                      (hMm.comp measurable_snd))
                exact lintegral_const_mul (ENNReal.ofReal δ⁻¹) hm_z
              have hm_t : Measurable (fun t : ℝ => ∫⁻ z : NearPhase,
                  ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2)) := by
                have hraw := hm_nu_dn.lintegral_prod_right' (ν := (volume : Measure NearPhase))
                dsimp only at hraw
                exact hraw
              rw [lintegral_congr hin, lintegral_const_mul _ hm_t]
          _ ≤ ENNReal.ofReal δ⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
                ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set hJ_sub01) bot_le
          _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal ((2 * cgap * (φ k + 2 : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_left (hdiss_and_Sn (φ k)).1 bot_le
          _ = ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹) :=
              (ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)).symm
      have hsum_tri : (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) ≤
          2 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
          2 * (∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) := by
        calc (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2))
            ≤ ∑ i : Fin 5, (2 * (∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
                2 * (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
                  ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))) :=
              Finset.sum_le_sum fun i _ => htri i
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc ENNReal.ofReal ((3 / 8 : ℝ) * (1 - (φ k + 2 : ℝ)⁻¹))
          ≤ 10 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff (gn (φ k)) i t x ^ 2)) +
            2 * (∫⁻ t in J, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) :=
            hLHS.trans hsplit_gn
        _ ≤ 10 * (2 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
              2 * (∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
                ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))) +
            2 * ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹) :=
            add_le_add (mul_le_mul' le_rfl hsum_tri) (mul_le_mul' le_rfl hdn_J)
        _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc]; norm_num
    -- Pass to limit `k → ∞`!
    have hlimL : Tendsto (fun k : ℕ => ENNReal.ofReal ((3 / 8 : ℝ) * (1 - (φ k + 2 : ℝ)⁻¹)))
        atTop (𝓝 (ENNReal.ofReal (3 / 8))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun k : ℕ => ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [sub_zero, mul_one] using (hone.sub hinv).const_mul (3 / 8 : ℝ)
    have hlimR : Tendsto (fun k : ℕ =>
          20 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) +
          20 * (∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) +
          2 * ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹))
        atTop (𝓝 (20 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)))) := by
      have hsum0 : Tendsto (fun k : ℕ => ∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
          ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin 5)) fun i _ => hcoeff_conv i
      have hdn0 : Tendsto (fun k : ℕ => ENNReal.ofReal (δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hinv : Tendsto (fun k : ℕ => ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        have hrew : (fun k : ℕ => δ⁻¹ * (2 * cgap * (φ k + 2 : ℝ))⁻¹) =
            fun k => (δ⁻¹ * (2 * cgap)⁻¹) * ((φ k : ℝ) + 2)⁻¹ := by
          funext k; rw [mul_inv (2 * cgap), mul_assoc]
        rw [hrew]
        simpa only [mul_zero] using hinv.const_mul (δ⁻¹ * (2 * cgap)⁻¹)
      have h20 := ENNReal.Tendsto.const_mul (a := (20 : ℝ≥0∞)) hsum0 (Or.inr ENNReal.ofNat_ne_top)
      have h2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hdn0 (Or.inr ENNReal.ofNat_ne_top)
      have hconst : Tendsto (fun _ : ℕ =>
          20 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2))) atTop
          (𝓝 (20 * (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)))) :=
        tendsto_const_nhds
      simpa only [mul_zero, add_zero] using (hconst.add h20).add h2
    have h20_ge := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hk_le)
    have hmul20 : (20 : ℝ≥0∞) * ENNReal.ofReal (3 / 160) = ENNReal.ofReal (3 / 8) := by
      rw [show (20 : ℝ≥0∞) = ENNReal.ofReal 20 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← hmul20] at h20_ge
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (20 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h20_ge
  -- Step B: `g = P_loc g` a.e. on `Ioo (1/4) (3/4) × NearPhase`
  let dg : ℝ → NearPhase → ℝ := fun t z => g t z - linProjLoc m0 temp u (fun w => g t (z.1, w)) z.2
  have hdg_m : Measurable (Function.uncurry dg) := by
    have hP_m : Measurable (fun p : ℝ × NearPhase =>
        linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2) := by
      unfold linProjLoc
      refine (Finset.measurable_sum _ fun i _ => ?_).mul (hMm.comp measurable_snd.snd)
      exact ((hcoeff_m g hgm i).comp (measurable_fst.prodMk measurable_snd.fst)).mul ((he_meas i).comp measurable_snd.snd)
    exact hgm.sub hP_m
  have hdg_zero : ∀ᵐ p : ℝ × NearPhase ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume),
      dg p.1 p.2 = 0 := by
    have hQm : Measurable (fun p : ℝ × NearPhase => Real.sqrt (M p.2.2)) := hMm.sqrt.comp measurable_snd.snd
    -- `F / √M` is in `L²(μ01)` when the `L²(M⁻¹)` slices of `F` are uniformly bounded
    have hL2_of (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) (C : ℝ≥0∞) (hC : C < ⊤)
        (hb : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2)) ≤ C) :
        MemLp (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
      have hFm : Measurable (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) := hF.div hQm
      rw [memLp_two_iff_integrable_sq hFm.aestronglyMeasurable]
      refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hm1 : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖) :=
        ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hFm.pow_const 2))
      change (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) < ⊤
      rw [lintegral_prod _ hm1.aemeasurable]
      have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ‖(F t z / Real.sqrt (M z.2)) ^ 2‖) ≤
          ∫⁻ _t in Ioo (0 : ℝ) 1, C := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hb t ht)
        rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (hMp z.2).le]
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Ioo]
      simpa using hC
    -- Cauchy–Schwarz in `L²`
    have hCS (μ : Measure (ℝ × NearPhase)) (a b : ℝ × NearPhase → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
        |∫ p, a p * b p ∂μ| ≤ Real.sqrt (∫ p, a p ^ 2 ∂μ) * Real.sqrt (∫ p, b p ^ 2 ∂μ) := by
      have hn (c : ℝ × NearPhase → ℝ) (hc : MemLp c 2 μ) : ‖hc.toLp c‖ = Real.sqrt (∫ p, c p ^ 2 ∂μ) := by
        have hsq : ‖hc.toLp c‖ ^ 2 = ∫ p, c p ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hc.coeFn_toLp] with p hp
          rw [hp, RCLike.inner_apply, conj_trivial, ← sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hin : inner ℝ (ha.toLp a) (hb.toLp b) = ∫ p, a p * b p ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hcs := abs_real_inner_le_norm (ha.toLp a) (hb.toLp b)
      rwa [hin, hn a ha, hn b hb] at hcs
    -- Pairings with a fixed `L²` function vanish when the squared norms tend to zero
    have hvanish (ψ : ℝ × NearPhase → ℝ) (hψ : MemLp ψ 2 μ01) (Fk : ℕ → ℝ → NearPhase → ℝ)
        (hFm : ∀ k, Measurable (Function.uncurry (Fk k)))
        (hL2k : ∀ k, MemLp (fun p : ℝ × NearPhase => Fk k p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01)
        (hlin : Tendsto (fun k => ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
          ENNReal.ofReal (Fk k t z ^ 2 / M z.2)) atTop (𝓝 0)) :
        Tendsto (fun k => ∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) atTop (𝓝 0) := by
      have hsq (k : ℕ) : (∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2 ∂μ01) =
          (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (Fk k t z ^ 2 / M z.2)).toReal := by
        have hFkm : Measurable (fun p : ℝ × NearPhase => Fk k p.1 p.2 / Real.sqrt (M p.2.2)) := (hFm k).div hQm
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => sq_nonneg _)
          (hFkm.pow_const 2).aestronglyMeasurable]
        congr 1
        have h1 : (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ((Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2)
            ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) =
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ((Fk k t z / Real.sqrt (M z.2)) ^ 2) :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp (hFkm.pow_const 2)).aemeasurable
        refine h1.trans (lintegral_congr fun t => lintegral_congr fun z => ?_)
        rw [div_pow, Real.sq_sqrt (hMp z.2).le]
      have hlim : Tendsto (fun k => Real.sqrt (∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2 ∂μ01) *
          Real.sqrt (∫ p, ψ p ^ 2 ∂μ01)) atTop (𝓝 0) := by
        simp only [hsq]
        have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlin
        have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).mul_const (Real.sqrt (∫ p, ψ p ^ 2 ∂μ01))
        simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul] using h2
      refine squeeze_zero_norm (fun k => ?_) hlim
      rw [Real.norm_eq_abs]
      exact hCS μ01 _ ψ (hL2k k) hψ
    -- Slice bound for the local projection with coefficients `c`
    have hPslice (c : Fin 5 → Torus3 → ℝ) (hcm : ∀ i, Measurable (c i)) :
        (∫⁻ z : NearPhase, ENNReal.ofReal
          (((∑ i : Fin 5, c i z.1 * linBasis m0 temp u i z.2) * M z.2) ^ 2 / M z.2)) ≤
          5 * ∑ i : Fin 5, ∫⁻ x : Torus3, ENNReal.ofReal (c i x ^ 2) := by
      have h5 (a : Fin 5 → ℝ) : (∑ i, a i) ^ 2 ≤ 5 * ∑ i, a i ^ 2 := by
        simp only [Fin.sum_univ_five]
        nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3), sq_nonneg (a 0 - a 4),
          sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4), sq_nonneg (a 2 - a 3),
          sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]
      have hpt (z : NearPhase) : ENNReal.ofReal
          (((∑ i : Fin 5, c i z.1 * linBasis m0 temp u i z.2) * M z.2) ^ 2 / M z.2) ≤
          5 * ∑ i : Fin 5, ENNReal.ofReal (c i z.1 ^ 2) * ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2) := by
        have h1 : ((∑ i : Fin 5, c i z.1 * linBasis m0 temp u i z.2) * M z.2) ^ 2 / M z.2 ≤
            5 * ∑ i : Fin 5, c i z.1 ^ 2 * (linBasis m0 temp u i z.2 ^ 2 * M z.2) := by
          have h2 (s : ℝ) : (s * M z.2) ^ 2 / M z.2 = s ^ 2 * M z.2 := by
            have hne := (hMp z.2).ne'
            field_simp
          rw [h2]
          refine (mul_le_mul_of_nonneg_right (h5 fun i => c i z.1 * linBasis m0 temp u i z.2) (hMp z.2).le).trans_eq ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hMp z.2).le))]
        congr 1
        · norm_num
        · exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (sq_nonneg _)
      have hcm' (i : Fin 5) : Measurable (fun x : Torus3 => ENNReal.ofReal (c i x ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hcm i).pow_const 2)
      have hem (i : Fin 5) : Measurable (fun v : Vec3 => ENNReal.ofReal (linBasis m0 temp u i v ^ 2 * M v)) :=
        ENNReal.measurable_ofReal.comp (((he_meas i).pow_const 2).mul hMm)
      have hone (i : Fin 5) : (∫⁻ v : Vec3, ENNReal.ofReal (linBasis m0 temp u i v ^ 2 * M v)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (he2M_int i)
          (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hMp v).le), he2M_val i, ENNReal.ofReal_one]
      have hmz (i : Fin 5) : Measurable (fun z : NearPhase =>
          ENNReal.ofReal (c i z.1 ^ 2) * ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2)) :=
        ((hcm' i).comp measurable_fst).mul ((hem i).comp measurable_snd)
      have hprod (i : Fin 5) : (∫⁻ z : NearPhase,
          ENNReal.ofReal (c i z.1 ^ 2) * ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2)) =
          ∫⁻ x : Torus3, ENNReal.ofReal (c i x ^ 2) := by
        have h1 : (∫⁻ z : Torus3 × Vec3,
            ENNReal.ofReal (c i z.1 ^ 2) * ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2)
            ∂((volume : Measure Torus3).prod (volume : Measure Vec3))) =
            (∫⁻ x : Torus3, ENNReal.ofReal (c i x ^ 2)) *
              ∫⁻ v : Vec3, ENNReal.ofReal (linBasis m0 temp u i v ^ 2 * M v) :=
          lintegral_prod_mul (hcm' i).aemeasurable (hem i).aemeasurable
        rw [hone i, mul_one] at h1
        exact h1
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmz i),
        lintegral_finsetSum _ (fun i _ => hmz i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hprod i
    -- Measurability and `L²` bound of the local projection
    have hPm (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) :
        Measurable (Function.uncurry fun (t : ℝ) (z : NearPhase) =>
          linProjLoc m0 temp u (fun w => F t (z.1, w)) z.2) := by
      change Measurable (fun p : ℝ × NearPhase =>
        (∑ i : Fin 5, coeff F i p.1 p.2.1 * linBasis m0 temp u i p.2.2) * M p.2.2)
      exact (Finset.measurable_sum _ fun i _ =>
        ((hcoeff_m F hF i).comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((he_meas i).comp measurable_snd.snd)).mul (hMm.comp measurable_snd.snd)
    have hP_L2 (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F))
        (hb : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2)) ≤ 1) :
        MemLp (fun p : ℝ × NearPhase =>
          linProjLoc m0 temp u (fun w => F p.1 (p.2.1, w)) p.2.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
      refine hL2_of (fun t z => linProjLoc m0 temp u (fun w => F t (z.1, w)) z.2) (hPm F hF) 25
        ENNReal.ofNat_lt_top fun t ht => ?_
      refine (hPslice (fun i => coeff F i t)
        (fun i => (hcoeff_m F hF i).comp (measurable_const.prodMk measurable_id))).trans ?_
      have hle1 (i : Fin 5) : (∫⁻ x : Torus3, ENNReal.ofReal (coeff F i t x ^ 2)) ≤ 1 := by
        have h := hcs_torus (F t) (hF.comp (measurable_const.prodMk measurable_id)) (hb t ht)
          (linBasis m0 temp u i) (he_meas i) (he2M_int i)
        rw [he2M_val i, ENNReal.ofReal_one] at h
        exact h
      calc (5 : ℝ≥0∞) * ∑ i : Fin 5, ∫⁻ x : Torus3, ENNReal.ofReal (coeff F i t x ^ 2)
          ≤ 5 * ∑ _i : Fin 5, (1 : ℝ≥0∞) := mul_le_mul_right (Finset.sum_le_sum fun i _ => hle1 i) 5
        _ = 25 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            norm_num
    -- The `L²` members used below
    have hgn1 (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        (∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)) ≤ 1 := by
      have hb := hgn_bd_t (φ k) t ⟨ht.1.le, ht.2.le⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hb.1
        (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp z.2).le)]
      exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one
    have hg1 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        (∫⁻ z : NearPhase, ENNReal.ofReal (g t z ^ 2 / M z.2)) ≤ 1 := hg_slice t ⟨ht.1.le, ht.2.le⟩
    have hg_L2 := hL2_of g hgm 1 ENNReal.one_lt_top hg1
    have hPg_L2 := hP_L2 g hgm hg1
    have hgn_L2 (k : ℕ) := hL2_of (gn (φ k)) (hgn_m (φ k)) 1 ENNReal.one_lt_top (hgn1 k)
    have hPgn_L2 (k : ℕ) := hP_L2 (gn (φ k)) (hgn_m (φ k)) (hgn1 k)
    have hdn_L2 (k : ℕ) : MemLp (fun p : ℝ × NearPhase => dn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
      (memLp_congr_ae (Eventually.of_forall fun p => (sub_div _ _ _).symm)).mp ((hgn_L2 k).sub (hPgn_L2 k))
    have hdg_L2 : MemLp (fun p : ℝ × NearPhase => dg p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
      (memLp_congr_ae (Eventually.of_forall fun p => (sub_div _ _ _).symm)).mp (hg_L2.sub hPg_L2)
    -- Cut-off to `Ioo (1/4) (3/4)` in time
    let cut : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun F t z =>
      if t ∈ Ioo (1 / 4 : ℝ) (3 / 4) then F t z else 0
    have hcut_m (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) :
        Measurable (Function.uncurry (cut F)) :=
      Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hF measurable_const
    have hcut_pos (F : ℝ → NearPhase → ℝ) {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (z : NearPhase) :
        cut F t z = F t z := if_pos ht
    have hcut_neg (F : ℝ → NearPhase → ℝ) {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) (z : NearPhase) :
        cut F t z = 0 := if_neg ht
    have hcut_L2 (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F))
        (h : MemLp (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01) :
        MemLp (fun p : ℝ × NearPhase => cut F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
      have hm : Measurable (fun p : ℝ × NearPhase => cut F p.1 p.2 / Real.sqrt (M p.2.2)) :=
        (hcut_m F hF).div hQm
      refine h.mono hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      by_cases hp : p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
      · rw [hcut_pos F hp]
      · rw [hcut_neg F hp, zero_div, norm_zero]; exact norm_nonneg _
    -- Test function `ψ(t, z) = 1_{Ioo (1/4) (3/4)}(t) * dg t z / √(M z.2)`
    let ψ : ℝ × NearPhase → ℝ := fun p => cut dg p.1 p.2 / Real.sqrt (M p.2.2)
    have hψ_L2 : MemLp ψ 2 μ01 := hcut_L2 dg hdg_m hdg_L2
    have hψ_neg (p : ℝ × NearPhase) (hp : p.1 ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : ψ p = 0 := by
      change cut dg p.1 p.2 / Real.sqrt (M p.2.2) = 0
      rw [hcut_neg dg hp, zero_div]
    -- Difference of the projections
    let Pd : ℕ → ℝ → NearPhase → ℝ := fun k t z =>
      linProjLoc m0 temp u (fun w => gn (φ k) t (z.1, w)) z.2 - linProjLoc m0 temp u (fun w => g t (z.1, w)) z.2
    have hPd_m (k : ℕ) : Measurable (Function.uncurry (Pd k)) :=
      (hPm (gn (φ k)) (hgn_m (φ k))).sub (hPm g hgm)
    have hPd_L2 (k : ℕ) : MemLp (fun p : ℝ × NearPhase => cut (Pd k) p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
      hcut_L2 (Pd k) (hPd_m k)
        ((memLp_congr_ae (Eventually.of_forall fun p => (sub_div _ _ _).symm)).mp ((hPgn_L2 k).sub hPg_L2))
    have hdn_lin : Tendsto (fun k => ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
        ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) atTop (𝓝 0) := by
      have hle (k : ℕ) : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2)) ≤
          ENNReal.ofReal δ⁻¹ * ENNReal.ofReal ((2 * cgap * (φ k + 2 : ℝ))⁻¹) := by
        have hstep (t : ℝ) (z : NearPhase) : ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2) ≤
            ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ δ⁻¹ * nu M z.2 := by rw [inv_mul_eq_div, one_le_div hδ]; exact hν_lo z.2
          have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (dn (φ k) t z)) (hMp z.2).le)
          rw [one_mul] at h2
          exact h2.trans_eq (by ring)
        calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (dn (φ k) t z ^ 2 / M z.2))
            ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
                ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) :=
              lintegral_mono fun t => lintegral_mono fun z => hstep t z
          _ = ENNReal.ofReal δ⁻¹ * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
                ENNReal.ofReal (nu M z.2 * dn (φ k) t z ^ 2 / M z.2) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun t => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := mul_le_mul_right (hdiss_and_Sn (φ k)).1 _
      have hinv : Tendsto (fun k : ℕ => (2 * cgap * (φ k + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
          (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal δ⁻¹) (ENNReal.tendsto_ofReal hinv)
        (Or.inr ENNReal.ofReal_ne_top)
      rw [ENNReal.ofReal_zero, mul_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hle
    have hPd_lin : Tendsto (fun k => ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
        ENNReal.ofReal (cut (Pd k) t z ^ 2 / M z.2)) atTop (𝓝 0) := by
      have hle (k : ℕ) : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (cut (Pd k) t z ^ 2 / M z.2)) ≤
          5 * ∑ i : Fin 5, ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2) := by
        let H : ℝ → ℝ≥0∞ := fun t => 5 * ∑ i : Fin 5, ∫⁻ x : Torus3,
          ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)
        have hslice (t : ℝ) : (∫⁻ z : NearPhase, ENNReal.ofReal (cut (Pd k) t z ^ 2 / M z.2)) ≤
            (Ioo (1 / 4 : ℝ) (3 / 4)).indicator H t := by
          by_cases ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
          · rw [Set.indicator_of_mem ht]
            have hval (z : NearPhase) : cut (Pd k) t z =
                (∑ i : Fin 5, (coeff (gn (φ k)) i t z.1 - coeff g i t z.1) * linBasis m0 temp u i z.2) * M z.2 := by
              rw [hcut_pos (Pd k) ht]
              change (∑ i : Fin 5, coeff (gn (φ k)) i t z.1 * linBasis m0 temp u i z.2) * M z.2 -
                (∑ i : Fin 5, coeff g i t z.1 * linBasis m0 temp u i z.2) * M z.2 = _
              rw [← sub_mul, ← Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
            simp only [hval]
            exact hPslice (fun i x => coeff (gn (φ k)) i t x - coeff g i t x) fun i =>
              ((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).comp (measurable_const.prodMk measurable_id)).sub
                ((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id))
          · rw [Set.indicator_of_notMem ht]
            simp only [hcut_neg (Pd k) ht, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
              ENNReal.ofReal_zero, lintegral_zero, le_refl]
        have hm_ci (i : Fin 5) : Measurable (fun t : ℝ => ∫⁻ x : Torus3,
            ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) :=
          Measurable.lintegral_prod_right (f := fun (t : ℝ) (x : Torus3) =>
              ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2))
            (ENNReal.measurable_ofReal.comp
              (((hcoeff_m (gn (φ k)) (hgn_m (φ k)) i).sub (hcoeff_m g hgm i)).pow_const 2))
        calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (cut (Pd k) t z ^ 2 / M z.2))
            ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (Ioo (1 / 4 : ℝ) (3 / 4)).indicator H t := lintegral_mono hslice
          _ ≤ ∫⁻ t, (Ioo (1 / 4 : ℝ) (3 / 4)).indicator H t := setLIntegral_le_lintegral _ _
          _ = ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), H t := lintegral_indicator measurableSet_Ioo _
          _ = _ := by
              change (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), 5 * ∑ i : Fin 5, ∫⁻ x : Torus3,
                ENNReal.ofReal ((coeff (gn (φ k)) i t x - coeff g i t x) ^ 2)) = _
              rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_finsetSum _ (fun i _ => hm_ci i)]
      have h1 := ENNReal.Tendsto.const_mul (a := (5 : ℝ≥0∞))
        (tendsto_finsetSum (Finset.univ : Finset (Fin 5)) fun i _ => hcoeff_conv i) (Or.inr ENNReal.ofNat_ne_top)
      rw [Finset.sum_const_zero, mul_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hle
    have hdn_to_0 := hvanish ψ hψ_L2 (fun k => dn (φ k)) (fun k => hdn_m (φ k)) hdn_L2 hdn_lin
    have hPd_to_0 := hvanish ψ hψ_L2 (fun k => cut (Pd k)) (fun k => hcut_m (Pd k) (hPd_m k)) hPd_L2 hPd_lin
    -- `∫ ψ² = lim ∫ ((gn - P g)/√M) ψ = lim (∫ (dn/√M) ψ + ∫ ((P gn - P g)/√M) ψ) = 0`
    have hψ_sq_zero : (∫ p : ℝ × NearPhase, ψ p ^ 2 ∂μ01) = 0 := by
      have hintg : Integrable (fun p : ℝ × NearPhase => (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p) μ01 :=
        hg_L2.integrable_mul hψ_L2
      have hintP : Integrable (fun p : ℝ × NearPhase =>
          (linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2 / Real.sqrt (M p.2.2)) * ψ p) μ01 :=
        hPg_L2.integrable_mul hψ_L2
      have hintgn (k : ℕ) : Integrable (fun p : ℝ × NearPhase =>
          (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p) μ01 := (hgn_L2 k).integrable_mul hψ_L2
      have hintdn (k : ℕ) : Integrable (fun p : ℝ × NearPhase =>
          (dn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p) μ01 := (hdn_L2 k).integrable_mul hψ_L2
      have hintPd (k : ℕ) : Integrable (fun p : ℝ × NearPhase =>
          (cut (Pd k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p) μ01 := (hPd_L2 k).integrable_mul hψ_L2
      have hlim1 := (hweak ψ hψ_L2).sub (tendsto_const_nhds (x := ∫ p : ℝ × NearPhase,
        (linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) (f := atTop))
      have hlim2 := hdn_to_0.add hPd_to_0
      rw [add_zero] at hlim2
      have hseq (k : ℕ) : (∫ p : ℝ × NearPhase, (dn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) +
          (∫ p : ℝ × NearPhase, (cut (Pd k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) =
          (∫ p : ℝ × NearPhase, (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) -
          ∫ p : ℝ × NearPhase,
            (linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01 := by
        rw [← integral_add (hintdn k) (hintPd k), ← integral_sub (hintgn k) hintP]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
        · have hc : cut (Pd k) p.1 p.2 = linProjLoc m0 temp u (fun w => gn (φ k) p.1 (p.2.1, w)) p.2.2 -
              linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2 := hcut_pos (Pd k) hp p.2
          have hd : dn (φ k) p.1 p.2 = gn (φ k) p.1 p.2 -
              linProjLoc m0 temp u (fun w => gn (φ k) p.1 (p.2.1, w)) p.2.2 := rfl
          simp only [hc, hd]
          ring
        · simp only [hψ_neg p hp, mul_zero, add_zero, sub_zero]
      have hval : (∫ p : ℝ × NearPhase, (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) -
          (∫ p : ℝ × NearPhase,
            (linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) =
          ∫ p : ℝ × NearPhase, ψ p ^ 2 ∂μ01 := by
        rw [← integral_sub hintg hintP]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
        · have hψp : ψ p = (g p.1 p.2 - linProjLoc m0 temp u (fun w => g p.1 (p.2.1, w)) p.2.2) /
              Real.sqrt (M p.2.2) := congrArg (· / Real.sqrt (M p.2.2)) (hcut_pos dg hp p.2)
          simp only [hψp]
          ring
        · simp only [hψ_neg p hp, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [← hval]
      exact tendsto_nhds_unique hlim1 (hlim2.congr hseq)
    have hψ_ae0 : ∀ᵐ p : ℝ × NearPhase ∂μ01, ψ p ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hψ_L2.integrable_sq).mp hψ_sq_zero
    have hmono_μ : (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume : Measure NearPhase) ≤ μ01 :=
      Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) le_rfl) le_rfl
    have h1 := Measure.absolutelyContinuous_of_le hmono_μ hψ_ae0
    have hae_in : ∀ᵐ p : ℝ × NearPhase ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume),
        p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact Eventually.of_forall fun _ => ht)
    filter_upwards [h1, hae_in] with p hp0 hpin
    have hψ0 : ψ p = 0 := (pow_eq_zero_iff two_ne_zero).mp hp0
    have hψp : ψ p = dg p.1 p.2 / Real.sqrt (M p.2.2) :=
      congrArg (· / Real.sqrt (M p.2.2)) (hcut_pos dg hpin p.2)
    rw [hψp, div_eq_zero_iff] at hψ0
    exact hψ0.resolve_right (Real.sqrt_pos.mpr (hMp p.2.2)).ne'
  -- Step C: Free transport `g (t + 1/16) (shift3D (1/16) z) = g t z` a.e. on `J × NearPhase`
  let s0 : ℝ := 1 / 16
  have hs0_pos : 0 < s0 := by unfold s0; norm_num
  have htrans_ae : ∀ᵐ p : ℝ × NearPhase ∂((volume.restrict J).prod volume),
      g (p.1 + s0) (@v_shift3D β s0 p.2) = g p.1 p.2 := by
    have hJm : MeasurableSet J := measurableSet_Ioo
    have hs0v : s0 = 1 / 16 := rfl
    have hsm (sv : Stretch) (r : ℝ) : Measurable (fun z : NearPhase => @v_shift3D sv r z) := ((@v_near_shift_mp sv) r).measurable
    have hQm : Measurable (fun p : ℝ × NearPhase => Real.sqrt (M p.2.2)) := hMm.sqrt.comp measurable_snd.snd
    -- `F / √M` is in `L²(μ01)` when the `L²(M⁻¹)` slices of `F` are uniformly bounded
    have hL2_of (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) (C : ℝ≥0∞) (hC : C < ⊤)
        (hb : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2)) ≤ C) :
        MemLp (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
      have hFm : Measurable (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) := hF.div hQm
      rw [memLp_two_iff_integrable_sq hFm.aestronglyMeasurable]
      refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hm1 : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖) :=
        ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hFm.pow_const 2))
      change (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) < ⊤
      rw [lintegral_prod _ hm1.aemeasurable]
      have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ‖(F t z / Real.sqrt (M z.2)) ^ 2‖) ≤
          ∫⁻ _t in Ioo (0 : ℝ) 1, C := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hb t ht)
        rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (hMp z.2).le]
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Ioo]
      simpa using hC
    -- Cauchy–Schwarz in `L²`
    have hCS (μ : Measure (ℝ × NearPhase)) (a b : ℝ × NearPhase → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
        |∫ p, a p * b p ∂μ| ≤ Real.sqrt (∫ p, a p ^ 2 ∂μ) * Real.sqrt (∫ p, b p ^ 2 ∂μ) := by
      have hn (c : ℝ × NearPhase → ℝ) (hc : MemLp c 2 μ) : ‖hc.toLp c‖ = Real.sqrt (∫ p, c p ^ 2 ∂μ) := by
        have hsq : ‖hc.toLp c‖ ^ 2 = ∫ p, c p ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hc.coeFn_toLp] with p hp
          rw [hp, RCLike.inner_apply, conj_trivial, ← sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hin : inner ℝ (ha.toLp a) (hb.toLp b) = ∫ p, a p * b p ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hcs := abs_real_inner_le_norm (ha.toLp a) (hb.toLp b)
      rwa [hin, hn a ha, hn b hb] at hcs
    -- Pairings with a fixed `L²` function vanish when the squared norms tend to zero
    have hvanish (ψ : ℝ × NearPhase → ℝ) (hψ : MemLp ψ 2 μ01) (Fk : ℕ → ℝ → NearPhase → ℝ)
        (hFm : ∀ k, Measurable (Function.uncurry (Fk k)))
        (hL2k : ∀ k, MemLp (fun p : ℝ × NearPhase => Fk k p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01)
        (hlin : Tendsto (fun k => ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
          ENNReal.ofReal (Fk k t z ^ 2 / M z.2)) atTop (𝓝 0)) :
        Tendsto (fun k => ∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) atTop (𝓝 0) := by
      have hsq (k : ℕ) : (∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2 ∂μ01) =
          (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (Fk k t z ^ 2 / M z.2)).toReal := by
        have hFkm : Measurable (fun p : ℝ × NearPhase => Fk k p.1 p.2 / Real.sqrt (M p.2.2)) := (hFm k).div hQm
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => sq_nonneg _)
          (hFkm.pow_const 2).aestronglyMeasurable]
        congr 1
        have h1 : (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ((Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2)
            ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) =
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ((Fk k t z / Real.sqrt (M z.2)) ^ 2) :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp (hFkm.pow_const 2)).aemeasurable
        refine h1.trans (lintegral_congr fun t => lintegral_congr fun z => ?_)
        rw [div_pow, Real.sq_sqrt (hMp z.2).le]
      have hlim : Tendsto (fun k => Real.sqrt (∫ p : ℝ × NearPhase, (Fk k p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2 ∂μ01) *
          Real.sqrt (∫ p, ψ p ^ 2 ∂μ01)) atTop (𝓝 0) := by
        simp only [hsq]
        have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlin
        have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).mul_const (Real.sqrt (∫ p, ψ p ^ 2 ∂μ01))
        simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul] using h2
      refine squeeze_zero_norm (fun k => ?_) hlim
      rw [Real.norm_eq_abs]
      exact hCS μ01 _ ψ (hL2k k) hψ
    -- Slice bounds
    have hgn1 (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (∫⁻ z : NearPhase, ENNReal.ofReal (gn (φ k) t z ^ 2 / M z.2)) ≤ 1 := by
      have hb := hgn_bd_t (φ k) t ht
      rw [← ofReal_integral_eq_lintegral_ofReal hb.1
        (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp z.2).le)]
      exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one
    -- The full (unrestricted) measure and the measure-preserving shift on it
    let vol2 : Measure (ℝ × NearPhase) := (volume : Measure ℝ).prod (volume : Measure NearPhase)
    have hμ01 : μ01 = vol2.restrict (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set NearPhase)) := by
      change (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure NearPhase) =
        ((volume : Measure ℝ).prod (volume : Measure NearPhase)).restrict _
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hS01 : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set NearPhase)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have hμ01_le : μ01 ≤ vol2 := by rw [hμ01]; exact Measure.restrict_le_self
    have hint01 (H : ℝ × NearPhase → ℝ) (hH : ∀ p : ℝ × NearPhase, p.1 ∉ Ioo (0 : ℝ) 1 → H p = 0) :
        (∫ p, H p ∂μ01) = ∫ p, H p ∂vol2 := by
      rw [hμ01]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hH p fun h1 => hp ⟨h1, Set.mem_univ _⟩
    have hint_vol (H : ℝ × NearPhase → ℝ) (hH : ∀ p : ℝ × NearPhase, p.1 ∉ Ioo (0 : ℝ) 1 → H p = 0)
        (hi : Integrable H μ01) : Integrable H vol2 := by
      rw [hμ01] at hi
      have hsupp : Function.support H ⊆ Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set NearPhase) := fun p hp =>
        by_contra fun hn => hp (hH p fun h1 => hn ⟨h1, Set.mem_univ _⟩)
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hi
    have hL2_vol (a : ℝ × NearPhase → ℝ) (ha0 : ∀ p : ℝ × NearPhase, p.1 ∉ Ioo (0 : ℝ) 1 → a p = 0)
        (ha : MemLp a 2 μ01) : MemLp a 2 vol2 := by
      have hind : (Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set NearPhase)).indicator a = a :=
        Set.indicator_eq_self.mpr fun p hp =>
          by_contra fun hn => hp (ha0 p fun h1 => hn ⟨h1, Set.mem_univ _⟩)
      rw [← hind, memLp_indicator_iff_restrict hS01.nullMeasurableSet, ← hμ01]
      exact ha
    have hT_mp (sv : Stretch) : MeasurePreserving (fun p : ℝ × NearPhase => (p.1 + s0, @v_shift3D sv s0 p.2)) vol2 vol2 :=
      (measurePreserving_add_right (volume : Measure ℝ) s0).prod ((@v_near_shift_mp sv) s0)
    have hTi_mp (sv : Stretch) : MeasurePreserving (fun p : ℝ × NearPhase => (p.1 - s0, @v_shift3D sv (-s0) p.2)) vol2 vol2 :=
      (measurePreserving_sub_right (volume : Measure ℝ) s0).prod ((@v_near_shift_mp sv) (-s0))
    have hcompT (sv : Stretch) (H : ℝ × NearPhase → ℝ) (hH : Measurable H) :
        (∫ p : ℝ × NearPhase, H (p.1 + s0, @v_shift3D sv s0 p.2) ∂vol2) = ∫ q, H q ∂vol2 := by
      have h1 := integral_map (μ := vol2) (hT_mp sv).measurable.aemeasurable (f := H) hH.aestronglyMeasurable
      rw [(hT_mp sv).map_eq] at h1
      exact h1.symm
    -- Characteristic identity on `[t, t + s0]`
    have hz0 (n : ℕ) (t r : ℝ) (z : NearPhase) : @v_shift3D (a n) (t + r) (@v_shift3D (a n) (-t) z) = @v_shift3D (a n) r z := by
      rw [(@v_near_shift_add (a n)), neg_add_cancel_left]
    have hchar (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
        gn n (t + s0) (@v_shift3D (a n) s0 z) - gn n t z = ∫ r in (0 : ℝ)..s0, Sn n (t + r) (@v_shift3D (a n) r z) := by
      obtain ⟨hi1, he1⟩ := (hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)).2.2.2.2 (@v_shift3D (a n) (-t) z) t ht
      obtain ⟨hi2, he2⟩ := (hS n (h0 n) (An n) (hAn_nn n) (hh0_m n) (hh0_b n)).2.2.2.2 (@v_shift3D (a n) (-t) z) (t + s0)
        (by linarith)
      have hback : @v_shift3D (a n) t (@v_shift3D (a n) (-t) z) = z := by rw [(@v_near_shift_add (a n)), neg_add_cancel, (@v_near_shift_zero (a n))]
      rw [hback] at he1
      rw [hz0 n t s0 z] at he2
      rw [hgn_eq_S n ht, hgn_eq_S n (by linarith : (0 : ℝ) ≤ t + s0), he2, he1, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left hi2 hi1]
      have hsh := intervalIntegral.integral_comp_add_left (a := 0) (b := s0)
        (fun s => linOpL (maxwellian m0 u temp) (fun w => S n (h0 n) s ((@v_shift3D (a n) s (@v_shift3D (a n) (-t) z)).1, w))
          (@v_shift3D (a n) (-t) z).2) t
      rw [add_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs0_pos.le] at hr
      have htr : 0 ≤ t + r := by linarith [hr.1]
      change linOpL M (fun w => S n (h0 n) (t + r) ((@v_shift3D (a n) (t + r) (@v_shift3D (a n) (-t) z)).1, w)) z.2 =
        linOpL M (fun w => gn n (t + r) ((@v_shift3D (a n) r z).1, w)) z.2
      rw [hz0 n t r z, hgn_eq_S n htr]
    -- Cauchy–Schwarz on the time interval `(0, s0)`
    have hCSt (f : ℝ → ℝ) (hf : Measurable f) : ENNReal.ofReal ((∫ r in (0 : ℝ)..s0, f r) ^ 2) ≤
        ENNReal.ofReal s0 * ∫⁻ r in Ioo (0 : ℝ) s0, ENNReal.ofReal (f r ^ 2) := by
      rw [intervalIntegral.integral_of_le hs0_pos.le, integral_Ioc_eq_integral_Ioo]
      by_cases htop : (∫⁻ r in Ioo (0 : ℝ) s0, ENNReal.ofReal (f r ^ 2)) = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs0_pos).ne']
        exact le_top
      have hi2 : Integrable (fun r => f r ^ 2) (volume.restrict (Ioo (0 : ℝ) s0)) := by
        refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => sq_nonneg _)]
        exact lt_top_iff_ne_top.mpr htop
      have hi1 : Integrable f (volume.restrict (Ioo (0 : ℝ) s0)) := by
        refine (hi2.add (integrable_const (1 : ℝ))).mono' hf.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
        change |f r| ≤ f r ^ 2 + 1
        nlinarith [sq_nonneg (|f r| - 1), sq_abs (f r)]
      obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ r in Ioo (0 : ℝ) s0, f r := ⟨_, rfl⟩
      have hnn : 0 ≤ ∫ r in Ioo (0 : ℝ) s0, (s0 * f r - I) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : (∫ r in Ioo (0 : ℝ) s0, (s0 * f r - I) ^ 2) =
          s0 ^ 2 * (∫ r in Ioo (0 : ℝ) s0, f r ^ 2) - (2 * s0 * I) * (∫ r in Ioo (0 : ℝ) s0, f r) + s0 * I ^ 2 := by
        have h2 : (∫ r in Ioo (0 : ℝ) s0, (s0 * f r - I) ^ 2) =
            ∫ r in Ioo (0 : ℝ) s0, ((s0 ^ 2 * f r ^ 2 - (2 * s0 * I) * f r) + I ^ 2) :=
          integral_congr_ae (Eventually.of_forall fun r => by ring)
        have h3 : (∫ r in Ioo (0 : ℝ) s0, ((s0 ^ 2 * f r ^ 2 - (2 * s0 * I) * f r) + I ^ 2)) =
            (∫ r in Ioo (0 : ℝ) s0, (s0 ^ 2 * f r ^ 2 - (2 * s0 * I) * f r)) + ∫ _r in Ioo (0 : ℝ) s0, I ^ 2 :=
          integral_add ((hi2.const_mul (s0 ^ 2)).sub (hi1.const_mul (2 * s0 * I))) (integrable_const _)
        have h4 : (∫ r in Ioo (0 : ℝ) s0, (s0 ^ 2 * f r ^ 2 - (2 * s0 * I) * f r)) =
            (∫ r in Ioo (0 : ℝ) s0, s0 ^ 2 * f r ^ 2) - ∫ r in Ioo (0 : ℝ) s0, (2 * s0 * I) * f r :=
          integral_sub (hi2.const_mul (s0 ^ 2)) (hi1.const_mul (2 * s0 * I))
        rw [h2, h3, h4, integral_const_mul, integral_const_mul, setIntegral_const,
          Real.volume_real_Ioo_of_le hs0_pos.le, sub_zero, smul_eq_mul]
      rw [hexp, ← hI] at hnn
      have hfin : I ^ 2 ≤ s0 * ∫ r in Ioo (0 : ℝ) s0, f r ^ 2 := by
        have h6 : 0 ≤ s0 * (s0 * (∫ r in Ioo (0 : ℝ) s0, f r ^ 2) - I ^ 2) := by
          refine hnn.trans_eq ?_
          ring
        exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hs0_pos).mp h6)
      rw [← hI]
      calc ENNReal.ofReal (I ^ 2) ≤ ENNReal.ofReal (s0 * ∫ r in Ioo (0 : ℝ) s0, f r ^ 2) :=
            ENNReal.ofReal_le_ofReal hfin
        _ = ENNReal.ofReal s0 * ENNReal.ofReal (∫ r in Ioo (0 : ℝ) s0, f r ^ 2) := ENNReal.ofReal_mul hs0_pos.le
        _ = _ := by rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun r => sq_nonneg _)]
    -- Claim on every ball `‖v‖ ≤ R`
    have hball (R : ℕ) : ∀ᵐ p : ℝ × NearPhase ∂((volume.restrict J).prod volume),
        ‖p.2.2‖ ≤ (R : ℝ) → g (p.1 + s0) (@v_shift3D β s0 p.2) = g p.1 p.2 := by
      let dF (sv : Stretch) : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun F t z =>
        if t ∈ J ∧ ‖z.2‖ ≤ (R : ℝ) then F (t + s0) (@v_shift3D sv s0 z) - F t z else 0
      have hdF_pos (sv : Stretch) (F : ℝ → NearPhase → ℝ) (t : ℝ) (z : NearPhase) (h : t ∈ J ∧ ‖z.2‖ ≤ (R : ℝ)) :
          dF sv F t z = F (t + s0) (@v_shift3D sv s0 z) - F t z := if_pos h
      have hdF_neg (sv : Stretch) (F : ℝ → NearPhase → ℝ) (t : ℝ) (z : NearPhase) (h : ¬(t ∈ J ∧ ‖z.2‖ ≤ (R : ℝ))) :
          dF sv F t z = 0 := if_neg h
      have hBRm : MeasurableSet {p : ℝ × NearPhase | p.1 ∈ J ∧ ‖p.2.2‖ ≤ (R : ℝ)} :=
        (hJm.preimage measurable_fst).inter
          (measurableSet_le (continuous_norm.measurable.comp measurable_snd.snd) measurable_const)
      have hdF_m (sv : Stretch) (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) :
          Measurable (Function.uncurry (dF sv F)) :=
        Measurable.ite hBRm ((hF.comp ((measurable_fst.add measurable_const).prodMk
          ((hsm sv s0).comp measurable_snd))).sub hF) measurable_const
      have hdF_L2 (sv : Stretch) (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F))
          (hb : ∀ t ∈ Icc (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2)) ≤ 1) :
          MemLp (fun p : ℝ × NearPhase => dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
        refine hL2_of (dF sv F) (hdF_m sv F hF) 4 ENNReal.ofNat_lt_top fun t ht => ?_
        by_cases htJ : t ∈ J
        · have hGm (τ : ℝ) : Measurable (fun z : NearPhase => ENNReal.ofReal (F τ z ^ 2 / M z.2)) :=
            ENNReal.measurable_ofReal.comp
              (((hF.comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd))
          have hpt (z : NearPhase) : ENNReal.ofReal (dF sv F t z ^ 2 / M z.2) ≤
              2 * ENNReal.ofReal (F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M (@v_shift3D sv s0 z).2) +
                2 * ENNReal.ofReal (F t z ^ 2 / M z.2) := by
            have hr : dF sv F t z ^ 2 / M z.2 ≤
                2 * (F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M z.2) + 2 * (F t z ^ 2 / M z.2) := by
              have h1 : dF sv F t z ^ 2 ≤ 2 * F (t + s0) (@v_shift3D sv s0 z) ^ 2 + 2 * F t z ^ 2 := by
                by_cases h : t ∈ J ∧ ‖z.2‖ ≤ (R : ℝ)
                · rw [hdF_pos sv F t z h]
                  nlinarith [sq_nonneg (F (t + s0) (@v_shift3D sv s0 z) + F t z)]
                · rw [hdF_neg sv F t z h]
                  nlinarith [sq_nonneg (F (t + s0) (@v_shift3D sv s0 z)), sq_nonneg (F t z)]
              refine (div_le_div_of_nonneg_right h1 (hMp z.2).le).trans_eq ?_
              ring
            have hnn1 : 0 ≤ F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M z.2 := div_nonneg (sq_nonneg _) (hMp z.2).le
            have hnn2 : 0 ≤ F t z ^ 2 / M z.2 := div_nonneg (sq_nonneg _) (hMp z.2).le
            refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
            change _ = 2 * ENNReal.ofReal (F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M z.2) +
              2 * ENNReal.ofReal (F t z ^ 2 / M z.2)
            rw [ENNReal.ofReal_add (mul_nonneg zero_le_two hnn1) (mul_nonneg zero_le_two hnn2),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          have hsh : (∫⁻ z : NearPhase, ENNReal.ofReal (F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M (@v_shift3D sv s0 z).2)) =
              ∫⁻ z : NearPhase, ENNReal.ofReal (F (t + s0) z ^ 2 / M z.2) :=
            ((@v_near_shift_mp sv) s0).lintegral_comp (hGm (t + s0))
          have ht2 : t < 5 / 8 := htJ.2
          have hts1 : t + s0 < 5 / 8 + 1 / 16 := add_lt_add_of_lt_of_le ht2 (le_of_eq hs0v)
          have hts : t + s0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], (hts1.trans (by norm_num)).le⟩
          calc (∫⁻ z : NearPhase, ENNReal.ofReal (dF sv F t z ^ 2 / M z.2))
              ≤ ∫⁻ z : NearPhase, (2 * ENNReal.ofReal (F (t + s0) (@v_shift3D sv s0 z) ^ 2 / M (@v_shift3D sv s0 z).2) +
                  2 * ENNReal.ofReal (F t z ^ 2 / M z.2)) := lintegral_mono hpt
            _ = 2 * (∫⁻ z : NearPhase, ENNReal.ofReal (F (t + s0) z ^ 2 / M z.2)) +
                  2 * ∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2) := by
                rw [lintegral_add_right _ ((hGm t).const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
                  lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, hsh]
            _ ≤ 2 * 1 + 2 * 1 :=
                add_le_add (mul_le_mul_right (hb (t + s0) hts) 2)
                  (mul_le_mul_right (hb t ⟨ht.1.le, ht.2.le⟩) 2)
            _ = 4 := by norm_num
        · have h0 (z : NearPhase) : dF sv F t z = 0 := hdF_neg sv F t z fun h => htJ h.1
          simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ENNReal.ofReal_zero,
            lintegral_zero, zero_le]
      -- Test function and its transported version
      let ψ : ℝ × NearPhase → ℝ := fun p => dF β g p.1 p.2 / Real.sqrt (M p.2.2)
      have hψm : Measurable ψ := (hdF_m β g hgm).div hQm
      have hψ_L2 : MemLp ψ 2 μ01 := hdF_L2 β g hgm hg_slice
      have hψ_neg (p : ℝ × NearPhase) (h : ¬(p.1 ∈ J ∧ ‖p.2.2‖ ≤ (R : ℝ))) : ψ p = 0 := by
        change dF β g p.1 p.2 / Real.sqrt (M p.2.2) = 0
        rw [hdF_neg β g p.1 p.2 h, zero_div]
      have hψ_01 (p : ℝ × NearPhase) (h : p.1 ∉ Ioo (0 : ℝ) 1) : ψ p = 0 :=
        hψ_neg p fun h1 => h (hJ_sub01 h1.1)
      let ψs (sv : Stretch) : ℝ × NearPhase → ℝ := fun q => ψ (q.1 - s0, @v_shift3D sv (-s0) q.2)
      have hψsm (sv : Stretch) : Measurable (ψs sv) := hψm.comp (hTi_mp sv).measurable
      have hψs_L2 (sv : Stretch) : MemLp (ψs sv) 2 μ01 := ((hL2_vol ψ hψ_01 hψ_L2).comp_measurePreserving (hTi_mp sv)).mono_measure hμ01_le
      have hψs_01 (sv : Stretch) (q : ℝ × NearPhase) (h : q.1 ∉ Ioo (0 : ℝ) 1) : (ψs sv) q = 0 := by
        refine hψ_neg _ fun h1 => h ?_
        have h2 : (1 / 4 : ℝ) < q.1 - s0 := h1.1.1
        have h3 : q.1 - s0 < 5 / 8 := h1.1.2
        exact ⟨by linarith, by linarith⟩
      -- Pairing identity
      have hkey (sv : Stretch) (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F))
          (hFL2 : MemLp (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01) :
          (∫ q : ℝ × NearPhase, (F q.1 q.2 / Real.sqrt (M q.2.2)) * (ψs sv) q ∂μ01) -
            (∫ q : ℝ × NearPhase, (F q.1 q.2 / Real.sqrt (M q.2.2)) * ψ q ∂μ01) =
          ∫ p : ℝ × NearPhase, (dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01 := by
        let H1 : ℝ × NearPhase → ℝ := fun q => (F q.1 q.2 / Real.sqrt (M q.2.2)) * (ψs sv) q
        let H2 : ℝ × NearPhase → ℝ := fun q => (F q.1 q.2 / Real.sqrt (M q.2.2)) * ψ q
        have hH1m : Measurable H1 := (hF.div hQm).mul (hψsm sv)
        have hH1_0 (p : ℝ × NearPhase) (h : p.1 ∉ Ioo (0 : ℝ) 1) : H1 p = 0 := by
          change (F p.1 p.2 / Real.sqrt (M p.2.2)) * (ψs sv) p = 0
          rw [hψs_01 sv p h, mul_zero]
        have hH2_0 (p : ℝ × NearPhase) (h : p.1 ∉ Ioo (0 : ℝ) 1) : H2 p = 0 := by
          change (F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p = 0
          rw [hψ_01 p h, mul_zero]
        have hv1 : Integrable H1 vol2 := hint_vol H1 hH1_0 (hFL2.integrable_mul (hψs_L2 sv))
        have hv2 : Integrable H2 vol2 := hint_vol H2 hH2_0 (hFL2.integrable_mul hψ_L2)
        have hvT : Integrable (fun p : ℝ × NearPhase => H1 (p.1 + s0, @v_shift3D sv s0 p.2)) vol2 :=
          (hT_mp sv).integrable_comp_of_integrable hv1
        have hTval (p : ℝ × NearPhase) : H1 (p.1 + s0, @v_shift3D sv s0 p.2) =
            (F (p.1 + s0) (@v_shift3D sv s0 p.2) / Real.sqrt (M p.2.2)) * ψ p := by
          have h1 : (ψs sv) (p.1 + s0, @v_shift3D sv s0 p.2) = ψ p := by
            change ψ (p.1 + s0 - s0, @v_shift3D sv (-s0) (@v_shift3D sv s0 p.2)) = ψ p
            rw [add_sub_cancel_right, (@v_near_shift_add sv), add_neg_cancel, (@v_near_shift_zero sv)]
          change (F (p.1 + s0) (@v_shift3D sv s0 p.2) / Real.sqrt (M p.2.2)) * (ψs sv) (p.1 + s0, @v_shift3D sv s0 p.2) = _
          rw [h1]
        have e1 : (∫ q : ℝ × NearPhase, (F q.1 q.2 / Real.sqrt (M q.2.2)) * (ψs sv) q ∂μ01) =
            ∫ p : ℝ × NearPhase, H1 (p.1 + s0, @v_shift3D sv s0 p.2) ∂vol2 :=
          (hint01 H1 hH1_0).trans (hcompT sv H1 hH1m).symm
        have e2 : (∫ q : ℝ × NearPhase, (F q.1 q.2 / Real.sqrt (M q.2.2)) * ψ q ∂μ01) = ∫ p, H2 p ∂vol2 :=
          hint01 H2 hH2_0
        have e3 : (∫ p : ℝ × NearPhase, (dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) =
            ∫ p : ℝ × NearPhase, (dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂vol2 :=
          hint01 (fun p : ℝ × NearPhase => (dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p)
            fun p h => by simp only [hψ_01 p h, mul_zero]
        rw [e1, e2, e3, ← integral_sub hvT hv2]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        change H1 (p.1 + s0, @v_shift3D sv s0 p.2) - (F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p =
          (dF sv F p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p
        rw [hTval p]
        by_cases hp : p.1 ∈ J ∧ ‖p.2.2‖ ≤ (R : ℝ)
        · rw [hdF_pos sv F p.1 p.2 hp]; ring
        · rw [hψ_neg p hp, mul_zero, mul_zero, mul_zero, sub_zero]
      -- Collision frequency bound on the ball
      let KM7 := nearEnvelope 7 (m0, u, temp)
      have hKM7 : 0 ≤ KM7 := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
      have hM7 : NearVBound 7 KM7 M := ⟨hMm, fun v => by
        rw [abs_of_pos (hMp v)]
        exact near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v⟩
      have hW0 : 0 ≤ ∫ w, nearWeight w := integral_nonneg fun _ => by unfold nearWeight; positivity
      let νR : ℝ := 2 * (1 + (R : ℝ)) * (KM7 * ∫ w, nearWeight w)
      have hνR_nn : 0 ≤ νR := mul_nonneg (by positivity) (mul_nonneg hKM7 hW0)
      have hν_le_R (v : Vec3) (hv : ‖v‖ ≤ (R : ℝ)) : nu M v ≤ νR := by
        have h1 := (le_abs_self _).trans (near_frequency_bound (by norm_num : (6 : ℝ) < 7) hKM7 hM7 v)
        have ha : ang v ≤ 1 + (R : ℝ) := by
          refine (sq_le_sq₀ (ang_pos v).le (by positivity)).mp ?_
          rw [ang_sq]
          nlinarith [norm_nonneg v]
        have h2 := mul_le_mul_of_nonneg_right ha (mul_nonneg hKM7 hW0)
        change nu M v ≤ 2 * (1 + (R : ℝ)) * (KM7 * ∫ w, nearWeight w)
        linarith
      -- Squared norms of the shifted differences tend to zero
      have hlin : Tendsto (fun k => ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
          ENNReal.ofReal (dF (a (φ k)) (gn (φ k)) t z ^ 2 / M z.2)) atTop (𝓝 0) := by
        have halg (a b c d : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) : a / b * (c⁻¹ * d) = a * (d / (b * c)) := by field_simp
        -- The estimate for a general function `F` with source `N` along characteristics
        have hgen (sv : Stretch) (F N : ℝ → NearPhase → ℝ) (hNm : Measurable (Function.uncurry N))
            (hFN : ∀ t : ℝ, 0 ≤ t → ∀ z : NearPhase, F (t + s0) (@v_shift3D sv s0 z) - F t z =
              ∫ r in (0 : ℝ)..s0, N (t + r) (@v_shift3D sv r z)) :
            (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (dF sv F t z ^ 2 / M z.2)) ≤
            (ENNReal.ofReal s0 * ENNReal.ofReal νR * ENNReal.ofReal s0) *
              ∫⁻ τ in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (N τ z ^ 2 / (nu M z.2 * M z.2)) := by
          let G : ℝ → NearPhase → ℝ≥0∞ := fun τ z => ENNReal.ofReal (N τ z ^ 2 / (nu M z.2 * M z.2))
          have hGm : Measurable (Function.uncurry G) :=
            ENNReal.measurable_ofReal.comp ((hNm.pow_const 2).div
              ((hν_meas.comp measurable_snd.snd).mul (hMm.comp measurable_snd.snd)))
          let Φ : ℝ → ℝ≥0∞ := fun τ => ∫⁻ z : NearPhase, G τ z
          have hΦm : Measurable Φ := Measurable.lintegral_prod_right (f := G) hGm
          have hpt (t : ℝ) (ht : t ∈ J) (z : NearPhase) : ENNReal.ofReal (dF sv F t z ^ 2 / M z.2) ≤
              ENNReal.ofReal s0 * ENNReal.ofReal νR * ∫⁻ r in Ioo (0 : ℝ) s0, G (t + r) (@v_shift3D sv r z) := by
            by_cases hzR : ‖z.2‖ ≤ (R : ℝ)
            · have hrm : Measurable (fun r : ℝ => N (t + r) (@v_shift3D sv r z)) :=
                hNm.comp ((measurable_const.add measurable_id).prodMk
                  ((@v_near_shift3D_meas sv).comp (measurable_id.prodMk measurable_const)))
              rw [hdF_pos sv F t z ⟨ht, hzR⟩, hFN t (hJ_sub01 ht).1.le z]
              have hMi : 0 ≤ (M z.2)⁻¹ := inv_nonneg.mpr (hMp z.2).le
              calc ENNReal.ofReal ((∫ r in (0 : ℝ)..s0, N (t + r) (@v_shift3D sv r z)) ^ 2 / M z.2)
                  = ENNReal.ofReal (M z.2)⁻¹ *
                      ENNReal.ofReal ((∫ r in (0 : ℝ)..s0, N (t + r) (@v_shift3D sv r z)) ^ 2) := by
                    rw [← ENNReal.ofReal_mul hMi, inv_mul_eq_div]
                _ ≤ ENNReal.ofReal (M z.2)⁻¹ * (ENNReal.ofReal s0 *
                      ∫⁻ r in Ioo (0 : ℝ) s0, ENNReal.ofReal (N (t + r) (@v_shift3D sv r z) ^ 2)) :=
                    mul_le_mul_right (hCSt _ hrm) _
                _ = ENNReal.ofReal s0 * ∫⁻ r in Ioo (0 : ℝ) s0,
                      ENNReal.ofReal (M z.2)⁻¹ * ENNReal.ofReal (N (t + r) (@v_shift3D sv r z) ^ 2) := by
                    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
                _ ≤ ENNReal.ofReal s0 * ∫⁻ r in Ioo (0 : ℝ) s0,
                      ENNReal.ofReal νR * G (t + r) (@v_shift3D sv r z) := by
                    refine mul_le_mul_right (lintegral_mono fun r => ?_) _
                    change _ ≤ ENNReal.ofReal νR *
                      ENNReal.ofReal (N (t + r) (@v_shift3D sv r z) ^ 2 / (nu M z.2 * M z.2))
                    rw [← ENNReal.ofReal_mul hMi, ← ENNReal.ofReal_mul hνR_nn]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have hratio : 1 ≤ νR / nu M z.2 := (one_le_div (hν_pos z.2)).mpr (hν_le_R z.2 hzR)
                    have h7 := mul_le_mul_of_nonneg_right hratio
                      (mul_nonneg hMi (sq_nonneg (N (t + r) (@v_shift3D sv r z))))
                    rw [one_mul] at h7
                    exact h7.trans_eq (halg _ _ _ _ (hν_pos z.2).ne' (hMp z.2).ne')
                _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
            · rw [hdF_neg sv F t z fun h => hzR h.2]
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ENNReal.ofReal_zero,
                zero_le]
          have hslice (t : ℝ) (ht : t ∈ J) : (∫⁻ z : NearPhase, ENNReal.ofReal (dF sv F t z ^ 2 / M z.2)) ≤
              ENNReal.ofReal s0 * ENNReal.ofReal νR * ∫⁻ r in Ioo (0 : ℝ) s0, Φ (t + r) := by
            have hKne : ENNReal.ofReal s0 * ENNReal.ofReal νR ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
            have hm_zr : Measurable (Function.uncurry fun (z : NearPhase) (r : ℝ) => G (t + r) (@v_shift3D sv r z)) :=
              hGm.comp ((measurable_const.add measurable_snd).prodMk
                ((@v_near_shift3D_meas sv).comp (measurable_snd.prodMk measurable_fst)))
            calc (∫⁻ z : NearPhase, ENNReal.ofReal (dF sv F t z ^ 2 / M z.2))
                ≤ ∫⁻ z : NearPhase, ENNReal.ofReal s0 * ENNReal.ofReal νR *
                    ∫⁻ r in Ioo (0 : ℝ) s0, G (t + r) (@v_shift3D sv r z) := lintegral_mono (hpt t ht)
              _ = ENNReal.ofReal s0 * ENNReal.ofReal νR *
                    ∫⁻ z : NearPhase, ∫⁻ r in Ioo (0 : ℝ) s0, G (t + r) (@v_shift3D sv r z) :=
                  lintegral_const_mul' _ _ hKne
              _ = ENNReal.ofReal s0 * ENNReal.ofReal νR *
                    ∫⁻ r in Ioo (0 : ℝ) s0, ∫⁻ z : NearPhase, G (t + r) (@v_shift3D sv r z) := by
                  rw [lintegral_lintegral_swap hm_zr.aemeasurable]
              _ = _ := by
                  congr 1
                  refine lintegral_congr fun r => ?_
                  exact ((@v_near_shift_mp sv) r).lintegral_comp (hGm.comp (measurable_const.prodMk measurable_id))
          have hshift (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s0) :
              (∫⁻ t in J, Φ (t + r)) ≤ ∫⁻ τ in Ioo (0 : ℝ) 1, Φ τ := by
            calc (∫⁻ t in J, Φ (t + r)) = ∫⁻ t, J.indicator (fun t => Φ (t + r)) t :=
                  (lintegral_indicator hJm _).symm
              _ ≤ ∫⁻ t, (Ioo (0 : ℝ) 1).indicator Φ (t + r) := by
                  refine lintegral_mono fun t => ?_
                  by_cases ht : t ∈ J
                  · have ht1 : (1 / 4 : ℝ) < t := ht.1
                    have ht2 : t < 5 / 8 := ht.2
                    have ht3 : t + r < 5 / 8 + 1 / 16 := add_lt_add ht2 (hr.2.trans_eq hs0v)
                    have h1 : t + r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], ht3.trans (by norm_num)⟩
                    rw [Set.indicator_of_mem ht, Set.indicator_of_mem h1]
                  · rw [Set.indicator_of_notMem ht]; exact bot_le
              _ = ∫⁻ τ, (Ioo (0 : ℝ) 1).indicator Φ τ :=
                  lintegral_add_right_eq_self (fun τ => (Ioo (0 : ℝ) 1).indicator Φ τ) r
              _ = _ := lintegral_indicator measurableSet_Ioo _
          have hKne : ENNReal.ofReal s0 * ENNReal.ofReal νR ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
          have hm_tr : Measurable (Function.uncurry fun (t r : ℝ) => Φ (t + r)) :=
            hΦm.comp (measurable_fst.add measurable_snd)
          calc (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal (dF sv F t z ^ 2 / M z.2))
              ≤ ∫⁻ t, J.indicator (fun t => ENNReal.ofReal s0 * ENNReal.ofReal νR *
                  ∫⁻ r in Ioo (0 : ℝ) s0, Φ (t + r)) t := by
                refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
                by_cases ht : t ∈ J
                · rw [Set.indicator_of_mem ht]; exact hslice t ht
                · rw [Set.indicator_of_notMem ht]
                  have h0 (z : NearPhase) : dF sv F t z = 0 := hdF_neg sv F t z fun h => ht h.1
                  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
                    ENNReal.ofReal_zero, lintegral_zero, le_refl]
            _ = ∫⁻ t in J, ENNReal.ofReal s0 * ENNReal.ofReal νR * ∫⁻ r in Ioo (0 : ℝ) s0, Φ (t + r) :=
                lintegral_indicator hJm _
            _ = ENNReal.ofReal s0 * ENNReal.ofReal νR * ∫⁻ t in J, ∫⁻ r in Ioo (0 : ℝ) s0, Φ (t + r) :=
                lintegral_const_mul' _ _ hKne
            _ = ENNReal.ofReal s0 * ENNReal.ofReal νR * ∫⁻ r in Ioo (0 : ℝ) s0, ∫⁻ t in J, Φ (t + r) := by
                rw [lintegral_lintegral_swap hm_tr.aemeasurable]
            _ ≤ ENNReal.ofReal s0 * ENNReal.ofReal νR *
                  ∫⁻ _r in Ioo (0 : ℝ) s0, ∫⁻ τ in Ioo (0 : ℝ) 1, Φ τ :=
                mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hshift) _
            _ = (ENNReal.ofReal s0 * ENNReal.ofReal νR * ENNReal.ofReal s0) * ∫⁻ τ in Ioo (0 : ℝ) 1, Φ τ := by
                rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (∫⁻ τ in Ioo (0 : ℝ) 1, Φ τ), ← mul_assoc]
        have hle (k : ℕ) : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase,
            ENNReal.ofReal (dF (a (φ k)) (gn (φ k)) t z ^ 2 / M z.2)) ≤
            (ENNReal.ofReal s0 * ENNReal.ofReal νR * ENNReal.ofReal s0) *
              ENNReal.ofReal (CL * (2 * cgap * (φ k + 2 : ℝ))⁻¹) :=
          (hgen (a (φ k)) (gn (φ k)) (Sn (φ k)) (hSn_m (φ k)) (hchar (φ k))).trans (mul_le_mul_right (hdiss_and_Sn (φ k)).2 _)
        have hinv : Tendsto (fun k : ℕ => (2 * cgap * (φ k + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
            (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
        have hinv2 := hinv.const_mul CL
        rw [mul_zero] at hinv2
        have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal s0 * ENNReal.ofReal νR * ENNReal.ofReal s0)
          (ENNReal.tendsto_ofReal hinv2)
          (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top))
        rw [ENNReal.ofReal_zero, mul_zero] at h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hle
      -- Passage to the limit
      have hto0 := hvanish ψ hψ_L2 (fun k => dF (a (φ k)) (gn (φ k))) (fun k => hdF_m (a (φ k)) _ (hgn_m (φ k)))
        (fun k => hdF_L2 (a (φ k)) _ (hgn_m (φ k)) (hgn1 k)) hlin
      have hg_L2 := hL2_of g hgm 1 ENNReal.one_lt_top fun t ht => hg_slice t ⟨ht.1.le, ht.2.le⟩
      have hgn_L2 (k : ℕ) := hL2_of (gn (φ k)) (hgn_m (φ k)) 1 ENNReal.one_lt_top
        fun t ht => hgn1 k t ⟨ht.1.le, ht.2.le⟩
      let V := fun k (q : ℝ × NearPhase) => gn (φ k) q.1 q.2 / Real.sqrt (M q.2.2)
      have hVb (k) : (∫⁻ q, ENNReal.ofReal ((V k q)^2) ∂μ01) ≤ 1 := by
        have hVm : Measurable (V k) := (hgn_m (φ k)).div hQm
        unfold μ01
        have hm' : Measurable (fun q => ENNReal.ofReal ((V k q)^2)) :=
          ENNReal.measurable_ofReal.comp (hVm.pow_const 2)
        rw [lintegral_prod _ hm'.aemeasurable]
        calc
          _ ≤ ∫⁻ _t in Ioo (0:ℝ) 1, (1:ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hgn1 k t ⟨ht.1.le,ht.2.le⟩)
            simp only [V, div_pow, Real.sq_sqrt (hMp z.2).le]
          _ = 1 := by simp [Real.volume_Ioo]
      have htest : Tendsto (fun k => eLpNorm (fun q =>
          ψs (a (φ k)) q - ψs β q) 2 μ01) atTop (𝓝 0) := by
        have hh := stretch_test (a := fun k => a (φ k)) (b := β)
          (hat.comp hφ_mono.tendsto_atTop) s0 ψ (hL2_vol ψ hψ_01 hψ_L2)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
          (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ01_le)
      have hvlim := dual_variable (f := V) (ψ := fun k => ψs (a (φ k)))
        hgn_L2 hVb (hψs_L2 β) (fun k => hψs_L2 (a (φ k))) htest
          (hweak (ψs β) (hψs_L2 β))
      have hlim := hvlim.sub (hweak ψ hψ_L2)
      have hzero : (∫ q : ℝ × NearPhase, (g q.1 q.2 / Real.sqrt (M q.2.2)) * ψs β q ∂μ01) -
          (∫ q : ℝ × NearPhase, (g q.1 q.2 / Real.sqrt (M q.2.2)) * ψ q ∂μ01) = 0 :=
        tendsto_nhds_unique hlim (hto0.congr fun k => (hkey (a (φ k)) (gn (φ k)) (hgn_m (φ k)) (hgn_L2 k)).symm)
      have hψ_sq_zero : (∫ p : ℝ × NearPhase, ψ p ^ 2 ∂μ01) = 0 := by
        rw [hkey β g hgm hg_L2] at hzero
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) hzero
        exact sq (ψ p)
      have hψ_ae0 : ∀ᵐ p : ℝ × NearPhase ∂μ01, ψ p ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hψ_L2.integrable_sq).mp hψ_sq_zero
      have hmono_μ : (volume.restrict J).prod (volume : Measure NearPhase) ≤ μ01 :=
        Measure.prod_mono (Measure.restrict_mono hJ_sub01 le_rfl) le_rfl
      have hψ_aeJ := Measure.absolutelyContinuous_of_le hmono_μ hψ_ae0
      have hae_J : ∀ᵐ p : ℝ × NearPhase ∂((volume.restrict J).prod volume), p.1 ∈ J :=
        (Measure.ae_prod_iff_ae_ae (hJm.preimage measurable_fst)).mpr
          (by filter_upwards [ae_restrict_mem hJm] with t ht; exact Eventually.of_forall fun _ => ht)
      filter_upwards [hψ_aeJ, hae_J] with p hp0 hpJ hR
      have hψ0 : ψ p = 0 := (pow_eq_zero_iff two_ne_zero).mp hp0
      have hψp : ψ p = (g (p.1 + s0) (@v_shift3D β s0 p.2) - g p.1 p.2) / Real.sqrt (M p.2.2) :=
        congrArg (· / Real.sqrt (M p.2.2)) (hdF_pos β g p.1 p.2 ⟨hpJ, hR⟩)
      rw [hψp, div_eq_zero_iff] at hψ0
      exact sub_eq_zero.mp (hψ0.resolve_right (Real.sqrt_pos.mpr (hMp p.2.2)).ne')
    filter_upwards [ae_all_iff.mpr hball] with p hp
    exact hp (Nat.ceil ‖p.2.2‖) (Nat.le_ceil ‖p.2.2‖)
  -- Step D: Zero mean `∫ x, coeff g i t x = 0` for a.e. `t ∈ J` and all `i : Fin 5`
  have hmean_zero (i : Fin 5) : ∀ᵐ t : ℝ ∂(volume.restrict J), (∫ x : Torus3, coeff g i t x) = 0 := by
    -- `F / √M` is in `L²(μ01)` when the `L²(M⁻¹)` slices of `F` are uniformly bounded
    have hL2_of (F : ℝ → NearPhase → ℝ) (hF : Measurable (Function.uncurry F)) (C : ℝ≥0∞) (hC : C < ⊤)
        (hb : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ z : NearPhase, ENNReal.ofReal (F t z ^ 2 / M z.2)) ≤ C) :
        MemLp (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
      have hFm : Measurable (fun p : ℝ × NearPhase => F p.1 p.2 / Real.sqrt (M p.2.2)) :=
        hF.div (hMm.sqrt.comp measurable_snd.snd)
      rw [memLp_two_iff_integrable_sq hFm.aestronglyMeasurable]
      refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hm1 : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖) :=
        ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hFm.pow_const 2))
      change (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ‖(F p.1 p.2 / Real.sqrt (M p.2.2)) ^ 2‖
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) < ⊤
      rw [lintegral_prod _ hm1.aemeasurable]
      have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ‖(F t z / Real.sqrt (M z.2)) ^ 2‖) ≤
          ∫⁻ _t in Ioo (0 : ℝ) 1, C := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hb t ht)
        rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (hMp z.2).le]
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Ioo]
      simpa using hC
    let α : ℝ → ℝ := fun t => if t ∈ J then ∫ x : Torus3, coeff g i t x else 0
    have hαm : Measurable α :=
      Measurable.ite measurableSet_Ioo (hcoeff_m g hgm i).stronglyMeasurable.integral_prod_right.measurable measurable_const
    let ψ : ℝ × NearPhase → ℝ := fun p => α p.1 * linBasis m0 temp u i p.2.2 * Real.sqrt (M p.2.2)
    have hψm : Measurable ψ :=
      ((hαm.comp measurable_fst).mul ((he_meas i).comp measurable_snd.snd)).mul (hMm.sqrt.comp measurable_snd.snd)
    have hα_bd (t : ℝ) (ht : t ∈ J) : (∫ x : Torus3, coeff g i t x) ^ 2 ≤ 1 := by
      have h1 := hcs_torus (g t) (hgm.comp (measurable_const.prodMk measurable_id))
        (hg_slice t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (linBasis m0 temp u i) (he_meas i) (he2M_int i)
      rw [he2M_val i, ENNReal.ofReal_one] at h1
      have hci_int2 : Integrable (fun x : Torus3 => coeff g i t x ^ 2) := by
        refine ⟨(((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have heq : (fun x : Torus3 => ENNReal.ofReal ‖coeff g i t x ^ 2‖) =
            fun x => ENNReal.ofReal (coeff g i t x ^ 2) := by funext x; rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [heq]; exact lt_of_le_of_lt h1 ENNReal.one_lt_top
      have hci_int1 : Integrable (fun x : Torus3 => coeff g i t x) := by
        refine ((hci_int2.add (integrable_const (1 : ℝ))).mono'
          ((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_))
        change |coeff g i t x| ≤ coeff g i t x ^ 2 + 1
        nlinarith [sq_nonneg (|coeff g i t x| - 1), sq_abs (coeff g i t x)]
      have hsq_le : (∫ x : Torus3, coeff g i t x) ^ 2 ≤ ∫ x : Torus3, coeff g i t x ^ 2 := by
        obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x : Torus3, coeff g i t x := ⟨_, rfl⟩
        have hnn : 0 ≤ ∫ x : Torus3, (coeff g i t x - I) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : (∫ x : Torus3, (coeff g i t x - I) ^ 2) =
            (∫ x : Torus3, coeff g i t x ^ 2) - (2 * I) * (∫ x : Torus3, coeff g i t x) + I ^ 2 := by
          have h2 : (∫ x : Torus3, (coeff g i t x - I) ^ 2) =
              ∫ x : Torus3, ((coeff g i t x ^ 2 - (2 * I) * coeff g i t x) + I ^ 2) :=
            integral_congr_ae (Eventually.of_forall fun x => by ring)
          have h3 : (∫ x : Torus3, ((coeff g i t x ^ 2 - (2 * I) * coeff g i t x) + I ^ 2)) =
              (∫ x : Torus3, (coeff g i t x ^ 2 - (2 * I) * coeff g i t x)) + ∫ _x : Torus3, I ^ 2 :=
            integral_add (hci_int2.sub (hci_int1.const_mul (2 * I))) (integrable_const _)
          have h4 : (∫ x : Torus3, (coeff g i t x ^ 2 - (2 * I) * coeff g i t x)) =
              (∫ x : Torus3, coeff g i t x ^ 2) - ∫ x : Torus3, (2 * I) * coeff g i t x :=
            integral_sub hci_int2 (hci_int1.const_mul (2 * I))
          rw [h2, h3, h4, integral_const_mul, integral_const, probReal_univ, one_smul]
        rw [hexp, ← hI] at hnn
        rw [← hI]
        linarith
      have hle1 : (∫ x : Torus3, coeff g i t x ^ 2) ≤ 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hci_int2 (Eventually.of_forall fun _ => sq_nonneg _)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (h1.trans_eq ENNReal.ofReal_one.symm)
      exact hsq_le.trans hle1
    have hψ_L2 : MemLp ψ 2 μ01 := by
      rw [memLp_two_iff_integrable_sq hψm.aestronglyMeasurable]
      refine ⟨(hψm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hm1 : Measurable (fun p : ℝ × NearPhase => ENNReal.ofReal ‖ψ p ^ 2‖) :=
        ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hψm.pow_const 2))
      change (∫⁻ p : ℝ × NearPhase, ENNReal.ofReal ‖ψ p ^ 2‖
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) < ⊤
      rw [lintegral_prod _ hm1.aemeasurable]
      have hle : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : NearPhase, ENNReal.ofReal ‖ψ (t, z) ^ 2‖) ≤
          ∫⁻ _t in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t _ => ?_
        have hα2 : α t ^ 2 ≤ 1 := by
          by_cases ht : t ∈ J
          · have hαt : α t = ∫ x : Torus3, coeff g i t x := if_pos ht
            rw [hαt]; exact hα_bd t ht
          · have hαt : α t = 0 := if_neg ht
            rw [hαt]; norm_num
        have hpt (z : NearPhase) : ENNReal.ofReal ‖ψ (t, z) ^ 2‖ ≤ ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2) := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold ψ; rw [mul_pow, mul_pow, Real.sq_sqrt (hMp z.2).le]
          have h1 := mul_le_mul_of_nonneg_right hα2 (mul_nonneg (sq_nonneg (linBasis m0 temp u i z.2)) (hMp z.2).le)
          linarith
        calc (∫⁻ z : NearPhase, ENNReal.ofReal ‖ψ (t, z) ^ 2‖)
            ≤ ∫⁻ z : NearPhase, ENNReal.ofReal (linBasis m0 temp u i z.2 ^ 2 * M z.2) := lintegral_mono hpt
          _ = 1 := by
              obtain ⟨hli, hlv⟩ := near_lift_integral (fun v => linBasis m0 temp u i v ^ 2 * M v)
                (((he_meas i).pow_const 2).mul hMm) (he2M_int i)
              rw [← ofReal_integral_eq_lintegral_ofReal hli
                (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hMp z.2).le),
                hlv, he2M_val i, ENNReal.ofReal_one]
      exact lt_of_le_of_lt hle (by simp [Real.volume_Ioo])
    have hweak_α := hweak ψ hψ_L2
    -- For every `k`, `gn (φ k) t` has `NearZeroMoments` (by `lin_zero_moments_all`), so LHS = 0!
    have hlhs_0 (k : ℕ) : (∫ p : ℝ × NearPhase, (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) = 0 := by
      have hgn_L2 : MemLp (fun p : ℝ × NearPhase => gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 := by
        refine hL2_of (gn (φ k)) (hgn_m (φ k)) 1 ENNReal.one_lt_top fun t ht => ?_
        have hb := hgn_bd_t (φ k) t ⟨ht.1.le, ht.2.le⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hb.1
          (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp z.2).le)]
        exact (ENNReal.ofReal_le_ofReal hb.2.2).trans_eq ENNReal.ofReal_one
      have hint_k : Integrable (fun p : ℝ × NearPhase =>
          (gn (φ k) p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
        hgn_L2.integrable_mul hψ_L2
      refine (integral_prod _ hint_k).trans ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      change (∫ z : NearPhase, (gn (φ k) t z / Real.sqrt (M z.2)) * ψ (t, z)) = 0
      have heq : (fun z : NearPhase => (gn (φ k) t z / Real.sqrt (M z.2)) * ψ (t, z)) =
          fun z => α t * (gn (φ k) t z * linBasis m0 temp u i z.2) := by
        funext z; unfold ψ; field_simp [(Real.sqrt_pos.mpr (hMp z.2)).ne']
      rw [heq, integral_const_mul]
      -- Show `∫ z, gn (φ k) t z * linBasis m0 temp u i z.2 = 0` from `NearZeroMoments (gn (φ k) t)`
      have hzm : NearZeroMoments (gn (φ k) t) := by
        let Bn := 2 * An (φ k) * Real.exp (Llin * 1)
        obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS (φ k) (h0 (φ k)) (An (φ k)) (hAn_nn (φ k)) (hh0_m (φ k)) (hh0_b (φ k))
        have hzmS := v_lin_zero_moments_all (speed := a (φ k)) hZ5 hm0 htemp (A := Bn) (by have := hAn_nn (φ k); positivity) zero_le_one
          h1m (fun r hr z => (h1b r hr.1 z).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by have := hAn_nn (φ k); positivity)))
          (fun z r hr => by simpa only [h10] using h1c z r hr.1)
          (by rw [h10]; exact hh0_zm (φ k)) t ⟨ht.1.le, ht.2.le⟩
        rwa [hgn_eq_S (φ k) ht.1.le]
      have hraw_0 : (∫ z : NearPhase, gn (φ k) t z * linRawBasis u temp i z.2) = 0 := by
        have hxb_t (z : NearPhase) : linXWeight M z.2 * |gn (φ k) t z| ≤ 2 * An (φ k) * Real.exp (Llin * t) :=
          hgn_xbd (φ k) t ht.1.le z
        let Bt := 2 * An (φ k) * Real.exp (Llin * t)
        have hBt : 0 ≤ Bt := by have := hAn_nn (φ k); positivity
        let C7 := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
        obtain ⟨hW_phase, _⟩ := near_lift_integral nearWeight (by unfold nearWeight; fun_prop) nearWeight_integrable
        have hgn_t_m : Measurable (gn (φ k) t) := (hgn_m (φ k)).comp (measurable_const.prodMk measurable_id)
        have hi0 : Integrable (gn (φ k) t) := by
          refine (hW_phase.const_mul (C7 * Bt)).mono' hgn_t_m.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
          have h7 := lin_xBound_to_nearVBound (g := fun w => gn (φ k) t (z.1, w)) hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hBt
            ⟨hgn_t_m.comp (measurable_const.prodMk measurable_id), fun w => hxb_t (z.1, w)⟩
          have h1 : |gn (φ k) t z| ≤ |gn (φ k) t z| * ang z.2 ^ 2 :=
            le_mul_of_one_le_right (abs_nonneg _) (by rw [ang_sq]; linarith [sq_nonneg ‖z.2‖])
          rw [Real.norm_eq_abs]
          exact h1.trans
            (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg (Real.sqrt_nonneg _) hBt) z.2 _ (h7.2 z.2))
        have hi1 : Integrable (fun z : NearPhase => gn (φ k) t z • z.2) := by
          refine (hW_phase.const_mul (C7 * Bt)).mono' (hgn_t_m.smul measurable_snd).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hnv : ‖z.2‖ ≤ ang z.2 ^ 2 := by rw [ang_sq]; nlinarith [sq_nonneg (‖z.2‖ - 1)]
          have h7 := lin_xBound_to_nearVBound (g := fun w => gn (φ k) t (z.1, w)) hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hBt
            ⟨hgn_t_m.comp (measurable_const.prodMk measurable_id), fun w => hxb_t (z.1, w)⟩
          exact (mul_le_mul_of_nonneg_left hnv (abs_nonneg _)).trans
            (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg (Real.sqrt_nonneg _) hBt) z.2 _ (h7.2 z.2))
        have hi2 : Integrable (fun z : NearPhase => ‖z.2‖ ^ 2 * gn (φ k) t z) := by
          refine (hW_phase.const_mul (C7 * Bt)).mono'
            (((continuous_norm.measurable.comp measurable_snd).pow_const 2).mul hgn_t_m).aestronglyMeasurable
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
          have hnv : ‖z.2‖ ^ 2 ≤ ang z.2 ^ 2 := by rw [ang_sq]; linarith
          have h7 := lin_xBound_to_nearVBound (g := fun w => gn (φ k) t (z.1, w)) hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hBt
            ⟨hgn_t_m.comp (measurable_const.prodMk measurable_id), fun w => hxb_t (z.1, w)⟩
          exact (mul_le_mul_of_nonneg_left hnv (abs_nonneg _)).trans
            (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg (Real.sqrt_nonneg _) hBt) z.2 _ (h7.2 z.2))
        have hcoord (j : Fin 3) : Integrable (fun z : NearPhase => gn (φ k) t z * z.2 j) ∧
            (∫ z : NearPhase, gn (φ k) t z * z.2 j) = 0 := by
          let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
          have hLi := L.integrable_comp hi1
          have hLc := L.integral_comp_comm hi1
          have hzero : (∫ z : NearPhase, gn (φ k) t z • z.2) j = 0 := by
            change (momentum3D (gn (φ k) t)) j = 0; rw [hzm.2.1]; rfl
          have hLz (z : NearPhase) : L (gn (φ k) t z • z.2) = gn (φ k) t z * z.2 j := by
            simp only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
          refine ⟨hLi.congr (Eventually.of_forall hLz), ?_⟩
          exact ((integral_congr_ae (Eventually.of_forall hLz)).symm.trans hLc).trans hzero
        fin_cases i
        · change (∫ z : NearPhase, gn (φ k) t z * 1) = 0
          simp only [mul_one]
          exact hzm.1
        · have heq' : (fun z : NearPhase => gn (φ k) t z * (z.2 0 - u 0)) =
              fun z => gn (φ k) t z * z.2 0 - u 0 * gn (φ k) t z := by funext z; ring
          change (∫ z : NearPhase, gn (φ k) t z * (z.2 0 - u 0)) = 0
          rw [heq', integral_sub (hcoord 0).1 (hi0.const_mul _), (hcoord 0).2, integral_const_mul,
            show (∫ z, gn (φ k) t z) = 0 from hzm.1]; ring
        · have heq' : (fun z : NearPhase => gn (φ k) t z * (z.2 1 - u 1)) =
              fun z => gn (φ k) t z * z.2 1 - u 1 * gn (φ k) t z := by funext z; ring
          change (∫ z : NearPhase, gn (φ k) t z * (z.2 1 - u 1)) = 0
          rw [heq', integral_sub (hcoord 1).1 (hi0.const_mul _), (hcoord 1).2, integral_const_mul,
            show (∫ z, gn (φ k) t z) = 0 from hzm.1]; ring
        · have heq' : (fun z : NearPhase => gn (φ k) t z * (z.2 2 - u 2)) =
              fun z => gn (φ k) t z * z.2 2 - u 2 * gn (φ k) t z := by funext z; ring
          change (∫ z : NearPhase, gn (φ k) t z * (z.2 2 - u 2)) = 0
          rw [heq', integral_sub (hcoord 2).1 (hi0.const_mul _), (hcoord 2).2, integral_const_mul,
            show (∫ z, gn (φ k) t z) = 0 from hzm.1]; ring
        · change (∫ z : NearPhase, gn (φ k) t z * (‖z.2 - u‖ ^ 2 - 3 * temp)) = 0
          have hexp (z : NearPhase) : gn (φ k) t z * (‖z.2 - u‖ ^ 2 - 3 * temp) =
              ‖z.2‖ ^ 2 * gn (φ k) t z - 2 * u 0 * (gn (φ k) t z * z.2 0) -
                2 * u 1 * (gn (φ k) t z * z.2 1) - 2 * u 2 * (gn (φ k) t z * z.2 2) +
                (‖u‖ ^ 2 - 3 * temp) * gn (φ k) t z := by
            rw [norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_three]; ring
          simp_rw [hexp]
          have hiA : Integrable (fun z : NearPhase => ‖z.2‖ ^ 2 * gn (φ k) t z -
              2 * u 0 * (gn (φ k) t z * z.2 0)) := hi2.sub ((hcoord 0).1.const_mul (2 * u 0))
          have hiB : Integrable (fun z : NearPhase => ‖z.2‖ ^ 2 * gn (φ k) t z -
              2 * u 0 * (gn (φ k) t z * z.2 0) - 2 * u 1 * (gn (φ k) t z * z.2 1)) :=
            hiA.sub ((hcoord 1).1.const_mul (2 * u 1))
          have hiC : Integrable (fun z : NearPhase => ‖z.2‖ ^ 2 * gn (φ k) t z -
              2 * u 0 * (gn (φ k) t z * z.2 0) - 2 * u 1 * (gn (φ k) t z * z.2 1) -
                2 * u 2 * (gn (φ k) t z * z.2 2)) :=
            hiB.sub ((hcoord 2).1.const_mul (2 * u 2))
          rw [integral_add hiC (hi0.const_mul _), integral_sub hiB ((hcoord 2).1.const_mul _),
            integral_sub hiA ((hcoord 1).1.const_mul _), integral_sub hi2 ((hcoord 0).1.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            (hcoord 0).2, (hcoord 1).2, (hcoord 2).2, show (∫ z, gn (φ k) t z) = 0 from hzm.1,
            show (∫ z, ‖z.2‖ ^ 2 * gn (φ k) t z) = 0 from hzm.2.2]
          ring
      have hbas_0 : (∫ z : NearPhase, gn (φ k) t z * linBasis m0 temp u i z.2) = 0 := by
        have heq' : (fun z : NearPhase => gn (φ k) t z * linBasis m0 temp u i z.2) =
            fun z => (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹ *
              (gn (φ k) t z * linRawBasis u temp i z.2) := by funext z; unfold linBasis M; ring
        rw [heq', integral_const_mul, hraw_0, mul_zero]
      rw [hbas_0, mul_zero]
    have hrhs_0 : (∫ p : ℝ × NearPhase, (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) = 0 :=
      tendsto_nhds_unique (hweak_α.congr hlhs_0) tendsto_const_nhds
    -- Identify `∫_{μ01} (g / √M) * ψ = ∫ t in J, α t ^ 2`!
    have hg_L2_01 : MemLp (fun p : ℝ × NearPhase => g p.1 p.2 / Real.sqrt (M p.2.2)) 2 μ01 :=
      hL2_of g hgm 1 ENNReal.one_lt_top fun t ht => hg_slice t ⟨ht.1.le, ht.2.le⟩
    have hint_gψ : Integrable (fun p : ℝ × NearPhase => (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := hg_L2_01.integrable_mul hψ_L2
    have hJm : MeasurableSet J := measurableSet_Ioo
    have hα_sq_0 : (∫ t in J, α t ^ 2) = 0 := by
      have hprod : (∫ p : ℝ × NearPhase, (g p.1 p.2 / Real.sqrt (M p.2.2)) * ψ p ∂μ01) =
          ∫ t in Ioo (0 : ℝ) 1, ∫ z : NearPhase, (g t z / Real.sqrt (M z.2)) * ψ (t, z) :=
        integral_prod _ hint_gψ
      have hind : (fun t : ℝ => ∫ z : NearPhase, (g t z / Real.sqrt (M z.2)) * ψ (t, z)) =
          J.indicator (fun t => α t ^ 2) := by
        funext t
        by_cases ht : t ∈ J
        · rw [Set.indicator_of_mem ht]
          have heq : (fun z : NearPhase => (g t z / Real.sqrt (M z.2)) * ψ (t, z)) =
              fun z => α t * (g t z * linBasis m0 temp u i z.2) := by
            funext z; unfold ψ; field_simp [(Real.sqrt_pos.mpr (hMp z.2)).ne']
          rw [heq, integral_const_mul]
          have hgt_int : Integrable (fun z : NearPhase => g t z * linBasis m0 temp u i z.2) := by
            have h1 : Integrable (fun z : NearPhase => g t z ^ 2 / M z.2) := by
              refine ⟨(((hgm.comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd)).aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_norm]
              have heq' : (fun z : NearPhase => ENNReal.ofReal ‖g t z ^ 2 / M z.2‖) =
                  fun z => ENNReal.ofReal (g t z ^ 2 / M z.2) := by
                funext z; rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp z.2).le)]
              rw [heq']; exact lt_of_le_of_lt (hg_slice t ⟨by linarith [ht.1], by linarith [ht.2]⟩) ENNReal.one_lt_top
            obtain ⟨h2, _⟩ := near_lift_integral (fun v => linBasis m0 temp u i v ^ 2 * M v)
              (((he_meas i).pow_const 2).mul hMm) (he2M_int i)
            refine (h1.add h2).mono'
              ((hgm.comp (measurable_const.prodMk measurable_id)).mul ((he_meas i).comp measurable_snd)).aestronglyMeasurable
              (Eventually.of_forall fun z => ?_)
            change |g t z * linBasis m0 temp u i z.2| ≤ g t z ^ 2 / M z.2 + linBasis m0 temp u i z.2 ^ 2 * M z.2
            have hsq := sq_nonneg (|g t z| / Real.sqrt (M z.2) - |linBasis m0 temp u i z.2| * Real.sqrt (M z.2))
            have hmid : (|g t z| / Real.sqrt (M z.2)) * (|linBasis m0 temp u i z.2| * Real.sqrt (M z.2)) =
                |g t z * linBasis m0 temp u i z.2| := by
              rw [abs_mul]; field_simp [(Real.sqrt_pos.mpr (hMp z.2)).ne']
            have hsq1 : (|g t z| / Real.sqrt (M z.2)) ^ 2 = g t z ^ 2 / M z.2 := by
              rw [div_pow, sq_abs, Real.sq_sqrt (hMp z.2).le]
            have hsq2 : (|linBasis m0 temp u i z.2| * Real.sqrt (M z.2)) ^ 2 = linBasis m0 temp u i z.2 ^ 2 * M z.2 := by
              rw [mul_pow, sq_abs, Real.sq_sqrt (hMp z.2).le]
            rw [sub_sq, hsq1, hsq2, mul_assoc, hmid] at hsq
            linarith [abs_nonneg (g t z * linBasis m0 temp u i z.2)]
          have hgt_int' : Integrable (fun z : Torus3 × Vec3 => g t z * linBasis m0 temp u i z.2)
              ((volume : Measure Torus3).prod (volume : Measure Vec3)) := hgt_int
          have hsplit : (∫ z : NearPhase, g t z * linBasis m0 temp u i z.2) = ∫ x : Torus3, coeff g i t x :=
            integral_prod _ hgt_int'
          have hαt : α t = ∫ x : Torus3, coeff g i t x := if_pos ht
          rw [hsplit, hαt, sq]
        · have hαt : α t = 0 := if_neg ht
          have hψ0 (z : NearPhase) : ψ (t, z) = 0 := by
            change α t * linBasis m0 temp u i z.2 * Real.sqrt (M z.2) = 0
            rw [hαt, zero_mul, zero_mul]
          rw [Set.indicator_of_notMem ht]
          simp only [hψ0, mul_zero, integral_zero]
      have hindJ : (∫ t in Ioo (0 : ℝ) 1, J.indicator (fun t => α t ^ 2) t) = ∫ t in J, α t ^ 2 := by
        rw [integral_indicator hJm, Measure.restrict_restrict hJm, Set.inter_eq_left.mpr hJ_sub01]
      rw [← hindJ, ← hind]
      exact hprod.symm.trans hrhs_0
    have hα_int2 : IntegrableOn (fun t : ℝ => α t ^ 2) J volume := by
      have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) J volume :=
        integrableOn_const (by unfold J; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      refine Integrable.mono' hone (hαm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hJm] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _), show α t = ∫ x : Torus3, coeff g i t x from if_pos ht]
      exact hα_bd t ht
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hα_int2).mp hα_sq_0
    filter_upwards [hae0, ae_restrict_mem hJm] with t ht0 htJ
    have hsq0 : α t ^ 2 = 0 := ht0
    have hα0 := (pow_eq_zero_iff two_ne_zero).mp hsq0
    rwa [show α t = ∫ x : Torus3, coeff g i t x from if_pos htJ] at hα0
  -- Step E: Apply `lin_hydro_transport_zero` at `s0 = 1/16 ≠ 0` for a.e. `t ∈ J`!
  have hdg_J : ∀ᵐ t : ℝ ∂(volume.restrict J), ∀ᵐ z : NearPhase ∂volume, dg t z = 0 := by
    have hmono1 : (volume.restrict J).prod (volume : Measure NearPhase) ≤
        (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume :=
      Measure.prod_mono (Measure.restrict_mono hJ_sub le_rfl) le_rfl
    have h1 := Measure.absolutelyContinuous_of_le hmono1 hdg_zero
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hdg_m measurable_const)).mp h1
  have hdg_J_shift : ∀ᵐ t : ℝ ∂(volume.restrict J), ∀ᵐ z : NearPhase ∂volume, dg (t + s0) (@v_shift3D β s0 z) = 0 := by
    let Tmap : ℝ × NearPhase → ℝ × NearPhase := fun p => (p.1 + s0, @v_shift3D β s0 p.2)
    have hT_mp : MeasurePreserving Tmap ((volume.restrict J).prod volume)
        ((volume.restrict (Ioo (5 / 16 : ℝ) (11 / 16))).prod volume) := by
      have h1 : MeasurePreserving (fun t : ℝ => t + s0) (volume.restrict J)
          (volume.restrict (Ioo (5 / 16 : ℝ) (11 / 16))) := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) s0
        have him : (fun t : ℝ => t + s0) ⁻¹' Ioo (5 / 16 : ℝ) (11 / 16) = J := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioo, J, s0]; constructor <;> intro h <;> constructor <;> linarith
        have h2 := hmp.restrict_preimage (s := Ioo (5 / 16 : ℝ) (11 / 16)) measurableSet_Ioo
        rwa [him] at h2
      exact h1.prod (@v_near_shift_mp β s0)
    have hmono2 : (volume.restrict (Ioo (5 / 16 : ℝ) (11 / 16))).prod (volume : Measure NearPhase) ≤
        (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume :=
      Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) le_rfl) le_rfl
    have h1 := hT_mp.quasiMeasurePreserving.ae (Measure.absolutelyContinuous_of_le hmono2 hdg_zero)
    have hm_s : Measurable (fun p : ℝ × NearPhase => dg (p.1 + s0) (@v_shift3D β s0 p.2)) :=
      hdg_m.comp ((measurable_fst.add measurable_const).prodMk ((@v_near_shift_mp β s0).measurable.comp measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm_s measurable_const)).mp h1
  have htrans_J : ∀ᵐ t : ℝ ∂(volume.restrict J), ∀ᵐ z : NearPhase ∂volume,
      g (t + s0) (@v_shift3D β s0 z) = g t z := by
    have hm1 : Measurable (fun p : ℝ × NearPhase => g (p.1 + s0) (@v_shift3D β s0 p.2)) :=
      hgm.comp ((measurable_fst.add measurable_const).prodMk ((@v_near_shift_mp β s0).measurable.comp measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hgm)).mp htrans_ae
  have hcoeff_all_zero : ∀ᵐ t : ℝ ∂(volume.restrict J), ∀ i : Fin 5, ∀ᵐ x : Torus3 ∂volume,
      coeff g i t x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdg_J, hdg_J_shift, htrans_J,
      ae_all_iff.mpr hmean_zero] with t ht hdg0 hdg1 htr hmn
    have hci_int (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin 5) : Integrable (coeff g i τ) := by
      have h1 := hcs_torus (g τ) (hgm.comp (measurable_const.prodMk measurable_id))
        (hg_slice τ hτ) (linBasis m0 temp u i) (he_meas i) (he2M_int i)
      rw [he2M_val i, ENNReal.ofReal_one] at h1
      have hi2 : Integrable (fun x : Torus3 => coeff g i τ x ^ 2) := by
        refine ⟨(((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have heq : (fun x : Torus3 => ENNReal.ofReal ‖coeff g i τ x ^ 2‖) =
            fun x => ENNReal.ofReal (coeff g i τ x ^ 2) := by funext x; rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [heq]; exact lt_of_le_of_lt h1 ENNReal.one_lt_top
      refine (hi2.add (integrable_const (1 : ℝ))).mono'
        ((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      change |coeff g i τ x| ≤ coeff g i τ x ^ 2 + 1
      nlinarith [sq_nonneg (|coeff g i τ x| - 1), sq_abs (coeff g i τ x)]
    have heq_hydro : ∀ᵐ z : NearPhase ∂volume,
        (∑ i : Fin 5, coeff g i (t + s0) (@v_shift3D β s0 z).1 * linBasis m0 temp u i z.2) =
        (∑ i : Fin 5, coeff g i t z.1 * linBasis m0 temp u i z.2) := by
      filter_upwards [hdg0, hdg1, htr] with z h0z h1z htz
      have h0' : g t z = (∑ i : Fin 5, coeff g i t z.1 * linBasis m0 temp u i z.2) * M z.2 :=
        sub_eq_zero.mp h0z
      have h1' : g (t + s0) (@v_shift3D β s0 z) =
          (∑ i : Fin 5, coeff g i (t + s0) (@v_shift3D β s0 z).1 * linBasis m0 temp u i z.2) * M z.2 :=
        sub_eq_zero.mp h1z
      have heqM : (∑ i : Fin 5, coeff g i (t + s0) (@v_shift3D β s0 z).1 * linBasis m0 temp u i z.2) * M z.2 =
          (∑ i : Fin 5, coeff g i t z.1 * linBasis m0 temp u i z.2) * M z.2 := by
        rw [← h1', ← h0', htz]
      exact mul_right_cancel₀ (hMp z.2).ne' heqM
    exact v_lin_hydro_transport_zero (speed := β) hm0 htemp hs0_pos.ne'
      (hci_int (t + s0) ⟨by linarith [ht.1], by unfold s0; linarith [ht.2]⟩)
      (hci_int t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hmn heq_hydro
  have hsum_zero : (∑ i : Fin 5, ∫⁻ t in J, ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm_t : Measurable (fun t : ℝ => ∫⁻ x : Torus3, ENNReal.ofReal (coeff g i t x ^ 2)) :=
      Measurable.lintegral_prod_right (f := fun (t : ℝ) (x : Torus3) => ENNReal.ofReal (coeff g i t x ^ 2))
        (ENNReal.measurable_ofReal.comp ((hcoeff_m g hgm i).pow_const 2))
    refine (lintegral_eq_zero_iff hm_t).mpr ?_
    filter_upwards [hcoeff_all_zero] with t ht
    have hm_x : Measurable (fun x : Torus3 => ENNReal.ofReal (coeff g i t x ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((hcoeff_m g hgm i).comp (measurable_const.prodMk measurable_id)).pow_const 2)
    refine (lintegral_eq_zero_iff hm_x).mpr ?_
    filter_upwards [ht i] with x hx
    simp [hx]
  rw [hsum_zero] at hcoeff_g_pos
  have hpos3 : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 160) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hcoeff_g_pos hpos3

end BoltzmannRelaxation.PartII
