-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.Barrier
public import BoltzmannRelaxation.Proofs.PartA_Main

@[expose] public section

/-!
# Part G: Uniform Gaussian Bound (`thm:G`, Theorem 2.4)

Proves `thm_G_proved` from:
1. `gronwall_zero_of_le_integral` and `mild_planar_unique` (`L¹(⟨v⟩²)` uniqueness for `p > 6`,
   upgrading any `p > 6` solution with Gaussian initial datum to `p = 12` via `hZ6`);
2. Exact Duhamel equivalence (`duhamel_eq_ac` and `ac_of_duhamel_eq`);
3. `thm_A_proved` (at `p = 12`), `lem_loss` (`C₄`), `lem_barrier_proved`, monotone Duhamel
   iteration `g_{n+1}` with frozen loss rate `ν_f`, and `L¹(⟨v⟩²)` Gronwall uniqueness for
   `d = f - g ≥ 0`.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ### 1. Gronwall zero lemma and `IsMildPlanarSol` monotonicity in `p` -/

/-- If `E : ℝ → ℝ` is measurable, satisfies `0 ≤ E t ≤ B` on `[0, T]`, and
`E t ≤ L * ∫ s in (0 : ℝ)..t, E s` for all `t ∈ [0, T]` with `L ≥ 0`, then `E t = 0` on `[0, T]`. -/
lemma gronwall_zero_of_le_integral {T B L : ℝ} (_hT : 0 ≤ T) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    {E : ℝ → ℝ} (hE_meas : Measurable E)
    (hE_bd : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t ∧ E t ≤ B)
    (hE_gron : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ L * ∫ s in (0 : ℝ)..t, E s) :
    ∀ t ∈ Icc (0 : ℝ) T, E t = 0 := by
  have hE_int : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable E volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      hE_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbd := hE_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
    rw [Real.norm_of_nonneg hbd.1]
    exact hbd.2
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      E t ≤ B * (L * t) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using (hE_bd t ht).2
    | succ n ih =>
      intro t ht
      have hmono : (∫ s in (0 : ℝ)..t, E s) ≤
          ∫ s in (0 : ℝ)..t, B * (L * s) ^ n / (Nat.factorial n : ℝ) := by
        refine intervalIntegral.integral_mono_on ht.1 (hE_int t ht) ?_ fun s hs =>
          ih s ⟨hs.1, le_trans hs.2 ht.2⟩
        exact ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _).intervalIntegrable _ _
      have heval : (∫ s in (0 : ℝ)..t, B * (L * s) ^ n / (Nat.factorial n : ℝ)) =
          (B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1)) := by
        have hrew : (fun s : ℝ => B * (L * s) ^ n / (Nat.factorial n : ℝ)) =
            fun s => (B * L ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have hstep : E t ≤ L * ((B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1))) :=
        le_trans (hE_gron t ht) (mul_le_mul_of_nonneg_left (hmono.trans_eq heval) hL)
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hrhs : L * ((B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1))) =
          B * (L * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [hfac, mul_pow, pow_succ, pow_succ]
        field_simp
      linarith
  intro t ht
  have htend : Tendsto (fun n : ℕ => B * (L * t) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (L * t) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero
    have h2 := h1.const_mul B
    simpa [mul_div_assoc] using h2
  have hle0 : E t ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun n => hiter n t ht)
  exact le_antisymm hle0 (hE_bd t ht).1

/-- Monotonicity of `weightedSupENN1D` in the weight exponent `p`. -/
lemma weightedSupENN1D_mono_p {q1 q2 : ℝ} (hq : q2 ≤ q1) (g : Torus1 × Vec3 → ℝ) :
    weightedSupENN1D q2 g ≤ weightedSupENN1D q1 g := by
  refine essSup_mono_ae (Eventually.of_forall fun xv => ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang xv.2) hq) (abs_nonneg _)

/-- Monotonicity of `IsMildPlanarSol` when lowering the weight exponent `q2 ≤ q1`. -/
lemma IsMildPlanarSol.mono_p {q1 q2 : ℝ} (hq : q2 ≤ q1) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol q1 f) : IsMildPlanarSol q2 f where
  meas := hsol.meas
  nonneg := hsol.nonneg
  bounded_on_Icc T hT := by
    obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc T hT
    exact ⟨M, hM0, fun t ht => le_trans (weightedSupENN1D_mono_p hq (f t)) (hM t ht)⟩
  mild_eq := hsol.mild_eq

/-! ### 2. `∫ ⟨v⟩² Q⁺(A, B)` identity, `Q⁺` a.e. monotonicity, and `L¹(⟨v⟩²)` uniqueness -/

/-- Antipodal map on `𝕊²` preserves `sphereProb`. -/
lemma sphereProb_neg_mp :
    MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  refine ⟨hmp_area.measurable, ?_⟩
  unfold sphereProb
  rw [Measure.map_smul]
  · congr 1; exact hmp_area.map_eq
  · exact hmp_area.measurable.aemeasurable

/-- Sphere average of `⟨v'⟩²` equals `(⟨v⟩² + ⟨w⟩²) / 2` by antipodal symmetry `σ ↦ -σ`
and collision energy conservation. -/
lemma integral_ang_vPost_sq (v w : Vec3) :
    (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) =
      (1 / 2 : ℝ) * (ang v ^ 2 + ang w ^ 2) := by
  have hcont_v : Continuous (fun σ : Sphere2 => ang (vPost v w σ.1) ^ 2) := by
    unfold ang angR vPost; fun_prop
  have hcont_w : Continuous (fun σ : Sphere2 => ang (wPost v w σ.1) ^ 2) := by
    unfold ang angR wPost; fun_prop
  have hint_v : Integrable (fun σ : Sphere2 => ang (vPost v w σ.1) ^ 2) sphereProb :=
    hcont_v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_w : Integrable (fun σ : Sphere2 => ang (wPost v w σ.1) ^ 2) sphereProb :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap : (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) =
      ∫ σ : Sphere2, ang (wPost v w σ.1) ^ 2 ∂sphereProb := by
    let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
    have hfNeg_emb : MeasurableEmbedding fNeg :=
      (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
        ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
        ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
    rw [← sphereProb_neg_mp.integral_comp hfNeg_emb]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only
    have hv' : vPost v w (-σ.1) = wPost v w σ.1 := by
      simp [vPost, wPost, smul_neg, sub_eq_add_neg]
    rw [hv']
  have hsum : (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) +
      (∫ σ : Sphere2, ang (wPost v w σ.1) ^ 2 ∂sphereProb) = ang v ^ 2 + ang w ^ 2 := by
    rw [← integral_add hint_v hint_w]
    have hpt : ∀ σ : Sphere2, ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
        ang v ^ 2 + ang w ^ 2 := fun σ => by
      rw [ang_sq, ang_sq, ang_sq, ang_sq]
      have he := norm_sq_vPost_add_wPost v w σ
      linarith
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  linarith

/-- Exact energy-weighted gain identity: for nonnegative measurable `A, B : ℝ³ → ℝ` with finite
`‖·‖_p` (`p > 6`),
`∫ v, ⟨v⟩² Q⁺(A, B)(v) = (1/2) ∫ v, ⟨v⟩² A(v) ν_B(v) + (1/2) ∫ v, ⟨v⟩² B(v) ν_A(v)`. -/
lemma integral_ang_sq_mul_Qplus
    {p MA MB : ℝ} (hp : 6 < p) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {A B : Vec3 → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_nn : ∀ v, 0 ≤ A v) (hB_nn : ∀ v, 0 ≤ B v)
    (hA_bd : weightedSupENNVel p A ≤ ENNReal.ofReal MA)
    (hB_bd : weightedSupENNVel p B ≤ ENNReal.ofReal MB) :
    (∫ v : Vec3, ang v ^ 2 * Qplus A B v) =
      (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) +
      (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (B v * nu A v)) := by
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_meas : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨hg_int, hlAB_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMA hMB zero_le_one hA_meas hB_meas hψ_meas hA_nn hB_nn hA_bd hB_bd hψ_bd
  obtain ⟨_, hlBA_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMB hMA zero_le_one hB_meas hA_meas hψ_meas hB_nn hA_nn hB_bd hA_bd hψ_bd
  have habs_ψ : ∀ v : Vec3, |ψ v| = ang v ^ 2 := fun v => abs_of_nonneg (sq_nonneg (ang v))
  have hg_int' : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 * (A (vPost q.1.1 q.1.2 q.2.1) * B (wPost q.1.1 q.1.2 q.2.1)))) collMeasure := by
    convert hg_int using 1; ext q; rw [habs_ψ]; ring
  have hlhs_coll : (∫ v : Vec3, ang v ^ 2 * Qplus A B v) =
      ∫ q : (Vec3 × Vec3) × Sphere2,
        ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 * (A (vPost q.1.1 q.1.2 q.2.1) * B (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure := by
    rw [integral_prod _ hg_int', integral_prod _ hg_int'.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold Qplus; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => by dsimp only; ring)
  have hexch := collision_exchange_integral
    (fun v _ v' w' => ang v ^ 2 * (A v' * B w'))
    (((measurable_ang.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
      ((hA_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hB_meas.comp (measurable_snd.comp measurable_snd))))
    hg_int'
  have hAB_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlAB_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (A vw.1 * B vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) := by
      ext vw; simp [habs_ψ]
    rwa [hrew] at h1
  have hBA_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlBA_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (B vw.1 * A vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (B vw.1 * A vw.2) := by
      ext vw; simp [habs_ψ]
    rw [hrew] at h1
    have hswap := h1.swap
    convert hswap using 1
    ext vw; simp only [Function.comp, Prod.swap, norm_sub_rev]; ring
  have hpost_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))) collMeasure := by
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))) := by
      have hv : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
        unfold vPost; fun_prop
      exact ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        (((measurable_ang.comp hv).pow_const 2).mul
          ((hA_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hB_meas.comp (measurable_snd.comp measurable_fst)))))
    have hdom : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) * (A q.1.1 * B q.1.2)) collMeasure := by
      have hvw : Integrable (fun vw : Vec3 × Vec3 =>
          ‖vw.1 - vw.2‖ * (ang vw.1 ^ 2 + ang vw.2 ^ 2) * (A vw.1 * B vw.2)) (volume.prod volume) := by
        have hsum := hAB_vw_int.add hBA_vw_int
        convert hsum using 1; ext vw; dsimp only [Pi.add_apply]; ring
      simpa using hvw.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hnn : 0 ≤ ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (hA_nn _) (hB_nn _)))
    rw [Real.norm_of_nonneg hnn]
    have hle : ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 ≤ ang q.1.1 ^ 2 + ang q.1.2 ^ 2 := by
      rw [ang_sq, ang_sq, ang_sq]
      have he := norm_sq_vPost_add_wPost q.1.1 q.1.2 q.2
      nlinarith [sq_nonneg ‖wPost q.1.1 q.1.2 q.2.1‖]
    have hfac : 0 ≤ ‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (hA_nn _) (hB_nn _))
    calc ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))
        = (‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2)) * ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 := by ring
      _ ≤ (‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2)) * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hle hfac
      _ = ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) * (A q.1.1 * B q.1.2) := by ring
  rw [hlhs_coll, hexch, integral_prod _ hpost_int]
  have hinner : ∀ vw : Vec3 × Vec3,
      (∫ σ : Sphere2, ‖vw.1 - vw.2‖ * (ang (vPost vw.1 vw.2 σ.1) ^ 2 * (A vw.1 * B vw.2)) ∂sphereProb) =
      (1 / 2 : ℝ) * (‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) +
      (1 / 2 : ℝ) * (‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2)) := by
    intro vw
    have hpull : (fun σ : Sphere2 =>
        ‖vw.1 - vw.2‖ * (ang (vPost vw.1 vw.2 σ.1) ^ 2 * (A vw.1 * B vw.2))) =
        fun σ => (‖vw.1 - vw.2‖ * (A vw.1 * B vw.2)) * ang (vPost vw.1 vw.2 σ.1) ^ 2 := by
      ext σ; ring
    rw [hpull, integral_const_mul, integral_ang_vPost_sq vw.1 vw.2]; ring
  simp_rw [hinner]
  rw [integral_add (hAB_vw_int.const_mul _) (hBA_vw_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have heq1 : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) =
      ∫ v : Vec3, ang v ^ 2 * (A v * nu B v) := by
    rw [integral_prod _ hAB_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  have heq2 : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) =
      ∫ v : Vec3, ang v ^ 2 * (B v * nu A v) := by
    rw [integral_prod_symm _ hBA_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev]; ring)
  rw [heq1, heq2]

/-- If `A` has `weightedSupENNVel p ≤ MA` (`p > 6`) and `0 ≤ B` is measurable with `weightedSupENNVel p ≤ MB`,
then `∫ v, ⟨v⟩² A(v) ν_B(v) ≤ (2 * MA * ∫ ⟨v⟩^{-(p-3)}) * ∫ w, ⟨w⟩² B(w)`. -/
lemma integral_ang_sq_mul_nu_le
    {p MA MB : ℝ} (hp : 6 < p) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {A B : Vec3 → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_nn : ∀ v, 0 ≤ A v) (hB_nn : ∀ v, 0 ≤ B v)
    (hA_bd : weightedSupENNVel p A ≤ ENNReal.ofReal MA)
    (hB_bd : weightedSupENNVel p B ≤ ENNReal.ofReal MB) :
    (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) ≤
      (2 * MA * (∫ v : Vec3, ang v ^ (-(p - 3)))) * (∫ w : Vec3, ang w ^ 2 * B w) := by
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_meas : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨_, hlAB_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMA hMB zero_le_one hA_meas hB_meas hψ_meas hA_nn hB_nn hA_bd hB_bd hψ_bd
  have hAB_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlAB_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (A vw.1 * B vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) := by
      ext vw; simp [ψ, abs_of_nonneg (sq_nonneg (ang vw.1))]
    rwa [hrew] at h1
  have hB_int : Integrable (fun w : Vec3 => ang w ^ 2 * B w) volume := by
    have hB_ae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * B w ≤ MB := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |B w|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hB_nn w)] at hw
      exact (ENNReal.ofReal_le_ofReal_iff hMB).mp (le_trans hw hB_bd)
    refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul MB).mono'
      ((measurable_ang.pow_const 2).mul hB_meas).aestronglyMeasurable ?_
    filter_upwards [hB_ae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hB_nn w))]
    have hBw : B w ≤ MB * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hw
    have hang2 : ang w ^ 2 * ang w ^ (-p) = ang w ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang w) 2, ← Real.rpow_add (ang_pos w)]; ring_nf
    calc ang w ^ 2 * B w ≤ ang w ^ 2 * (MB * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hBw (sq_nonneg _)
      _ = MB * (ang w ^ 2 * ang w ^ (-p)) := by ring
      _ = MB * ang w ^ (-(p - 2)) := by rw [hang2]
  have hA_ae : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * A v ≤ MA := by
    filter_upwards [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |A v|)) (μ := volume)]
      with v hv
    rw [abs_of_nonneg (hA_nn v)] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hMA).mp (le_trans hv hA_bd)
  have hrhs_int : Integrable (fun vw : Vec3 × Vec3 =>
      (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2)) (volume.prod volume) :=
    ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul (2 * MA)).mul_prod hB_int
  have hlhs_eq : (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) =
      ∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume) := by
    rw [integral_prod _ hAB_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  rw [hlhs_eq]
  have hmono : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) ≤
      ∫ vw : Vec3 × Vec3, (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2) ∂(volume.prod volume) := by
    refine integral_mono_ae hAB_vw_int hrhs_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA_ae] with vw hv
    have hAv : A vw.1 ≤ MA * ang vw.1 ^ (-p) := by
      have hpos : 0 < ang vw.1 ^ p := Real.rpow_pos_of_pos (ang_pos vw.1) p
      rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hv
    have hang3 : ang vw.1 * ang vw.1 ^ 2 * ang vw.1 ^ (-p) = ang vw.1 ^ (-(p - 3)) := by
      have h1 : ang vw.1 * ang vw.1 ^ 2 = ang vw.1 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      rw [h1, ← Real.rpow_add (ang_pos vw.1)]; ring_nf
    have hang_w : ang vw.2 ≤ ang vw.2 ^ 2 := by nlinarith [one_le_ang vw.2]
    have hvw := norm_sub_le_two_ang_mul vw.1 vw.2
    calc ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)
        ≤ (2 * ang vw.1 * ang vw.2) * ang vw.1 ^ 2 * ((MA * ang vw.1 ^ (-p)) * B vw.2) := by
          have h1 : ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 ≤ (2 * ang vw.1 * ang vw.2) * ang vw.1 ^ 2 :=
            mul_le_mul_of_nonneg_right hvw (sq_nonneg _)
          have h2 : A vw.1 * B vw.2 ≤ (MA * ang vw.1 ^ (-p)) * B vw.2 :=
            mul_le_mul_of_nonneg_right hAv (hB_nn _)
          exact mul_le_mul h1 h2 (mul_nonneg (hA_nn _) (hB_nn _))
            (by have := ang_pos vw.1; have := ang_pos vw.2; positivity)
      _ = (2 * MA * (ang vw.1 * ang vw.1 ^ 2 * ang vw.1 ^ (-p))) * (ang vw.2 * B vw.2) := by ring
      _ = (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 * B vw.2) := by rw [hang3]
      _ ≤ (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hang_w (hB_nn _)) ?_
          have := ang_pos vw.1; positivity
  refine le_trans hmono ?_
  rw [integral_prod_mul (f := fun v : Vec3 => 2 * MA * ang v ^ (-(p - 3)))
      (g := fun w : Vec3 => ang w ^ 2 * B w), integral_const_mul]

/-- A.e. monotonicity of `QplusENN`: if `0 ≤ g1 ≤ g2` a.e. on `ℝ³`, then `QplusENN g1 g1 v ≤ QplusENN g2 g2 v`
for a.e. `v ∈ ℝ³`. -/
lemma QplusENN_mono_ae {g1 g2 : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hle : ∀ᵐ v : Vec3 ∂volume, g1 v ≤ g2 v) :
    ∀ᵐ v : Vec3 ∂volume, QplusENN g1 g1 v ≤ QplusENN g2 g2 v := by
  let Bad : Set Vec3 := {u : Vec3 | ¬ (g1 u ≤ g2 u)}
  have hBad_m : MeasurableSet Bad := (measurableSet_le hg1_meas hg2_meas).compl
  let indBad : Vec3 → ℝ≥0∞ := Bad.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_m : Measurable indBad := measurable_const.indicator hBad_m
  let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ v' w' => indBad v' + indBad w'
  have hF_m : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hind_m.comp (measurable_fst.comp measurable_snd)).add (hind_m.comp (measurable_snd.comp measurable_snd))
  have hexch := collision_exchange_lintegral F hF_m
  have hzero_rhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) = 0 := by
    have h1 : ∀ v w : Vec3,
        (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) =
        ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) := fun v w => by
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [h1]
    have hinner : ∀ᵐ v : Vec3 ∂volume,
        (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w)) = 0 := by
      filter_upwards [hle] with v hv
      have hv_not : v ∉ Bad := fun hb => hb hv
      have hv0 : indBad v = 0 := Set.indicator_of_notMem hv_not _
      simp_rw [hv0, zero_add]
      have hmw : Measurable (fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * indBad w) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm)).mul hind_m
      rw [lintegral_eq_zero_iff hmw]
      filter_upwards [hle] with w hw
      have hw_not : w ∉ Bad := fun hb => hb hw
      simp [indBad, Set.indicator_of_notMem hw_not]
    rw [lintegral_eq_zero_iff']
    · exact hinner
    · have hm : Measurable (fun p : Vec3 × Vec3 => ENNReal.ofReal ‖p.1 - p.2‖ * (indBad p.1 + indBad p.2)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm)).mul
          ((hind_m.comp measurable_fst).add (hind_m.comp measurable_snd))
      exact (hm.lintegral_prod_right' (ν := volume)).aemeasurable
  have hzero_lhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) = 0 :=
    hexch.trans hzero_rhs
  have hm_out : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) := by
    have hjoint : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (indBad (vPost q.1.1 q.1.2 q.2.1) + indBad (wPost q.1.1 q.1.2 q.2.1))) := by
      have hv' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    exact (hjoint.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  filter_upwards [(lintegral_eq_zero_iff hm_out).mp hzero_lhs] with v hv
  unfold QplusENN
  have hm_w : Measurable (fun w : Vec3 => ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) := by
    have hjoint : Measurable (fun p : Vec3 × Sphere2 =>
        ENNReal.ofReal ‖v - p.1‖ * (indBad (vPost v p.1 p.2.1) + indBad (wPost v p.1 p.2.1))) := by
      have hv' : Measurable (fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    exact hjoint.lintegral_prod_right' (ν := sphereProb)
  refine lintegral_mono_ae ?_
  filter_upwards [(lintegral_eq_zero_iff hm_w).mp hv] with w hw
  have hm_σ : Measurable (fun σ : Sphere2 =>
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1))) := by
    have hv' : Measurable (fun σ : Sphere2 => vPost v w σ.1) := by unfold vPost; fun_prop
    have hw' : Measurable (fun σ : Sphere2 => wPost v w σ.1) := by unfold wPost; fun_prop
    exact measurable_const.mul ((hind_m.comp hv').add (hind_m.comp hw'))
  refine lintegral_mono_ae ?_
  filter_upwards [(lintegral_eq_zero_iff hm_σ).mp hw] with σ hσ
  by_cases hvw : ‖v - w‖ = 0
  · simp [hvw]
  · have hpos : ENNReal.ofReal ‖v - w‖ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvw))).ne'
    have hsum0 : indBad (vPost v w σ.1) + indBad (wPost v w σ.1) = 0 :=
      (mul_eq_zero.mp hσ).resolve_left hpos
    have h1 : indBad (vPost v w σ.1) = 0 := (add_eq_zero.mp hsum0).1
    have h2 : indBad (wPost v w σ.1) = 0 := (add_eq_zero.mp hsum0).2
    have hle1 : g1 (vPost v w σ.1) ≤ g2 (vPost v w σ.1) := by
      by_contra hbad
      have hmem : vPost v w σ.1 ∈ Bad := hbad
      simp [indBad, Set.indicator_of_mem hmem] at h1
    have hle2 : g1 (wPost v w σ.1) ≤ g2 (wPost v w σ.1) := by
      by_contra hbad
      have hmem : wPost v w σ.1 ∈ Bad := hbad
      simp [indBad, Set.indicator_of_mem hmem] at h2
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul hle1 hle2 (hg1_nn _) (hg2_nn _)) (norm_nonneg _))

/-- A.e. monotonicity of Bochner `Qplus` for nonnegative `g1 ≤ᵐ g2` with finite `‖·‖_p`. -/
lemma Qplus_mono_ae {p : ℝ} (hp : 6 < p) {g1 g2 : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 < ⊤) (hg2_bd : weightedSupENNVel p g2 < ⊤)
    (hle : ∀ᵐ v : Vec3 ∂volume, g1 v ≤ g2 v) :
    ∀ᵐ v : Vec3 ∂volume, Qplus g1 g1 v ≤ Qplus g2 g2 v := by
  have hm_Q : ∀ (a : Vec3 → ℝ), Measurable a → Measurable (QplusENN a a) := by
    intro a ha
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * a (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((ha.comp (by fun_prop)).mul (ha.comp (by fun_prop))))
    exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have h1_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN g1 g1 v < ⊤ :=
    ae_lt_top (hm_Q g1 hg1_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hg1_meas hg1_meas hg1_nn hg1_nn hg1_bd hg1_bd).ne
  have h2_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN g2 g2 v < ⊤ :=
    ae_lt_top (hm_Q g2 hg2_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hg2_meas hg2_meas hg2_nn hg2_nn hg2_bd hg2_bd).ne
  filter_upwards [QplusENN_mono_ae hg1_meas hg2_meas hg1_nn hg2_nn hle, h1_fin, h2_fin] with v hv h1 h2
  rw [Qplus_eq_toReal_QplusENN hg1_meas hg1_meas hg1_nn hg1_nn h1,
      Qplus_eq_toReal_QplusENN hg2_meas hg2_meas hg2_nn hg2_nn h2]
  exact ENNReal.toReal_mono h2.ne hv

/-- Monotone convergence for `Qplus`: if `0 ≤ g_n ≤ g_{n+1}` a.e., `g_n ≤ f` everywhere,
`g = (⨆ n, ofReal (g_n)).toReal`, and `weightedSupENNVel p f < ⊤`, then for a.e. `v`,
`⨆ n, ENNReal.ofReal (Qplus (g_n) (g_n) v) = ENNReal.ofReal (Qplus g g v)`. -/
lemma Qplus_iSup_of_monotone_ae {p : ℝ} (hp : 6 < p)
    {gn : ℕ → Vec3 → ℝ} {f : Vec3 → ℝ}
    (hgn_meas : ∀ n, Measurable (gn n)) (hf_meas : Measurable f)
    (hgn_nn : ∀ n v, 0 ≤ gn n v) (hgn_le : ∀ n v, gn n v ≤ f v)
    (hf_nn : ∀ v, 0 ≤ f v) (hf_bd : weightedSupENNVel p f < ⊤)
    (hmono : ∀ n, ∀ᵐ v : Vec3 ∂volume, gn n v ≤ gn (n + 1) v) :
    let g : Vec3 → ℝ := fun v => (⨆ n : ℕ, ENNReal.ofReal (gn n v)).toReal
    ∀ᵐ v : Vec3 ∂volume,
      (⨆ n : ℕ, ENNReal.ofReal (Qplus (gn n) (gn n) v)) = ENNReal.ofReal (Qplus g g v) := by
  intro g
  have hg_meas : Measurable g :=
    ENNReal.measurable_toReal.comp (Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (hgn_meas n))
  have hg_nn : ∀ v, 0 ≤ g v := fun _ => ENNReal.toReal_nonneg
  have hg_le : ∀ v, g v ≤ f v := fun v => by
    have hsup : (⨆ n : ℕ, ENNReal.ofReal (gn n v)) ≤ ENNReal.ofReal (f v) :=
      iSup_le fun n => ENNReal.ofReal_le_ofReal (hgn_le n v)
    simpa [ENNReal.toReal_ofReal (hf_nn v)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  have hgn_bd : ∀ n, weightedSupENNVel p (gn n) < ⊤ := fun n =>
    lt_of_le_of_lt (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
      rw [abs_of_nonneg (hgn_nn n v), abs_of_nonneg (hf_nn v)]
      exact mul_le_mul_of_nonneg_left (hgn_le n v) (Real.rpow_nonneg (ang_pos v).le p)))) hf_bd
  have hg_bd : weightedSupENNVel p g < ⊤ :=
    lt_of_le_of_lt (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
      rw [abs_of_nonneg (hg_nn v), abs_of_nonneg (hf_nn v)]
      exact mul_le_mul_of_nonneg_left (hg_le v) (Real.rpow_nonneg (ang_pos v).le p)))) hf_bd
  -- Null set where monotonicity fails
  let Good : Set Vec3 := ⋂ n : ℕ, {u : Vec3 | gn n u ≤ gn (n + 1) u}
  have hGood_m : MeasurableSet Good := MeasurableSet.iInter fun n => measurableSet_le (hgn_meas n) (hgn_meas (n + 1))
  have hGood_ae : ∀ᵐ u : Vec3 ∂volume, u ∈ Good := by
    rw [← ae_all_iff] at hmono
    filter_upwards [hmono] with u hu
    exact Set.mem_iInter.mpr hu
  let indBad : Vec3 → ℝ≥0∞ := Goodᶜ.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_m : Measurable indBad := measurable_const.indicator hGood_m.compl
  let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ v' w' => indBad v' + indBad w'
  have hF_m : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hind_m.comp (measurable_fst.comp measurable_snd)).add (hind_m.comp (measurable_snd.comp measurable_snd))
  have hzero_rhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) = 0 := by
    have h1 : ∀ v w : Vec3,
        (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) =
        ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) := fun v w => by
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [h1]
    rw [lintegral_eq_zero_iff']
    · filter_upwards [hGood_ae] with v hv
      change (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w)) = 0
      have hv0 : indBad v = 0 := Set.indicator_of_notMem (by simp [hv]) _
      simp_rw [hv0, zero_add]
      have hmw : Measurable (fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * indBad w) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm)).mul hind_m
      rw [lintegral_eq_zero_iff hmw]
      filter_upwards [hGood_ae] with w hw
      simp [indBad, Set.indicator_of_notMem (show w ∉ Goodᶜ by simp [hw])]
    · have hm : Measurable (fun p : Vec3 × Vec3 => ENNReal.ofReal ‖p.1 - p.2‖ * (indBad p.1 + indBad p.2)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm)).mul
          ((hind_m.comp measurable_fst).add (hind_m.comp measurable_snd))
      exact (hm.lintegral_prod_right' (ν := volume)).aemeasurable
  have hzero_lhs := (collision_exchange_lintegral F hF_m).trans hzero_rhs
  have hm_out : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) := by
    have hjoint : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (indBad (vPost q.1.1 q.1.2 q.2.1) + indBad (wPost q.1.1 q.1.2 q.2.1))) := by
      have hv' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    exact (hjoint.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have hm_Q : ∀ (a : Vec3 → ℝ), Measurable a → Measurable (QplusENN a a) := by
    intro a ha
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * a (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((ha.comp (by fun_prop)).mul (ha.comp (by fun_prop))))
    exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have hf_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN f f v < ⊤ :=
    ae_lt_top (hm_Q f hf_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hf_meas hf_meas hf_nn hf_nn hf_bd hf_bd).ne
  filter_upwards [(lintegral_eq_zero_iff hm_out).mp hzero_lhs, hf_fin] with v hv hfv
  -- Replace `Qplus` by `QplusENN` via `Qplus_eq_toReal_QplusENN`
  have hgn_fin : ∀ n, QplusENN (gn n) (gn n) v < ⊤ := fun n =>
    lt_of_le_of_lt (lintegral_mono fun w => lintegral_mono fun σ =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul (hgn_le n _) (hgn_le n _) (hgn_nn n _) (hf_nn _)) (norm_nonneg _))) hfv
  have hg_fin : QplusENN g g v < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun w => lintegral_mono fun σ =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul (hg_le _) (hg_le _) (hg_nn _) (hf_nn _)) (norm_nonneg _))) hfv
  have hrew_n : ∀ n, ENNReal.ofReal (Qplus (gn n) (gn n) v) = QplusENN (gn n) (gn n) v := fun n => by
    rw [Qplus_eq_toReal_QplusENN (hgn_meas n) (hgn_meas n) (hgn_nn n) (hgn_nn n) (hgn_fin n),
        ENNReal.ofReal_toReal (hgn_fin n).ne]
  have hrew_g : ENNReal.ofReal (Qplus g g v) = QplusENN g g v := by
    rw [Qplus_eq_toReal_QplusENN hg_meas hg_meas hg_nn hg_nn hg_fin, ENNReal.ofReal_toReal hg_fin.ne]
  simp_rw [hrew_n, hrew_g]
  -- Apply `lintegral_iSup_ae` on `Vec3 × Sphere2`!
  let μ : Measure (Vec3 × Sphere2) := (volume : Measure Vec3).prod sphereProb
  let Fn : ℕ → Vec3 × Sphere2 → ℝ≥0∞ := fun n q =>
    ENNReal.ofReal (‖v - q.1‖ * (gn n (vPost v q.1 q.2.1) * gn n (wPost v q.1 q.2.1)))
  let Fg : Vec3 × Sphere2 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (‖v - q.1‖ * (g (vPost v q.1 q.2.1) * g (wPost v q.1 q.2.1)))
  have hFn_m : ∀ n, Measurable (Fn n) := fun n => by
    dsimp only [Fn]; unfold vPost wPost
    exact ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun q : Vec3 × Sphere2 => ‖v - q.1‖).mul
      (((hgn_meas n).comp (by fun_prop)).mul ((hgn_meas n).comp (by fun_prop))))
  have hFg_m : Measurable Fg := by
    dsimp only [Fg]; unfold vPost wPost
    exact ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun q : Vec3 × Sphere2 => ‖v - q.1‖).mul
      ((hg_meas.comp (by fun_prop)).mul (hg_meas.comp (by fun_prop))))
  have hQ_eq_prod : ∀ n, QplusENN (gn n) (gn n) v = ∫⁻ q : Vec3 × Sphere2, Fn n q ∂μ := fun n =>
    (MeasureTheory.lintegral_prod (Fn n) (hFn_m n).aemeasurable).symm
  have hQg_eq_prod : QplusENN g g v = ∫⁻ q : Vec3 × Sphere2, Fg q ∂μ :=
    (MeasureTheory.lintegral_prod Fg hFg_m.aemeasurable).symm
  simp_rw [hQ_eq_prod, hQg_eq_prod]
  -- Show `∀ᵐ q ∂μ, Monotone (fun n => Fn n q) ∧ (⨆ n, Fn n q) = Fg q`
  have hae_bad : ∀ᵐ q : Vec3 × Sphere2 ∂μ,
      ENNReal.ofReal ‖v - q.1‖ * (indBad (vPost v q.1 q.2.1) + indBad (wPost v q.1 q.2.1)) = 0 := by
    have hjoint : Measurable (fun q : Vec3 × Sphere2 =>
        ENNReal.ofReal ‖v - q.1‖ * (indBad (vPost v q.1 q.2.1) + indBad (wPost v q.1 q.2.1))) := by
      have hv' : Measurable (fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    have h0 : (fun q : Vec3 × Sphere2 =>
        ENNReal.ofReal ‖v - q.1‖ * (indBad (vPost v q.1 q.2.1) + indBad (wPost v q.1 q.2.1))) =ᵐ[μ] 0 := by
      rw [← lintegral_eq_zero_iff hjoint, MeasureTheory.lintegral_prod _ hjoint.aemeasurable]
      exact hv
    filter_upwards [h0] with q hq
    exact hq
  have hmono_ae : ∀ᵐ q : Vec3 × Sphere2 ∂μ, Monotone (fun n => Fn n q) := by
    filter_upwards [hae_bad] with q hq
    intro m n hmn
    by_cases hvw : ‖v - q.1‖ = 0
    · simp only [Fn, hvw, zero_mul, ENNReal.ofReal_zero, le_rfl]
    · have hpos : ENNReal.ofReal ‖v - q.1‖ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvw))).ne'
      have hsum0 := (mul_eq_zero.mp hq).resolve_left hpos
      have hvG : vPost v q.1 q.2.1 ∈ Good := by
        by_contra hb; have hmem : vPost v q.1 q.2.1 ∈ Goodᶜ := hb
        have h1 := (add_eq_zero.mp hsum0).1; simp [indBad, Set.indicator_of_mem hmem] at h1
      have hwG : wPost v q.1 q.2.1 ∈ Good := by
        by_contra hb; have hmem : wPost v q.1 q.2.1 ∈ Goodᶜ := hb
        have h2 := (add_eq_zero.mp hsum0).2; simp [indBad, Set.indicator_of_mem hmem] at h2
      have hmono_u : ∀ u ∈ Good, Monotone (fun k => gn k u) := fun u hu =>
        monotone_nat_of_le_succ fun k => Set.mem_iInter.mp hu k
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul (hmono_u _ hvG hmn) (hmono_u _ hwG hmn) (hgn_nn m _) (hgn_nn n _)) (norm_nonneg _))
  have hsup_ae : ∀ᵐ q : Vec3 × Sphere2 ∂μ, (⨆ n : ℕ, Fn n q) = Fg q := by
    filter_upwards [hae_bad] with q hq
    by_cases hvw : ‖v - q.1‖ = 0
    · simp only [Fn, Fg, hvw, zero_mul, ENNReal.ofReal_zero, iSup_const]
    · have hpos : ENNReal.ofReal ‖v - q.1‖ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvw))).ne'
      have hsum0 := (mul_eq_zero.mp hq).resolve_left hpos
      have hvG : vPost v q.1 q.2.1 ∈ Good := by
        by_contra hb; have hmem : vPost v q.1 q.2.1 ∈ Goodᶜ := hb
        have h1 := (add_eq_zero.mp hsum0).1; simp [indBad, Set.indicator_of_mem hmem] at h1
      have hwG : wPost v q.1 q.2.1 ∈ Good := by
        by_contra hb; have hmem : wPost v q.1 q.2.1 ∈ Goodᶜ := hb
        have h2 := (add_eq_zero.mp hsum0).2; simp [indBad, Set.indicator_of_mem hmem] at h2
      have hmono_u : ∀ u ∈ Good, Monotone (fun k => ENNReal.ofReal (gn k u)) := fun u hu =>
        monotone_nat_of_le_succ fun k => ENNReal.ofReal_le_ofReal (Set.mem_iInter.mp hu k)
      have hsup_eq : ∀ u : Vec3, ENNReal.ofReal (g u) = ⨆ k : ℕ, ENNReal.ofReal (gn k u) := fun u => by
        have hfin : (⨆ k : ℕ, ENNReal.ofReal (gn k u)) ≠ ⊤ :=
          (lt_of_le_of_lt (iSup_le fun k => ENNReal.ofReal_le_ofReal (hgn_le k u)) ENNReal.ofReal_lt_top).ne
        exact ENNReal.ofReal_toReal hfin
      dsimp only [Fn, Fg]
      have hsplit_n : ∀ n, ENNReal.ofReal (‖v - q.1‖ * (gn n (vPost v q.1 q.2.1) * gn n (wPost v q.1 q.2.1))) =
          ENNReal.ofReal ‖v - q.1‖ * (ENNReal.ofReal (gn n (vPost v q.1 q.2.1)) *
            ENNReal.ofReal (gn n (wPost v q.1 q.2.1))) := fun n => by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hgn_nn n _)]
      have hsplit_g : ENNReal.ofReal (‖v - q.1‖ * (g (vPost v q.1 q.2.1) * g (wPost v q.1 q.2.1))) =
          ENNReal.ofReal ‖v - q.1‖ * (ENNReal.ofReal (g (vPost v q.1 q.2.1)) *
            ENNReal.ofReal (g (wPost v q.1 q.2.1))) := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hg_nn _)]
      simp_rw [hsplit_n, hsplit_g]
      rw [← ENNReal.mul_iSup, hsup_eq, hsup_eq]
      congr 1
      apply le_antisymm
      · exact iSup_le fun n => mul_le_mul'
          (le_iSup (fun k : ℕ => ENNReal.ofReal (gn k (vPost v q.1 q.2.1))) n)
          (le_iSup (fun k : ℕ => ENNReal.ofReal (gn k (wPost v q.1 q.2.1))) n)
      · rw [ENNReal.iSup_mul]
        refine iSup_le fun m => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun n => ?_
        exact le_iSup_of_le (max m n)
          (mul_le_mul' (hmono_u _ hvG (le_max_left m n)) (hmono_u _ hwG (le_max_right m n)))
  rw [← lintegral_iSup' (fun n => (hFn_m n).aemeasurable) hmono_ae]
  exact lintegral_congr_ae hsup_ae

/-- Symmetric sign function `sgn0(z) = 1` (`z > 0`), `0` (`z = 0`), `-1` (`z < 0`). -/
noncomputable def sgn0 (z : ℝ) : ℝ :=
  posPartDeriv 0 z - posPartDeriv 0 (-z)

lemma sgn0_mul_self (z : ℝ) : sgn0 z * z = |z| := by
  unfold sgn0 posPartDeriv
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < z) := not_lt.mpr hlt.le
    have h2 : z ≠ 0 := hlt.ne
    have h3 : 0 < -z := neg_pos.mpr hlt
    simp [h1, h2, h3, abs_of_neg hlt]
  · simp
  · have h1 : ¬ (0 < -z) := by linarith
    have h2 : -z ≠ 0 := by linarith
    simp [hgt, h1, h2, abs_of_pos hgt]

lemma abs_sgn0_le_one (z : ℝ) : |sgn0 z| ≤ 1 := by
  unfold sgn0 posPartDeriv
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < z) := not_lt.mpr hlt.le
    have h2 : z ≠ 0 := hlt.ne
    have h3 : 0 < -z := neg_pos.mpr hlt
    simp [h1, h2, h3]
  · simp
  · have h1 : ¬ (0 < -z) := by linarith
    have h2 : -z ≠ 0 := by linarith
    simp [hgt, h1, h2]

lemma measurable_sgn0 : Measurable sgn0 := by
  unfold sgn0 posPartDeriv
  have hm1 : Measurable (fun z : ℝ => if (0 : ℝ) < z then (1 : ℝ) else if z = 0 then (1 / 2 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const)
  exact hm1.sub (hm1.comp measurable_neg)

/-- Pointwise a.e. collision difference inequality: for nonnegative measurable `a, b : ℝ³ → ℝ`
with `weightedSupENNVel p ≤ M` (`p > 6`), letting `δ = |a - b|` and `σ = a + b`, for a.e. `v ∈ ℝ³`,
`sgn0 (a v - b v) * (Q a v - Q b v) ≤ Qplus δ σ v - (1/2) δ v ν_σ(v) + (1/2) σ v ν_δ(v)`. -/
lemma sgn0_mul_Q_sub_le_ae
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {a b : Vec3 → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    let δ : Vec3 → ℝ := fun v => |a v - b v|
    let σ : Vec3 → ℝ := fun v => a v + b v
    ∀ᵐ v : Vec3 ∂volume,
      sgn0 (a v - b v) * (Q a v - Q b v) ≤
        Qplus δ σ v - (1 / 2 : ℝ) * (δ v * nu σ v) + (1 / 2 : ℝ) * (σ v * nu δ v) := by
  intro δ σ
  have hδ_meas : Measurable δ := continuous_abs.measurable.comp (ha_meas.sub hb_meas)
  have hσ_meas : Measurable σ := ha_meas.add hb_meas
  have hδ_nn : ∀ v, 0 ≤ δ v := fun v => abs_nonneg _
  have hσ_nn : ∀ v, 0 ≤ σ v := fun v => add_nonneg (ha_nn v) (hb_nn v)
  have hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal (2 * M) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards
      [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume),
       ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |b v|)) (μ := volume)]
      with v hva hvb
    have ha1 : ang v ^ p * a v ≤ M := by
      rw [abs_of_nonneg (ha_nn v)] at hva
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hva ha_bd)
    have hb1 : ang v ^ p * b v ≤ M := by
      rw [abs_of_nonneg (hb_nn v)] at hvb
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hvb hb_bd)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hσ_nn v)]
    dsimp [σ]; linarith
  have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
    refine le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)) hσ_bd
    rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (hσ_nn v)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ang_pos v).le p)
    dsimp [δ, σ]
    exact abs_le.mpr ⟨by linarith [ha_nn v, hb_nn v], by linarith [ha_nn v, hb_nn v]⟩
  have hm_Q : ∀ (u1 u2 : Vec3 → ℝ), Measurable u1 → Measurable u2 → Measurable (QplusENN u1 u2) := by
    intro u1 u2 h1 h2
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (u1 (vPost q.1.1 q.1.2 q.2.1) * u2 (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((h1.comp (by fun_prop)).mul (h2.comp (by fun_prop))))
    exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have ha_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN a a v < ⊤ :=
    ae_lt_top (hm_Q a a ha_meas ha_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp ha_meas ha_meas ha_nn ha_nn
        (lt_of_le_of_lt ha_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt ha_bd ENNReal.ofReal_lt_top)).ne
  have hb_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN b b v < ⊤ :=
    ae_lt_top (hm_Q b b hb_meas hb_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hb_meas hb_meas hb_nn hb_nn
        (lt_of_le_of_lt hb_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt hb_bd ENNReal.ofReal_lt_top)).ne
  have hδσ_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN δ σ v < ⊤ :=
    ae_lt_top (hm_Q δ σ hδ_meas hσ_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hδ_meas hσ_meas hδ_nn hσ_nn
        (lt_of_le_of_lt hδ_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt hσ_bd ENNReal.ofReal_lt_top)).ne
  have hnu_int : ∀ (u : Vec3 → ℝ) (Mu : ℝ), 0 ≤ Mu → Measurable u → (∀ w, 0 ≤ u w) →
      weightedSupENNVel p u ≤ ENNReal.ofReal Mu → ∀ v : Vec3,
      Integrable (fun w : Vec3 => ‖v - w‖ * u w) volume := by
    intro u Mu hMu hu_m hu_nn hu_bd v
    have hu_ae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * u w ≤ Mu := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |u w|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hu_nn w)] at hw
      exact (ENNReal.ofReal_le_ofReal_iff hMu).mp (le_trans hw hu_bd)
    refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul (2 * ang v * Mu)).mono'
      (((measurable_const.sub measurable_id).norm).mul hu_m).aestronglyMeasurable ?_
    filter_upwards [hu_ae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu_nn w))]
    have huw : u w ≤ Mu * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hw
    have hang1 : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
    calc ‖v - w‖ * u w ≤ (2 * ang v * ang w) * (Mu * ang w ^ (-p)) :=
          mul_le_mul (norm_sub_le_two_ang_mul v w) huw (hu_nn w)
            (by have := ang_pos v; have := ang_pos w; positivity)
      _ = (2 * ang v * Mu) * (ang w * ang w ^ (-p)) := by ring
      _ = (2 * ang v * Mu) * ang w ^ (-(p - 1)) := by rw [hang1]
  filter_upwards [ha_fin, hb_fin, hδσ_fin] with v hva hvb hvδσ
  have hgain_bound : |Qplus a a v - Qplus b b v| ≤ Qplus δ σ v := by
    let mkF : (Vec3 → ℝ) → (Vec3 → ℝ) → Vec3 × Sphere2 → ℝ := fun u1 u2 q =>
      ‖v - q.1‖ * (u1 (vPost v q.1 q.2.1) * u2 (wPost v q.1 q.2.1))
    have hmk_int : ∀ (u1 u2 : Vec3 → ℝ), Measurable u1 → Measurable u2 →
        (∀ w, 0 ≤ u1 w) → (∀ w, 0 ≤ u2 w) → QplusENN u1 u2 v < ⊤ →
        Integrable (mkF u1 u2) ((volume : Measure Vec3).prod sphereProb) := by
      intro u1 u2 h1 h2 hn1 hn2 hfin
      have hm : Measurable (mkF u1 u2) := by
        dsimp only [mkF]; unfold vPost wPost
        exact (by fun_prop : Measurable fun q : Vec3 × Sphere2 => ‖v - q.1‖).mul
          ((h1.comp (by fun_prop)).mul (h2.comp (by fun_prop)))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hnorm : ∀ q : Vec3 × Sphere2, ‖mkF u1 u2 q‖ₑ = ENNReal.ofReal (mkF u1 u2 q) := fun q =>
        Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (mul_nonneg (hn1 _) (hn2 _)))
      simp_rw [hnorm]
      rw [MeasureTheory.lintegral_prod (fun q : Vec3 × Sphere2 => ENNReal.ofReal (mkF u1 u2 q))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      exact hfin
    have hFaa := hmk_int a a ha_meas ha_meas ha_nn ha_nn hva
    have hFbb := hmk_int b b hb_meas hb_meas hb_nn hb_nn hvb
    have hFδσ := hmk_int δ σ hδ_meas hσ_meas hδ_nn hσ_nn hvδσ
    have hvσδ : QplusENN σ δ v < ⊤ := by rwa [QplusENN_symm δ σ v]
    have hFσδ := hmk_int σ δ hσ_meas hδ_meas hσ_nn hδ_nn hvσδ
    have hQeq : ∀ (u1 u2 : Vec3 → ℝ), Integrable (mkF u1 u2) ((volume : Measure Vec3).prod sphereProb) →
        Qplus u1 u2 v = ∫ q : Vec3 × Sphere2, mkF u1 u2 q ∂((volume : Measure Vec3).prod sphereProb) :=
      fun u1 u2 hint => (integral_prod _ hint).symm
    rw [hQeq a a hFaa, hQeq b b hFbb, ← integral_sub hFaa hFbb]
    have hsymm : Qplus σ δ v = Qplus δ σ v := by
      rw [Qplus_eq_toReal_QplusENN hσ_meas hδ_meas hσ_nn hδ_nn hvσδ,
          Qplus_eq_toReal_QplusENN hδ_meas hσ_meas hδ_nn hσ_nn hvδσ,
          QplusENN_symm δ σ v]
    have hrhs_eq : Qplus δ σ v =
        ∫ q : Vec3 × Sphere2, ((1 / 2 : ℝ) * mkF δ σ q + (1 / 2 : ℝ) * mkF σ δ q)
          ∂((volume : Measure Vec3).prod sphereProb) := by
      rw [integral_add (hFδσ.const_mul _) (hFσδ.const_mul _),
          integral_const_mul, integral_const_mul,
          ← hQeq δ σ hFδσ, ← hQeq σ δ hFσδ, hsymm]
      ring
    rw [hrhs_eq]
    calc |∫ q : Vec3 × Sphere2, (mkF a a q - mkF b b q) ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ q : Vec3 × Sphere2, |mkF a a q - mkF b b q| ∂((volume : Measure Vec3).prod sphereProb) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q : Vec3 × Sphere2, ((1 / 2 : ℝ) * mkF δ σ q + (1 / 2 : ℝ) * mkF σ δ q)
            ∂((volume : Measure Vec3).prod sphereProb) := by
          refine integral_mono (hFaa.sub hFbb).abs ((hFδσ.const_mul _).add (hFσδ.const_mul _)) fun q => ?_
          dsimp only [mkF, δ, σ]
          have hid : a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1) -
              b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1) =
              (1 / 2 : ℝ) * ((a (vPost v q.1 q.2.1) - b (vPost v q.1 q.2.1)) *
                  (a (wPost v q.1 q.2.1) + b (wPost v q.1 q.2.1)) +
                (a (vPost v q.1 q.2.1) + b (vPost v q.1 q.2.1)) *
                  (a (wPost v q.1 q.2.1) - b (wPost v q.1 q.2.1))) := by ring
          have hfact : ‖v - q.1‖ * (a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1)) -
              ‖v - q.1‖ * (b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1)) =
              ‖v - q.1‖ * (a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1) -
                b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1)) := by ring
          rw [hfact, abs_mul, abs_of_nonneg (norm_nonneg _), hid, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have htri := abs_add_le
            ((a (vPost v q.1 q.2.1) - b (vPost v q.1 q.2.1)) * (a (wPost v q.1 q.2.1) + b (wPost v q.1 q.2.1)))
            ((a (vPost v q.1 q.2.1) + b (vPost v q.1 q.2.1)) * (a (wPost v q.1 q.2.1) - b (wPost v q.1 q.2.1)))
          rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (ha_nn _) (hb_nn _)),
              abs_of_nonneg (add_nonneg (ha_nn _) (hb_nn _))] at htri
          nlinarith [norm_nonneg (v - q.1)]
  have hnu_a := hnu_int a M hM ha_meas ha_nn ha_bd v
  have hnu_b := hnu_int b M hM hb_meas hb_nn hb_bd v
  have hnu_add : nu σ v = nu a v + nu b v := by
    unfold nu; dsimp [σ]
    have hrew : (fun w : Vec3 => ‖v - w‖ * (a w + b w)) = fun w => ‖v - w‖ * a w + ‖v - w‖ * b w := by
      ext w; ring
    rw [hrew, integral_add hnu_a hnu_b]
  have hnu_sub_abs : |nu a v - nu b v| ≤ nu δ v := by
    unfold nu; dsimp [δ]
    rw [← integral_sub hnu_a hnu_b]
    calc |∫ w : Vec3, (‖v - w‖ * a w - ‖v - w‖ * b w)|
        ≤ ∫ w : Vec3, |‖v - w‖ * a w - ‖v - w‖ * b w| := abs_integral_le_integral_abs
      _ = ∫ w : Vec3, ‖v - w‖ * |a w - b w| := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hloss_id : a v * nu a v - b v * nu b v =
      (1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v)) := by
    rw [hnu_add]; dsimp [σ]; ring
  have hgain_term : sgn0 (a v - b v) * (Qplus a a v - Qplus b b v) ≤ Qplus δ σ v := by
    calc sgn0 (a v - b v) * (Qplus a a v - Qplus b b v)
        ≤ |sgn0 (a v - b v) * (Qplus a a v - Qplus b b v)| := le_abs_self _
      _ = |sgn0 (a v - b v)| * |Qplus a a v - Qplus b b v| := abs_mul _ _
      _ ≤ 1 * Qplus δ σ v :=
          mul_le_mul (abs_sgn0_le_one _) hgain_bound (abs_nonneg _) zero_le_one
      _ = Qplus δ σ v := one_mul _
  have hloss_term : -(sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) ≤ σ v * nu δ v := by
    calc -(sgn0 (a v - b v) * (σ v * (nu a v - nu b v)))
        ≤ |-(sgn0 (a v - b v) * (σ v * (nu a v - nu b v)))| := le_abs_self _
      _ = |sgn0 (a v - b v)| * (σ v * |nu a v - nu b v|) := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hσ_nn v)]
      _ ≤ 1 * (σ v * nu δ v) :=
          mul_le_mul (abs_sgn0_le_one _) (mul_le_mul_of_nonneg_left hnu_sub_abs (hσ_nn v))
            (mul_nonneg (hσ_nn v) (abs_nonneg _)) zero_le_one
      _ = σ v * nu δ v := one_mul _
  have hQ_sub : Q a v - Q b v = (Qplus a a v - Qplus b b v) - (a v * nu a v - b v * nu b v) := by
    unfold Q; ring
  rw [hQ_sub, mul_sub, hloss_id]
  have hsgn_mul : sgn0 (a v - b v) * ((1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v))) =
      (1 / 2 : ℝ) * (δ v * nu σ v) + (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by
    have h1 := sgn0_mul_self (a v - b v)
    dsimp [δ]
    calc sgn0 (a v - b v) * ((1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v)))
        = (1 / 2 : ℝ) * ((sgn0 (a v - b v) * (a v - b v)) * nu σ v) +
          (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by ring
      _ = (1 / 2 : ℝ) * (|a v - b v| * nu σ v) +
          (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by rw [h1]
  linarith

/-- Helper: four-term `lintegral` sum bound on `Vec3` from `integrable_mul_Qplus_and_loss`. -/
lemma lintegral_ang_sq_Q_majorant_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {a b : Vec3 → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v))) ≤
      4 * (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) := by
  intro Ip
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_m : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨_, _, hfg, hfl⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    ha_meas ha_meas hψ_m ha_nn ha_nn ha_bd ha_bd hψ_bd
  obtain ⟨_, _, hgg, hgl⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    hb_meas hb_meas hψ_m hb_nn hb_nn hb_bd hb_bd hψ_bd
  let f1 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * Qplus a a v)
  let f2 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * (a v * nu a v))
  let f3 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * Qplus b b v)
  let f4 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * (b v * nu b v))
  have hmQ : ∀ (u : Vec3 → ℝ), Measurable u → Measurable (fun v => Qplus u u v) := fun u hu => by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (u (vPost q.1.1 q.1.2 q.2.1) * u (wPost q.1.1 q.1.2 q.2.1))) := by
      unfold vPost wPost
      exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((hu.comp (by fun_prop)).mul (hu.comp (by fun_prop)))
    exact h1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
  have hmnu : ∀ (u : Vec3 → ℝ), Measurable u → Measurable (fun v => nu u v) := fun u hu => by
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * u q.2) :=
      ((measurable_fst.sub measurable_snd).norm).mul (hu.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right.measurable
  have ha1 : Measurable f1 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hmQ a ha_meas))
  have ha2 : Measurable f2 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (ha_meas.mul (hmnu a ha_meas)))
  have ha3 : Measurable f3 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hmQ b hb_meas))
  have ha4 : Measurable f4 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hb_meas.mul (hmnu b hb_meas)))
  have hpt : ∀ v : Vec3,
      ENNReal.ofReal (ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v)) =
      ((f1 v + f2 v) + f3 v) + f4 v := by
    intro v
    have h1 : 0 ≤ ang v ^ 2 * Qplus a a v :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (ha_nn _) (ha_nn _)))
    have h2 : 0 ≤ ang v ^ 2 * (a v * nu a v) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (ha_nn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (ha_nn _)))
    have h3 : 0 ≤ ang v ^ 2 * Qplus b b v :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hb_nn _) (hb_nn _)))
    have h4 : 0 ≤ ang v ^ 2 * (b v * nu b v) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hb_nn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hb_nn _)))
    dsimp only [f1, f2, f3, f4, ψ]
    simp only [abs_of_nonneg (sq_nonneg (ang v))]
    rw [show ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v) =
        ((ang v ^ 2 * Qplus a a v + ang v ^ 2 * (a v * nu a v)) + ang v ^ 2 * Qplus b b v) +
        ang v ^ 2 * (b v * nu b v) by ring]
    rw [ENNReal.ofReal_add (by linarith) h4, ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add h1 h2]
  simp_rw [hpt]
  have ha12 : Measurable (fun v => f1 v + f2 v) := ha1.add ha2
  have ha123 : Measurable (fun v => f1 v + f2 v + f3 v) := ha12.add ha3
  rw [lintegral_add_left ha123, lintegral_add_left ha12, lintegral_add_left ha1]
  have hsum := add_le_add (add_le_add (add_le_add hfg hfl) hgg) hgl
  calc ((∫⁻ v, f1 v) + ∫⁻ v, f2 v) + (∫⁻ v, f3 v) + ∫⁻ v, f4 v
      ≤ (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip + ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) +
          ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip + ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip := hsum
    _ = 4 * (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) := by ring

set_option maxHeartbeats 600000 in
/-- **`L¹(⟨v⟩²)` uniqueness for mild planar solutions (`p > 6`):**
if `f` and `g` are both mild planar solutions in `‖·‖_p` (`p > 6`) with `f 0 =ᵐ g 0`, then
`f t =ᵐ g t` for all `t ≥ 0`. -/
theorem mild_planar_unique {p : ℝ} (hp : 6 < p)
    {f g : ℝ → Torus1 × Vec3 → ℝ}
    (hf : IsMildPlanarSol p f) (hg : IsMildPlanarSol p g)
    (hinit : f 0 =ᵐ[volume] g 0) :
    ∀ t ≥ 0, f t =ᵐ[volume] g t := by
  intro T hT
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bounded_on_Icc T hT
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded_on_Icc T hT
  let M : ℝ := max Mf Mg
  have hM0 : 0 ≤ M := le_trans hMf0 (le_max_left _ _)
  have hf_bd : ∀ s ∈ Icc (0 : ℝ) T, weightedSupENN1D p (f s) ≤ ENNReal.ofReal M := fun s hs =>
    le_trans (hMf s hs) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hg_bd : ∀ s ∈ Icc (0 : ℝ) T, weightedSupENN1D p (g s) ≤ ENNReal.ofReal M := fun s hs =>
    le_trans (hMg s hs) (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let E : ℝ → ℝ := fun t => ∫ xv : Torus1 × Vec3, ang xv.2 ^ 2 * |f t xv - g t xv|
  have hE_meas : Measurable E := by
    have hm : Measurable (fun q : ℝ × (Torus1 × Vec3) => ang q.2.2 ^ 2 * |f q.1 q.2 - g q.1 q.2|) :=
      ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
        (continuous_abs.measurable.comp (hf.meas.sub hg.meas))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  let Ip2 : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2))
  have hIp2_nn : 0 ≤ Ip2 := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  let B : ℝ := 2 * M * Ip2
  have hB0 : 0 ≤ B := by positivity
  have hdiff_int : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * |f s xv - g s xv|) volume ∧
      E s ≤ B := by
    intro s hs
    have hdom : Integrable (fun xv : Torus1 × Vec3 => (2 * M) * ang xv.2 ^ (-(p - 2))) volume := by
      rw [Measure.volume_eq_prod]
      have h1 := (integrable_const (1 : ℝ) : Integrable (fun _ : Torus1 => (1 : ℝ)) volume).mul_prod
        (integrable_ang_rpow_neg (by linarith : 3 < p - 2))
      simpa using h1.const_mul (2 * M)
    have hfs_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ p * f s xv ≤ M := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f s xv|)) (μ := volume)]
        with xv hxv
      rw [abs_of_nonneg (hf.nonneg s hs.1 xv)] at hxv
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hf_bd s hs))
    have hgs_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ p * g s xv ≤ M := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g s xv|)) (μ := volume)]
        with xv hxv
      rw [abs_of_nonneg (hg.nonneg s hs.1 xv)] at hxv
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hg_bd s hs))
    have hpt : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        ang xv.2 ^ 2 * |f s xv - g s xv| ≤ (2 * M) * ang xv.2 ^ (-(p - 2)) := by
      filter_upwards [hfs_ae, hgs_ae] with xv hfx hgx
      have hpos : 0 < ang xv.2 ^ p := Real.rpow_pos_of_pos (ang_pos xv.2) p
      have h1 : f s xv ≤ M * ang xv.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hfx
      have h2 : g s xv ≤ M * ang xv.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hgx
      have habs : |f s xv - g s xv| ≤ (2 * M) * ang xv.2 ^ (-p) :=
        abs_le.mpr ⟨by linarith [hf.nonneg s hs.1 xv, hg.nonneg s hs.1 xv],
                    by linarith [hf.nonneg s hs.1 xv, hg.nonneg s hs.1 xv]⟩
      have hang2 : ang xv.2 ^ 2 * ang xv.2 ^ (-p) = ang xv.2 ^ (-(p - 2)) := by
        rw [← Real.rpow_natCast (ang xv.2) 2, ← Real.rpow_add (ang_pos xv.2)]; ring_nf
      calc ang xv.2 ^ 2 * |f s xv - g s xv|
          ≤ ang xv.2 ^ 2 * ((2 * M) * ang xv.2 ^ (-p)) := mul_le_mul_of_nonneg_left habs (sq_nonneg _)
        _ = (2 * M) * (ang xv.2 ^ 2 * ang xv.2 ^ (-p)) := by ring
        _ = (2 * M) * ang xv.2 ^ (-(p - 2)) := by rw [hang2]
    have hmeas_s : Measurable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * |f s xv - g s xv|) :=
      ((measurable_ang.comp measurable_snd).pow_const 2).mul
        (continuous_abs.measurable.comp ((measurable_curry_left hf.meas s).sub (measurable_curry_left hg.meas s)))
    have hint_s : Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * |f s xv - g s xv|) volume := by
      refine hdom.mono' hmeas_s.aestronglyMeasurable ?_
      filter_upwards [hpt] with xv hxv
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]; exact hxv
    refine ⟨hint_s, ?_⟩
    have hdom_eval : (∫ xv : Torus1 × Vec3, (2 * M) * ang xv.2 ^ (-(p - 2))) = B := by
      rw [Measure.volume_eq_prod, integral_const_mul]
      have h1 : (∫ xv : Torus1 × Vec3, ang xv.2 ^ (-(p - 2)) ∂(volume.prod volume)) =
          (∫ _ : Torus1, (1 : ℝ)) * (∫ v : Vec3, ang v ^ (-(p - 2))) := by
        have := integral_prod_mul (μ := (volume : Measure Torus1)) (ν := (volume : Measure Vec3))
          (f := fun _ : Torus1 => (1 : ℝ)) (g := fun v : Vec3 => ang v ^ (-(p - 2)))
        simpa using this
      rw [h1, integral_const, show (volume : Measure Torus1).real Set.univ = 1 by simp [Measure.real]]
      simp [B, Ip2]
    exact (integral_mono_ae hint_s hdom hpt).trans_eq hdom_eval
  have hE_bd : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ E s ∧ E s ≤ B := fun s hs =>
    ⟨integral_nonneg fun xv => mul_nonneg (sq_nonneg _) (abs_nonneg _), (hdiff_int s hs).2⟩
  let L : ℝ := 4 * M * (∫ v : Vec3, ang v ^ (-(p - 3)))
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  let G : ℝ × (Torus1 × Vec3) → ℝ := fun q =>
    ang q.2.2 ^ 2 * (sgn0 (f q.1 (shift1D q.1 q.2) - g q.1 (shift1D q.1 q.2)) *
      (Q (fun u => f q.1 ((shift1D q.1 q.2).1, u)) q.2.2 -
       Q (fun u => g q.1 ((shift1D q.1 q.2).1, u)) q.2.2))
  have hG_meas : Measurable G := by
    have hsh := measurable_shift1D
    have hf_sh : Measurable (fun q : ℝ × (Torus1 × Vec3) => f q.1 (shift1D q.1 q.2)) :=
      hf.meas.comp (measurable_fst.prodMk hsh)
    have hg_sh : Measurable (fun q : ℝ × (Torus1 × Vec3) => g q.1 (shift1D q.1 q.2)) :=
      hg.meas.comp (measurable_fst.prodMk hsh)
    have hQf_sh : Measurable (fun q : ℝ × (Torus1 × Vec3) => Q (fun u => f q.1 ((shift1D q.1 q.2).1, u)) q.2.2) :=
      (measurable_Q_planar hf.meas).comp (measurable_fst.prodMk hsh)
    have hQg_sh : Measurable (fun q : ℝ × (Torus1 × Vec3) => Q (fun u => g q.1 ((shift1D q.1 q.2).1, u)) q.2.2) :=
      (measurable_Q_planar hg.meas).comp (measurable_fst.prodMk hsh)
    exact ((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
      ((measurable_sgn0.comp (hf_sh.sub hg_sh)).mul (hQf_sh.sub hQg_sh))
  have hIp3 : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  let Cq : ℝ≥0∞ := ENNReal.ofReal (2 * 1 * M * M) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))))
  have hCq_lt : Cq < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp3) hIp3
  have hE_gron : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ L * ∫ s in (0 : ℝ)..t, E s := by
    intro t ht
    have hslice_maj : ∀ s ∈ Icc (0 : ℝ) t,
        (∫⁻ xv : Torus1 × Vec3, ‖G (s, xv)‖ₑ) ≤ 4 * Cq := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      let Gs : Torus1 × Vec3 → ℝ≥0∞ := fun yv =>
        ENNReal.ofReal (ang yv.2 ^ 2 *
          (Qplus (fun u => f s (yv.1, u)) (fun u => f s (yv.1, u)) yv.2 +
           f s yv * nu (fun u => f s (yv.1, u)) yv.2 +
           Qplus (fun u => g s (yv.1, u)) (fun u => g s (yv.1, u)) yv.2 +
           g s yv * nu (fun u => g s (yv.1, u)) yv.2))
      have hGs_m : Measurable Gs := by
        have hmQf := (measurable_Qplus_planar hf.meas hf.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmQg := (measurable_Qplus_planar hg.meas hg.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnuf := (measurable_nu_planar hf.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnug := (measurable_nu_planar hg.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        exact ENNReal.measurable_ofReal.comp
          (((measurable_ang.comp measurable_snd).pow_const 2).mul
            (((hmQf.add ((measurable_curry_left hf.meas s).mul hmnuf)).add hmQg).add
              ((measurable_curry_left hg.meas s).mul hmnug)))
      have hpt_le : ∀ xv : Torus1 × Vec3, ‖G (s, xv)‖ₑ ≤ Gs (shift1D s xv) := by
        intro xv
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [G, Gs]
        have hsh2 : (shift1D s xv).2 = xv.2 := rfl
        rw [hsh2, abs_mul, abs_of_nonneg (sq_nonneg (ang xv.2)), abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hQ_abs : ∀ (h : ℝ → Torus1 × Vec3 → ℝ), (∀ yv, 0 ≤ h s yv) →
            |Q (fun u => h s ((shift1D s xv).1, u)) xv.2| ≤
              Qplus (fun u => h s ((shift1D s xv).1, u)) (fun u => h s ((shift1D s xv).1, u)) xv.2 +
              h s (shift1D s xv) * nu (fun u => h s ((shift1D s xv).1, u)) xv.2 := by
          intro h hnn
          unfold Q; dsimp only
          have h1 : 0 ≤ Qplus (fun u => h s ((shift1D s xv).1, u)) (fun u => h s ((shift1D s xv).1, u)) xv.2 :=
            integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hnn _) (hnn _))
          have h2 : 0 ≤ h s (shift1D s xv) * nu (fun u => h s ((shift1D s xv).1, u)) xv.2 :=
            mul_nonneg (hnn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hnn _))
          have hsh : ((shift1D s xv).1, xv.2) = shift1D s xv := rfl
          rw [hsh]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc |sgn0 (f s (shift1D s xv) - g s (shift1D s xv))| *
              |Q (fun u => f s ((shift1D s xv).1, u)) xv.2 - Q (fun u => g s ((shift1D s xv).1, u)) xv.2|
            ≤ 1 * (|Q (fun u => f s ((shift1D s xv).1, u)) xv.2| + |Q (fun u => g s ((shift1D s xv).1, u)) xv.2|) :=
              mul_le_mul (abs_sgn0_le_one _) (abs_sub _ _) (abs_nonneg _) zero_le_one
          _ ≤ _ := by
              rw [one_mul]
              linarith [hQ_abs f (hf.nonneg s hs.1), hQ_abs g (hg.nonneg s hs.1)]
      calc (∫⁻ xv : Torus1 × Vec3, ‖G (s, xv)‖ₑ)
          ≤ ∫⁻ xv : Torus1 × Vec3, Gs (shift1D s xv) := lintegral_mono hpt_le
        _ = ∫⁻ yv : Torus1 × Vec3, Gs yv := (shift1D_measurePreserving s).lintegral_comp hGs_m
        _ = ∫⁻ x : Torus1, ∫⁻ v : Vec3, Gs (x, v) := by
              rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hGs_m.aemeasurable]
        _ ≤ ∫⁻ _ : Torus1, 4 * Cq := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_slice_weightedSupENNVel_le (hf_bd s hsT),
                              ae_slice_weightedSupENNVel_le (hg_bd s hsT)] with x hfx hgx
              exact lintegral_ang_sq_Q_majorant_le hp hM0
                (measurable_slice_vel hf.meas s x) (measurable_slice_vel hg.meas s x)
                (fun v => hf.nonneg s hs.1 (x, v)) (fun v => hg.nonneg s hs.1 (x, v)) hfx hgx
        _ = 4 * Cq := by rw [lintegral_const, volume_torus1_univ, mul_one]
    have hG_int : Integrable G ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
      refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [MeasureTheory.lintegral_prod _ hG_meas.eNorm.aemeasurable]
      have htot : (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus1 × Vec3, ‖G (s, xv)‖ₑ) ≤
          (4 * Cq) * volume (Icc (0 : ℝ) t) := by
        calc (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus1 × Vec3, ‖G (s, xv)‖ₑ)
            ≤ ∫⁻ _ in Icc (0 : ℝ) t, (4 * Cq) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              exact hslice_maj s hs
          _ = (4 * Cq) * volume (Icc (0 : ℝ) t) := setLIntegral_const _ _
      exact lt_of_le_of_lt htot (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hCq_lt) measure_Icc_lt_top)
    have hae_char : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        ang xv.2 ^ 2 * |f t (shift1D t xv) - g t (shift1D t xv)| =
          ∫ s in Icc (0 : ℝ) t, G (s, xv) := by
      filter_upwards [hf.mild_eq, hg.mild_eq, hinit] with xv hfm hgm h0
      have hq : IntervalIntegrable (fun s =>
          Q (fun u => f s ((shift1D s xv).1, u)) xv.2 -
          Q (fun u => g s ((shift1D s xv).1, u)) xv.2) volume 0 t :=
        (hfm t ht.1).1.sub (hgm t ht.1).1
      let dchar : ℝ → ℝ := fun s => f s (shift1D s xv) - g s (shift1D s xv)
      have hdiff_ac : ∀ s ∈ Icc (0 : ℝ) t,
          dchar s = dchar 0 +
            ∫ τ in (0 : ℝ)..s,
              (Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2 -
               Q (fun u => g τ ((shift1D τ xv).1, u)) xv.2) := by
        intro s hs
        dsimp only [dchar]; rw [shift1D_zero, (hfm s hs.1).2, (hgm s hs.1).2,
          intervalIntegral.integral_sub (hfm s hs.1).1 (hgm s hs.1).1]
        ring
      have hneg_ac : ∀ s ∈ Icc (0 : ℝ) t,
          (-dchar s) = (-dchar 0) +
            ∫ τ in (0 : ℝ)..s,
              -(Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2 -
                Q (fun u => g τ ((shift1D τ xv).1, u)) xv.2) := by
        intro s hs
        rw [hdiff_ac s hs, intervalIntegral.integral_neg]; ring
      obtain ⟨hp1_int, hp1⟩ := ac_pos_part_sub_eq_integral ht.1 0 hq hdiff_ac
      obtain ⟨hp2_int, hp2⟩ := ac_pos_part_sub_eq_integral (g := fun s => -dchar s) ht.1 0 hq.neg hneg_ac
      have habs_t : |dchar t| = max (dchar t) 0 + max (-dchar t) 0 := by
        rcases le_total (dchar t) 0 with hle | hge
        · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (by linarith)]; ring
      have h0_sub : dchar 0 = 0 := by dsimp [dchar]; rw [shift1D_zero, sub_eq_zero.mpr h0]
      have habs_eq : |dchar t| =
          ∫ τ in (0 : ℝ)..t, sgn0 (dchar τ) *
            (Q (fun u => f τ ((shift1D τ xv).1, u)) xv.2 - Q (fun u => g τ ((shift1D τ xv).1, u)) xv.2) := by
        rw [habs_t]
        have hadd := congrArg₂ (· + ·) hp1 hp2
        simp only [h0_sub, neg_zero, sub_zero, max_self] at hadd
        rw [hadd, ← intervalIntegral.integral_add hp1_int hp2_int]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [Pi.neg_apply, dchar, sgn0]; ring
      change ang xv.2 ^ 2 * |dchar t| = _
      rw [habs_eq, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hE_eq : E t = ∫ s in Icc (0 : ℝ) t, ∫ xv : Torus1 × Vec3, G (s, xv) := by
      have hsh_eq : E t = ∫ xv : Torus1 × Vec3, ang xv.2 ^ 2 * |f t (shift1D t xv) - g t (shift1D t xv)| := by
        have hmp := (shift1D_measurePreserving t).integral_comp (shift1DEquiv t).measurableEmbedding
          (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * |f t xv - g t xv|)
        exact hmp.symm
      rw [hsh_eq, integral_congr_ae hae_char, ← integral_prod_symm _ hG_int, integral_prod _ hG_int]
    have hspatial : ∀ s ∈ Icc (0 : ℝ) t,
        (∫ xv : Torus1 × Vec3, G (s, xv)) ≤ L * E s := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      let Gs : Torus1 × Vec3 → ℝ := fun yv =>
        ang yv.2 ^ 2 * (sgn0 (f s yv - g s yv) *
          (Q (fun u => f s (yv.1, u)) yv.2 - Q (fun u => g s (yv.1, u)) yv.2))
      have hG_sh : (∫ xv : Torus1 × Vec3, G (s, xv)) = ∫ yv : Torus1 × Vec3, Gs yv := by
        have hmp := (shift1D_measurePreserving s).integral_comp (shift1DEquiv s).measurableEmbedding Gs
        simpa [G, Gs, shift1D] using hmp
      rw [hG_sh]
      have hGs_int : Integrable Gs volume := by
        have hGs_m : Measurable Gs := by
          have hmQf := (measurable_Q_planar hf.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          have hmQg := (measurable_Q_planar hg.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          exact ((measurable_ang.comp measurable_snd).pow_const 2).mul
            ((measurable_sgn0.comp ((measurable_curry_left hf.meas s).sub (measurable_curry_left hg.meas s))).mul
              (hmQf.sub hmQg))
        refine ⟨hGs_m.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        rw [← (shift1D_measurePreserving s).lintegral_comp hGs_m.eNorm]
        have heq_norm : (fun xv : Torus1 × Vec3 => ‖Gs (shift1D s xv)‖ₑ) = fun xv => ‖G (s, xv)‖ₑ := by
          ext xv; rfl
        rw [heq_norm]
        exact lt_of_le_of_lt (hslice_maj s hs) (ENNReal.mul_lt_top (by norm_num) hCq_lt)
      rw [Measure.volume_eq_prod, integral_prod _ hGs_int]
      have hEs_eq : L * E s = ∫ x : Torus1, L * (∫ v : Vec3, ang v ^ 2 * |f s (x, v) - g s (x, v)|) := by
        dsimp only [E]
        rw [Measure.volume_eq_prod, integral_prod _ (hdiff_int s hsT).1, integral_const_mul]
      rw [hEs_eq]
      refine integral_mono_ae hGs_int.integral_prod_left ((hdiff_int s hsT).1.integral_prod_left.const_mul L) ?_
      filter_upwards [ae_slice_weightedSupENNVel_le (hf_bd s hsT),
                      ae_slice_weightedSupENNVel_le (hg_bd s hsT),
                      hGs_int.prod_right_ae] with x hfx hgx hGs_x
      let a : Vec3 → ℝ := fun v => f s (x, v)
      let b : Vec3 → ℝ := fun v => g s (x, v)
      let δ : Vec3 → ℝ := fun v => |a v - b v|
      let σ : Vec3 → ℝ := fun v => a v + b v
      have ha_m : Measurable a := measurable_slice_vel hf.meas s x
      have hb_m : Measurable b := measurable_slice_vel hg.meas s x
      have ha_nn : ∀ v, 0 ≤ a v := fun v => hf.nonneg s hs.1 (x, v)
      have hb_nn : ∀ v, 0 ≤ b v := fun v => hg.nonneg s hs.1 (x, v)
      have hδ_m : Measurable δ := continuous_abs.measurable.comp (ha_m.sub hb_m)
      have hσ_m : Measurable σ := ha_m.add hb_m
      have hδ_nn : ∀ v, 0 ≤ δ v := fun v => abs_nonneg _
      have hσ_nn : ∀ v, 0 ≤ σ v := fun v => add_nonneg (ha_nn v) (hb_nn v)
      have hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal (2 * M) := by
        refine essSup_le_of_ae_le _ ?_
        filter_upwards
          [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume),
           ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |b v|)) (μ := volume)]
          with v hva hvb
        rw [abs_of_nonneg (ha_nn v)] at hva
        rw [abs_of_nonneg (hb_nn v)] at hvb
        have h1 := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hva hfx)
        have h2 := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hvb hgx)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (hσ_nn v)]; dsimp [σ]; linarith
      have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
        refine le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)) hσ_bd
        rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (hσ_nn v)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ha_nn v, hb_nn v],
          by linarith [ha_nn v, hb_nn v]⟩) (Real.rpow_nonneg (ang_pos v).le p)
      let ψ : Vec3 → ℝ := fun v => ang v ^ 2
      have hψ_m : Measurable ψ := measurable_ang.pow_const 2
      have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
        dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
      obtain ⟨hg1, hl1, _, _⟩ := integrable_mul_Qplus_and_loss hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
        zero_le_one hδ_m hσ_m hψ_m hδ_nn hσ_nn hδ_bd hσ_bd hψ_bd
      obtain ⟨_, hl2, _, _⟩ := integrable_mul_Qplus_and_loss hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
        zero_le_one hσ_m hδ_m hψ_m hσ_nn hδ_nn hσ_bd hδ_bd hψ_bd
      have hI_Q : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v) volume := by
        have h1 := hg1.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold Qplus; rw [← integral_const_mul]
        congr 1; ext w; rw [← integral_const_mul]; congr 1; ext σ0
        simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]; ring
      have hI_l1 : Integrable (fun v : Vec3 => ang v ^ 2 * (δ v * nu σ v)) volume := by
        have h1 := hl1.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      have hI_l2 : Integrable (fun v : Vec3 => ang v ^ 2 * (σ v * nu δ v)) volume := by
        have h1 := hl2.integral_prod_left.integral_prod_left
        convert h1 using 1; ext v; unfold nu; simp [ψ, abs_of_nonneg (sq_nonneg (ang v))]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      have hstep1 : (∫ v : Vec3, Gs (x, v)) ≤
          ∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
            (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) := by
        refine integral_mono_ae hGs_x ((hI_Q.sub (hI_l1.const_mul _)).add (hI_l2.const_mul _)) ?_
        filter_upwards [sgn0_mul_Q_sub_le_ae hp hM0 ha_m hb_m ha_nn hb_nn hfx hgx] with v hv
        dsimp only [Gs]
        have hmul := mul_le_mul_of_nonneg_left hv (sq_nonneg (ang v))
        linarith
      have hlin : (∫ v : Vec3, ((ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) +
            (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v)))) =
          (∫ v : Vec3, ang v ^ 2 * Qplus δ σ v) - (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (δ v * nu σ v)) +
            (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v)) := by
        have h1 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume :=
          hI_l1.const_mul (1 / 2 : ℝ)
        have h2 : Integrable (fun v : Vec3 => (1 / 2 : ℝ) * (ang v ^ 2 * (σ v * nu δ v))) volume :=
          hI_l2.const_mul (1 / 2 : ℝ)
        have hsub : Integrable (fun v : Vec3 => ang v ^ 2 * Qplus δ σ v - (1 / 2 : ℝ) * (ang v ^ 2 * (δ v * nu σ v))) volume :=
          hI_Q.sub h1
        rw [integral_add hsub h2, integral_sub hI_Q h1, integral_const_mul, integral_const_mul]
      rw [hlin, integral_ang_sq_mul_Qplus hp (by linarith) (by linarith) hδ_m hσ_m hδ_nn hσ_nn hδ_bd hσ_bd] at hstep1
      have hcancel : (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (δ v * nu σ v)) +
          (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v)) -
          (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (δ v * nu σ v)) +
          (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v)) =
          ∫ v : Vec3, ang v ^ 2 * (σ v * nu δ v) := by ring
      rw [hcancel] at hstep1
      have hstep2 := integral_ang_sq_mul_nu_le hp (by linarith : 0 ≤ 2 * M) (by linarith : 0 ≤ 2 * M)
        hσ_m hδ_m hσ_nn hδ_nn hσ_bd hδ_bd
      have hL_eq : 2 * (2 * M) * (∫ v : Vec3, ang v ^ (-(p - 3))) = L := by dsimp [L]; ring
      rw [hL_eq] at hstep2
      exact le_trans hstep1 hstep2
    rw [hE_eq, intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
    have hLE_int : IntegrableOn (fun s => L * E s) (Icc (0 : ℝ) t) volume := by
      refine (integrableOn_const (C := L * B) (hs := measure_Icc_lt_top.ne)).mono'
        (hE_meas.const_mul L).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hbd := hE_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hL0 hbd.1)]
      exact mul_le_mul_of_nonneg_left hbd.2 hL0
    refine setIntegral_mono_ae_restrict hG_int.integral_prod_left hLE_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hspatial s hs
  have hET0 : E T = 0 := gronwall_zero_of_le_integral hT hB0 hL0 hE_meas hE_bd hE_gron T ⟨hT, le_rfl⟩
  have hae0 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ 2 * |f T xv - g T xv| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun xv => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (hdiff_int T ⟨hT, le_rfl⟩).1).mp hET0
  filter_upwards [hae0] with xv hxv
  have hang_ne : ang xv.2 ^ 2 ≠ 0 := (pow_pos (ang_pos xv.2) 2).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hxv).resolve_left hang_ne))

/-! ### 3. Exact Duhamel equivalence along characteristics and Gaussian/barrier algebra -/

/-- Integrating factor identity: `∫_0^t exp(-∫_s^t N) * N(s) ds = 1 - exp(-∫_0^t N)`. -/
lemma integral_exp_neg_tail_mul {t : ℝ} (ht : 0 ≤ t) {N : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ N τ)
    (hN_int : IntervalIntegrable N volume 0 t) :
    (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, N τ)) * N s) =
      1 - Real.exp (-(∫ τ in Icc (0 : ℝ) t, N τ)) := by
  let E : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, N τ
  have hE_nn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ E s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_split : ∀ s ∈ Icc (0 : ℝ) t, E t - E s = ∫ τ in Icc s t, N τ := by
    intro s hs
    have h1 : IntervalIntegrable N volume 0 s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable N volume s t :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le hs.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hadd
    dsimp [E]; linarith
  have hE_le : ∀ s ∈ Icc (0 : ℝ) t, E s ≤ E t := fun s hs => by
    have hsub := hE_split s hs
    have hnn : 0 ≤ ∫ τ in Icc s t, N τ :=
      setIntegral_nonneg measurableSet_Icc fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hcomp := ac_comp_sub_eq_integral (a := 0) (t := t) (c := 1) (B := E t + 1)
    ht zero_lt_one (by linarith [hE_nn t ⟨ht, le_rfl⟩])
    (g := fun u => E u + 1) (q := N)
    (Ψ := fun z => Real.exp (z - 1)) (Ψ' := fun z => Real.exp (z - 1))
    hN_int (fun u _ => by dsimp [E]; simp [add_comm])
    (fun u hu => ⟨by linarith [hE_nn u hu], by linarith [hE_le u hu]⟩)
    (fun z _ => by simpa using ((hasDerivAt_id z).sub_const 1).exp)
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
  simp only [add_sub_cancel_right] at hcomp
  have hE0 : E 0 = 0 := by simp [E]
  rw [hE0, Real.exp_zero, intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hcomp
  have hEt_Icc : E t = ∫ τ in Icc (0 : ℝ) t, N τ := by
    dsimp [E]; rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hmul : Real.exp (-E t) * (∫ s in Icc (0 : ℝ) t, Real.exp (E s) * N s) =
      1 - Real.exp (-E t) := by
    rw [← hcomp, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [← hEt_Icc, ← hmul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [← mul_assoc, ← Real.exp_add, show -E t + E s = -(E t - E s) by ring, hE_split s hs]

/-- Exact Duhamel integral formula for an AC function solving `y' + N y = P` on `[0, t]`. -/
theorem duhamel_eq_ac {t : ℝ} (ht : 0 ≤ t)
    {y P N : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ N τ)
    (hN_int : IntervalIntegrable N volume 0 t)
    (hP_int : IntervalIntegrable P volume 0 t)
    (hNy_int : IntervalIntegrable (fun τ => N τ * y τ) volume 0 t)
    (hy : ∀ s ∈ Icc (0 : ℝ) t, y s = y 0 + ∫ τ in (0 : ℝ)..s, (P τ - N τ * y τ)) :
    y t = y 0 * Real.exp (-(∫ τ in Icc (0 : ℝ) t, N τ)) +
      ∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, N τ)) * P s := by
  let E : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, N τ
  let w : ℝ → ℝ := fun s => Real.exp (E s)
  have hE_nn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ E s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_split : ∀ s ∈ Icc (0 : ℝ) t, E t - E s = ∫ τ in Icc s t, N τ := by
    intro s hs
    have h1 : IntervalIntegrable N volume 0 s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable N volume s t :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le hs.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hadd
    dsimp [E]; linarith
  have hE_le : ∀ s ∈ Icc (0 : ℝ) t, E s ≤ E t := fun s hs => by
    have hsub := hE_split s hs
    have hnn : 0 ≤ ∫ τ in Icc s t, N τ :=
      setIntegral_nonneg measurableSet_Icc fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) t) := by
    have hN_on : IntegrableOn N (uIcc (0 : ℝ) t) volume := by
      rwa [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have := intervalIntegral.continuousOn_primitive_interval hN_on
    rwa [uIcc_of_le ht] at this
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) t) := Real.continuous_exp.comp_continuousOn hE_cont
  have hw_eq : ∀ s ∈ Icc (0 : ℝ) t, w s = w 0 + ∫ τ in (0 : ℝ)..s, N τ * w τ := by
    intro s hs
    have hE_s_int : IntervalIntegrable N volume 0 s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hcomp := ac_comp_sub_eq_integral (a := 0) (t := s) (c := 1) (B := E t + 1)
      hs.1 zero_lt_one (by linarith [hE_nn t ⟨ht, le_rfl⟩])
      (g := fun u => E u + 1) (q := N)
      (Ψ := fun z => Real.exp (z - 1)) (Ψ' := fun z => Real.exp (z - 1))
      hE_s_int (fun u _ => by dsimp [E]; simp [add_comm])
      (fun u hu => ⟨by linarith [hE_nn u ⟨hu.1, le_trans hu.2 hs.2⟩],
                    by linarith [hE_le u ⟨hu.1, le_trans hu.2 hs.2⟩]⟩)
      (fun z _ => by simpa using ((hasDerivAt_id z).sub_const 1).exp)
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
    have hrew : (fun τ => Real.exp (E τ + 1 - 1) * N τ) = fun τ => N τ * w τ := by
      ext τ; simp [w, mul_comm]
    rw [hrew] at hcomp; simp only [add_sub_cancel_right] at hcomp
    change w s - Real.exp (E 0) = ∫ τ in (0 : ℝ)..s, N τ * w τ at hcomp
    linarith
  have hw'_int : IntervalIntegrable (fun τ => N τ * w τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
    refine (hN_on.norm.const_mul (Real.exp (E t))).mono'
      (hN_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hprod := ac_prod_sub_eq_integral ht (hP_int.sub hNy_int) hw'_int hy hw_eq
  have hcancel : (fun s => (P s - N s * y s) * w s + y s * (N s * w s)) = fun s => P s * w s := by
    ext s; ring
  rw [hcancel] at hprod
  have hw0 : w 0 = 1 := by simp [w, E]
  rw [hw0, mul_one] at hprod
  have hEt_Icc : E t = ∫ τ in Icc (0 : ℝ) t, N τ := by
    dsimp [E]; rw [intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hcancel_exp : w t * Real.exp (-E t) = 1 := by
    dsimp [w]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hyt : y t = y 0 * Real.exp (-E t) + Real.exp (-E t) * ∫ s in (0 : ℝ)..t, P s * w s := by
    have h1 : y t * w t = y 0 + ∫ s in (0 : ℝ)..t, P s * w s := by linarith
    calc y t = (y t * w t) * Real.exp (-E t) := by rw [mul_assoc, hcancel_exp, mul_one]
      _ = (y 0 + ∫ s in (0 : ℝ)..t, P s * w s) * Real.exp (-E t) := by rw [h1]
      _ = y 0 * Real.exp (-E t) + Real.exp (-E t) * ∫ s in (0 : ℝ)..t, P s * w s := by ring
  rw [hyt, hEt_Icc, intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  dsimp only [w]
  rw [← hEt_Icc, ← mul_assoc, mul_comm (Real.exp (-E t)) (P s), mul_assoc, ← Real.exp_add,
      show -E t + E s = -(E t - E s) by ring, hE_split s hs, mul_comm]

/-- Converse of `duhamel_eq_ac`: if `g` satisfies the Duhamel integral identity on `[0, t]`
with `N ≥ 0` and `N, P` interval-integrable on `[0, t]`, then `g` satisfies the mild equation
`g t = g0 + ∫_0^t (P s - N s * g s) ds`. -/
theorem ac_of_duhamel_eq {t g0 : ℝ} (ht : 0 ≤ t)
    {g P N : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ N τ)
    (hN_int : IntervalIntegrable N volume 0 t)
    (hP_int : IntervalIntegrable P volume 0 t)
    (hg : ∀ s ∈ Icc (0 : ℝ) t,
      g s = g0 * Real.exp (-(∫ τ in Icc (0 : ℝ) s, N τ)) +
        ∫ r in Icc (0 : ℝ) s, Real.exp (-(∫ τ in Icc r s, N τ)) * P r) :
    IntervalIntegrable (fun s => N s * g s) volume 0 t ∧
    g t = g0 + ∫ s in (0 : ℝ)..t, (P s - N s * g s) := by
  let E : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, N τ
  let u : ℝ → ℝ := fun s => Real.exp (-E s)
  let z : ℝ → ℝ := fun s => g0 + ∫ r in (0 : ℝ)..s, Real.exp (E r) * P r
  have hE_nn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ E s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_split : ∀ r s : ℝ, r ∈ Icc (0 : ℝ) s → s ∈ Icc (0 : ℝ) t → E s - E r = ∫ τ in Icc r s, N τ := by
    intro r s hr hs
    have h1 : IntervalIntegrable N volume 0 r :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.1]; exact Icc_subset_Icc_right (le_trans hr.2 hs.2))
    have h2 : IntervalIntegrable N volume r s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.2]; exact Icc_subset_Icc hr.1 hs.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le hr.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hadd
    dsimp [E]; linarith
  have hE_le : ∀ s ∈ Icc (0 : ℝ) t, E s ≤ E t := fun s hs => by
    have hsub := hE_split s t ⟨hs.1, hs.2⟩ ⟨ht, le_rfl⟩
    have hnn : 0 ≤ ∫ τ in Icc s t, N τ :=
      setIntegral_nonneg measurableSet_Icc fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) t) := by
    have hN_on : IntegrableOn N (uIcc (0 : ℝ) t) volume := by
      rwa [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have := intervalIntegral.continuousOn_primitive_interval hN_on
    rwa [uIcc_of_le ht] at this
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) t) :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn hE_cont
  have hz'_int : IntervalIntegrable (fun r => Real.exp (E r) * P r) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hP_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hP_int
    refine (hP_on.norm.const_mul (Real.exp (E t))).mono'
      (((Real.continuous_exp.comp_continuousOn hE_cont).aestronglyMeasurable measurableSet_Icc).mul
        hP_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le r hr)) (norm_nonneg _)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) t, u s = u 0 + ∫ τ in (0 : ℝ)..s, -(N τ * u τ) := by
    intro s hs
    have hE_s_int : IntervalIntegrable N volume 0 s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hcomp := ac_comp_sub_eq_integral (a := 0) (t := s) (c := 1) (B := E t + 1)
      hs.1 zero_lt_one (by linarith [hE_nn t ⟨ht, le_rfl⟩])
      (g := fun r => E r + 1) (q := N)
      (Ψ := fun w => Real.exp (-(w - 1))) (Ψ' := fun w => -Real.exp (-(w - 1)))
      hE_s_int (fun r _ => by dsimp [E]; simp [add_comm])
      (fun r hr => ⟨by linarith [hE_nn r ⟨hr.1, le_trans hr.2 hs.2⟩],
                    by linarith [hE_le r ⟨hr.1, le_trans hr.2 hs.2⟩]⟩)
      (fun w _ => by
        have h1 : HasDerivAt (fun x : ℝ => -(x - 1)) (-1) w := ((hasDerivAt_id w).sub_const 1).neg
        simpa [mul_neg, mul_one] using h1.exp)
      ((Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).neg).continuousOn
    have hrew : (fun τ => -Real.exp (-(E τ + 1 - 1)) * N τ) = fun τ => -(N τ * u τ) := by
      ext τ; simp [u, mul_comm]
    rw [hrew] at hcomp; simp only [add_sub_cancel_right] at hcomp
    change u s - Real.exp (-E 0) = ∫ τ in (0 : ℝ)..s, -(N τ * u τ) at hcomp
    linarith
  have hu'_int : IntervalIntegrable (fun τ => -(N τ * u τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
    refine (hN_on.norm.const_mul 1).mono'
      ((hN_on.aestronglyMeasurable.mul (hu_cont.aestronglyMeasurable measurableSet_Icc)).neg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    have hle1 : Real.exp (-E τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hE_nn τ hτ])
    nlinarith [norm_nonneg (N τ)]
  have hg_eq_zu : ∀ s ∈ Icc (0 : ℝ) t, g s = z s * u s := by
    intro s hs
    rw [hg s hs]
    have hEs_Icc : E s = ∫ τ in Icc (0 : ℝ) s, N τ := by
      dsimp [E]; rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    dsimp only [z, u]
    rw [add_mul, hEs_Icc, intervalIntegral.integral_of_le hs.1,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [← hEs_Icc, mul_right_comm, ← Real.exp_add, show E r + -E s = -(E s - E r) by ring,
        hE_split r s hr hs]
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) t) := by
    have hz'_on : IntegrableOn (fun r => Real.exp (E r) * P r) (uIcc (0 : ℝ) t) volume := by
      rwa [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hprim := intervalIntegral.continuousOn_primitive_interval hz'_on
    rw [uIcc_of_le ht] at hprim
    exact continuousOn_const.add hprim
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) t) :=
    (hz_cont.mul hu_cont).congr fun s hs => hg_eq_zu s hs
  have hNg_int : IntervalIntegrable (fun s => N s * g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
    refine (hN_on.norm.const_mul (max Mg 0)).mono'
      (hN_on.aestronglyMeasurable.mul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (hMg s hs) (le_max_left _ _)) (norm_nonneg _)
  have hz_eq : ∀ s ∈ Icc (0 : ℝ) t, z s = z 0 + ∫ r in (0 : ℝ)..s, Real.exp (E r) * P r := fun s _ => by
    simp [z]
  have hprod := ac_prod_sub_eq_integral ht hz'_int hu'_int hz_eq hu_eq
  have hz0 : z 0 = g0 := by simp [z]
  have hu0 : u 0 = 1 := by simp [u, E]
  rw [hz0, hu0, mul_one, ← hg_eq_zu t ⟨ht, le_rfl⟩] at hprod
  have hcongr : EqOn (fun s => Real.exp (E s) * P s * u s + z s * -(N s * u s))
      (fun s => P s - N s * g s) (uIcc (0 : ℝ) t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    have hexp : Real.exp (E s) * u s = 1 := by
      change Real.exp (E s) * Real.exp (-E s) = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hg_eq_zu s hs]
    calc Real.exp (E s) * P s * u s + z s * -(N s * u s)
        = (Real.exp (E s) * u s) * P s - N s * (z s * u s) := by ring
      _ = P s - N s * (z s * u s) := by rw [hexp, one_mul]
  rw [intervalIntegral.integral_congr hcongr] at hprod
  exact ⟨hNg_int, by linarith⟩

/-- Any Gaussian `K₀ exp(-β₀ |v|²)` has finite `⟨v⟩^p` supremum bound for all `p ≥ 0`. -/
lemma gaussian_weighted_bound {p K0 β0 : ℝ} (hp : 0 ≤ p) (hK0 : 0 < K0) (hβ0 : 0 < β0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3, ang v ^ p * (K0 * Real.exp (-β0 * ‖v‖ ^ 2)) ≤ C := by
  let temp : ℝ := 1 / (2 * β0)
  have htemp : 0 < temp := by dsimp [temp]; positivity
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p 1 temp 0 hp zero_lt_one htemp
  let c : ℝ := K0 * (2 * Real.pi * temp) ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c * KM, mul_pos hc_pos hKM_pos, fun v => ?_⟩
  have heq : K0 * Real.exp (-β0 * ‖v‖ ^ 2) = c * maxwellian 1 0 temp v := by
    unfold maxwellian; simp only [sub_zero, one_mul]
    have hpow : (2 * Real.pi * temp) ^ ((3 : ℝ) / 2) * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hexp : -‖v‖ ^ 2 / (2 * temp) = -β0 * ‖v‖ ^ 2 := by
      dsimp [temp]; field_simp
    rw [hexp]; dsimp [c]
    calc K0 * Real.exp (-β0 * ‖v‖ ^ 2)
        = K0 * ((2 * Real.pi * temp) ^ ((3 : ℝ) / 2) * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
            Real.exp (-β0 * ‖v‖ ^ 2) := by rw [hpow, mul_one]
      _ = _ := by ring
  rw [heq]
  have h1 := hKM v
  nlinarith

/-- The barrier `Ψ_R(v)` is bounded everywhere by a Gaussian `K exp(-(6 / R²) |v|²)`. -/
lemma barrierPsi_le_gaussian {Cstar R : ℝ} (hCstar : 0 ≤ Cstar) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Vec3, barrierPsi Cstar R v ≤ K * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := by
  let K : ℝ := max Cstar 1 * Real.exp 6
  have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos 6)
  have hC_le : Cstar ≤ max Cstar 1 := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨K, hK_pos, fun v => ?_⟩
  unfold barrierPsi
  split_ifs with hv
  · have hang_le1 : ang v ^ (-12 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by norm_num)
    have hexp_ge : Real.exp (-6) ≤ Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
      have hdiv : ‖v‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
      have heq : -(6 / R ^ 2) * ‖v‖ ^ 2 = -6 * (‖v‖ ^ 2 / R ^ 2) := by ring
      linarith
    have hprod : Real.exp 6 * Real.exp (-6) = 1 := by rw [← Real.exp_add]; simp
    calc Cstar * ang v ^ (-12 : ℝ) ≤ Cstar * 1 := mul_le_mul_of_nonneg_left hang_le1 hCstar
      _ ≤ max Cstar 1 * (Real.exp 6 * Real.exp (-6)) := by rw [hprod]; linarith
      _ = K * Real.exp (-6) := by dsimp [K]; ring
      _ ≤ K * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hexp_ge hK_pos.le
  · push Not at hv
    have hangR_le1 : angR R ^ (-12 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by
        unfold angR; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg R])) (by norm_num)
    have hvR_gt1 : 1 ≤ ‖v‖ / R := (one_le_div hR_pos).mpr hv.le
    have hvR_le1 : (‖v‖ / R) ^ (-3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hvR_gt1 (by norm_num)
    have hexp_eq : Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1)) =
        Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have hnn2 : 0 ≤ (‖v‖ / R) ^ (-3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hcoeff : Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) ≤ max Cstar 1 := by
      calc Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ)
          ≤ (Cstar * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hangR_le1 hCstar) hvR_le1 hnn2 (mul_nonneg hCstar zero_le_one)
        _ = Cstar := by ring
        _ ≤ max Cstar 1 := hC_le
    calc Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
          (Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2))
        ≤ max Cstar 1 * (Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = K * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := by dsimp [K]; ring

/-- For large enough `R ≥ R0`, any Gaussian `K₀ exp(-β₀ |v|²)` lies below `(1/2) Ψ_R(v)` for all
`|v| > R`, and `12 ≤ β₀ R²` (so `6 / R² ≤ β₀`). -/
lemma gaussian_le_half_barrierPsi {K0 β0 Cstar R0 : ℝ}
    (hK0 : 0 < K0) (hβ0 : 0 < β0) (hCstar : 0 < Cstar) (hR0 : 1 ≤ R0) :
    ∃ R : ℝ, R0 ≤ R ∧ 12 ≤ β0 * R ^ 2 ∧
      ∀ v : Vec3, R < ‖v‖ → K0 * Real.exp (-β0 * ‖v‖ ^ 2) ≤ (1 / 2 : ℝ) * barrierPsi Cstar R v := by
  let A : ℝ := 128 * K0 * (4 / β0) ^ 7 * (Nat.factorial 7 : ℝ) / Cstar
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let R : ℝ := max R0 (max (Real.sqrt (12 / β0)) (Real.sqrt A))
  have hR_ge_R0 : R0 ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := le_trans hR0 hR_ge_R0
  have hR_pos : 0 < R := by linarith
  have hR_sq1 : 12 / β0 ≤ R ^ 2 := by
    have h1 : Real.sqrt (12 / β0) ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Real.sqrt (12 / β0) ^ 2 ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg (12 / β0)]
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hβR2 : 12 ≤ β0 * R ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR_sq1 hβ0.le
    rwa [mul_div_cancel₀ _ hβ0.ne'] at this
  have hR_sqA : A ≤ R ^ 2 := by
    have h1 : Real.sqrt A ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Real.sqrt A ^ 2 ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg A]
    rwa [Real.sq_sqrt hA_pos.le] at h2
  refine ⟨R, hR_ge_R0, hβR2, fun v hv => ?_⟩
  have hnotle : ¬ (‖v‖ ≤ R) := not_le.mpr hv
  unfold barrierPsi; simp only [hnotle, ite_false]
  let u : ℝ := ‖v‖ / R
  have hu_gt1 : 1 < u := (one_lt_div hR_pos).mpr hv
  have hu_pos : 0 < u := by linarith
  have hv_sq : ‖v‖ ^ 2 = u ^ 2 * R ^ 2 := by dsimp [u]; field_simp
  have hu3_le : u ^ 3 ≤ Real.exp (3 * u ^ 2) := by
    have h1 : u ≤ Real.exp (u ^ 2) := by
      have ha : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
      have hb : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp (u ^ 2)
      linarith
    calc u ^ 3 ≤ (Real.exp (u ^ 2)) ^ 3 := pow_le_pow_left₀ hu_pos.le h1 3
      _ = Real.exp (3 * u ^ 2) := by rw [← Real.exp_natCast_mul]; norm_num
  have hangR_pos : 0 < angR R := Real.sqrt_pos.mpr (by positivity)
  have hangR12 : angR R ^ (12 : ℝ) ≤ 64 * R ^ 12 := by
    have hsq : angR R ^ 2 = 1 + R ^ 2 := Real.sq_sqrt (by positivity)
    have hle : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    have hpow : angR R ^ (12 : ℝ) = (angR R ^ 2) ^ 6 := by
      rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [hpow, hsq]
    calc (1 + R ^ 2) ^ 6 ≤ (2 * R ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) hle 6
      _ = 64 * R ^ 12 := by ring
  let x : ℝ := (β0 / 4) * R ^ 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx7_le : x ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le 7
  have hexp_comb : u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) ≤ Real.exp (-x) := by
    have h1 : β0 * R ^ 2 - 9 ≥ x := by dsimp [x]; linarith
    have hu2_ge1 : 1 ≤ u ^ 2 := by nlinarith
    have h2 : -(β0 * R ^ 2 - 9) * u ^ 2 ≤ -x := by nlinarith
    calc u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2)
        ≤ Real.exp (3 * u ^ 2) * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) :=
          mul_le_mul_of_nonneg_right hu3_le (Real.exp_pos _).le
      _ = Real.exp (-(β0 * R ^ 2 - 9) * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr h2
  have hmain : 64 * K0 * R ^ 12 * Real.exp (-x) ≤ (1 / 2 : ℝ) * Cstar := by
    have hexp_neg : Real.exp (-x) ≤ (Nat.factorial 7 : ℝ) / x ^ 7 := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by positivity
      have hmul : x ^ 7 ≤ Real.exp x * (Nat.factorial 7 : ℝ) := (div_le_iff₀ hfac_pos).mp hx7_le
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos 7)]
      have hinv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr (Real.exp_pos x)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos x).ne', one_mul] at hinv
    have hR12 : 64 * K0 * R ^ 12 * ((Nat.factorial 7 : ℝ) / x ^ 7) =
        ((1 / 2 : ℝ) * Cstar) * (A / R ^ 2) := by
      dsimp only [x, A]
      have hβ_ne : β0 ≠ 0 := hβ0.ne'
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have hC_ne : Cstar ≠ 0 := hCstar.ne'
      field_simp
      ring
    have hAR : A / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hR_sqA
    calc 64 * K0 * R ^ 12 * Real.exp (-x)
        ≤ 64 * K0 * R ^ 12 * ((Nat.factorial 7 : ℝ) / x ^ 7) :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = ((1 / 2 : ℝ) * Cstar) * (A / R ^ 2) := hR12
      _ ≤ ((1 / 2 : ℝ) * Cstar) * 1 := mul_le_mul_of_nonneg_left hAR (by positivity)
      _ = (1 / 2 : ℝ) * Cstar := mul_one _
  have hexp6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hcomb : K0 * angR R ^ (12 : ℝ) * u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) ≤
      (1 / 2 : ℝ) * Cstar * Real.exp 6 := by
    calc K0 * angR R ^ (12 : ℝ) * u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2)
        = K0 * angR R ^ (12 : ℝ) * (u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2)) := by ring
      _ ≤ K0 * (64 * R ^ 12) * Real.exp (-x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hangR12 hK0.le) hexp_comb (by positivity) (by positivity)
      _ = 64 * K0 * R ^ 12 * Real.exp (-x) := by ring
      _ ≤ (1 / 2 : ℝ) * Cstar := hmain
      _ ≤ (1 / 2 : ℝ) * Cstar * Real.exp 6 := by nlinarith
  have hang_cancel : angR R ^ (12 : ℝ) * angR R ^ (-12 : ℝ) = 1 := by
    rw [← Real.rpow_add hangR_pos]; simp
  have hu_cancel : u ^ 3 * u ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu_pos]; simp
  have hfac_nn : 0 ≤ angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) * Real.exp (-6 * u ^ 2) := by
    have := Real.rpow_nonneg hangR_pos.le (-12 : ℝ)
    have := Real.rpow_nonneg hu_pos.le (-3 : ℝ)
    positivity
  have hfinal := mul_le_mul_of_nonneg_right hcomb hfac_nn
  have hlhs_eq : K0 * angR R ^ (12 : ℝ) * u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) *
      (angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) * Real.exp (-6 * u ^ 2)) =
      K0 * Real.exp (-β0 * ‖v‖ ^ 2) := by
    have hexp_mul : Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) * Real.exp (-6 * u ^ 2) =
        Real.exp (-β0 * ‖v‖ ^ 2) := by
      rw [← Real.exp_add, hv_sq]; congr 1; ring
    calc K0 * angR R ^ (12 : ℝ) * u ^ 3 * Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) *
          (angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) * Real.exp (-6 * u ^ 2))
        = K0 * (angR R ^ (12 : ℝ) * angR R ^ (-12 : ℝ)) * (u ^ 3 * u ^ (-3 : ℝ)) *
          (Real.exp (-(β0 * R ^ 2 - 6) * u ^ 2) * Real.exp (-6 * u ^ 2)) := by ring
      _ = K0 * Real.exp (-β0 * ‖v‖ ^ 2) := by rw [hang_cancel, hu_cancel, hexp_mul]; ring
  have hrhs_eq : (1 / 2 : ℝ) * Cstar * Real.exp 6 *
      (angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) * Real.exp (-6 * u ^ 2)) =
      (1 / 2 : ℝ) * (Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
        Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))) := by
    have hexp_mul : Real.exp 6 * Real.exp (-6 * u ^ 2) =
        Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1)) := by
      rw [← Real.exp_add, hv_sq]; congr 1; field_simp; ring
    calc (1 / 2 : ℝ) * Cstar * Real.exp 6 *
          (angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) * Real.exp (-6 * u ^ 2))
        = (1 / 2 : ℝ) * (Cstar * angR R ^ (-12 : ℝ) * u ^ (-3 : ℝ) *
            (Real.exp 6 * Real.exp (-6 * u ^ 2))) := by ring
      _ = _ := by rw [hexp_mul]
  linarith

/-! ### 4. Monotone Duhamel iteration (`gIter`, `gLim`) and proof of `thm_G_proved` -/

/-- Loss rate `ν_f(τ, x + τ v₁, v)` along characteristic `xv`. -/
noncomputable def nuChar (f : ℝ → Torus1 × Vec3 → ℝ) (xv : Torus1 × Vec3) (τ : ℝ) : ℝ :=
  nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2

/-- Explicit Duhamel iteration step with frozen loss rate `ν_f` and gain `Q⁺(h, h)`. -/
noncomputable def duhamelStep (f h : ℝ → Torus1 × Vec3 → ℝ) (t : ℝ) (xv : Torus1 × Vec3) : ℝ :=
  if 0 ≤ t then
    let yv := shift1D (-t) xv
    f 0 yv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f yv τ)) +
    ∫ s in Icc (0 : ℝ) t,
      Real.exp (-(∫ τ in Icc s t, nuChar f yv τ)) *
        Qplus (fun w => h s ((shift1D s yv).1, w)) (fun w => h s ((shift1D s yv).1, w)) yv.2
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
lemma measurable_Qplus_along_char {u : ℝ → Torus1 × Vec3 → ℝ}
    (hu : Measurable (Function.uncurry u)) (xv : Torus1 × Vec3) :
    Measurable (fun s : ℝ => Qplus (fun w => u s ((shift1D s xv).1, w))
      (fun w => u s ((shift1D s xv).1, w)) xv.2) := by
  unfold Qplus
  have hs : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.1.1) := measurable_fst.comp measurable_fst
  have hw : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.1.2) := measurable_snd.comp measurable_fst
  have hσ : Measurable (fun p : (ℝ × Vec3) × Sphere2 => p.2.1) := continuous_subtypeVal.measurable.comp measurable_snd
  have hx : Measurable (fun p : (ℝ × Vec3) × Sphere2 => (shift1D p.1.1 xv).1) :=
    (measurable_shift1D_x xv).comp hs
  have hvpost : Measurable (fun p : (ℝ × Vec3) × Sphere2 => vPost xv.2 p.1.2 p.2.1) := by
    unfold vPost
    exact ((measurable_const.add hw).const_smul (1 / 2 : ℝ)).add
      (((measurable_const.sub hw).norm.div_const 2).smul hσ)
  have hwpost : Measurable (fun p : (ℝ × Vec3) × Sphere2 => wPost xv.2 p.1.2 p.2.1) := by
    unfold wPost
    exact ((measurable_const.add hw).const_smul (1 / 2 : ℝ)).sub
      (((measurable_const.sub hw).norm.div_const 2).smul hσ)
  have hm1 : Measurable (fun p : (ℝ × Vec3) × Sphere2 =>
      ‖xv.2 - p.1.2‖ * (u p.1.1 ((shift1D p.1.1 xv).1, vPost xv.2 p.1.2 p.2.1) *
        u p.1.1 ((shift1D p.1.1 xv).1, wPost xv.2 p.1.2 p.2.1))) :=
    (measurable_const.sub hw).norm.mul
      ((hu.comp (hs.prodMk (hx.prodMk hvpost))).mul (hu.comp (hs.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

/-- Measurability of `s ↦ exp(-∫_s^t ν_f(τ, x + τ v₁, v) dτ)` along a fixed characteristic `xv`. -/
lemma measurable_exp_neg_nuChar_tail {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (xv : Torus1 × Vec3) (t : ℝ) :
    Measurable (fun s : ℝ => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) := by
  have hnu_m : Measurable (fun p : ℝ × ℝ => nuChar f xv p.2) :=
    (measurable_nu_along_char hf xv).comp measurable_snd
  exact Real.continuous_exp.measurable.comp
    (measurable_setIntegral_Icc measurable_id (measurable_const (a := t)) hnu_m).neg

/-- Joint measurability of `duhamelStep f h`. -/
lemma measurable_duhamelStep {f h : ℝ → Torus1 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (duhamelStep f h)) := by
  have hy : Measurable (fun q : ℝ × (Torus1 × Vec3) => shift1D (-q.1) q.2) :=
    measurable_shift1D.comp (measurable_fst.neg.prodMk measurable_snd)
  have hnu_joint : Measurable (fun p : (ℝ × (Torus1 × Vec3)) × ℝ => nuChar f (shift1D (-p.1.1) p.1.2) p.2) := by
    have hm_nu := measurable_nu_planar hf
    have harg : Measurable (fun p : (ℝ × (Torus1 × Vec3)) × ℝ =>
        (p.2, shift1D p.2 (shift1D (-p.1.1) p.1.2))) :=
      measurable_snd.prodMk (measurable_shift1D.comp (measurable_snd.prodMk (hy.comp measurable_fst)))
    exact hm_nu.comp harg
  have hE0 : Measurable (fun q : ℝ × (Torus1 × Vec3) =>
      ∫ τ in Icc (0 : ℝ) q.1, nuChar f (shift1D (-q.1) q.2) τ) :=
    measurable_setIntegral_Icc measurable_const measurable_fst hnu_joint
  have hEst : Measurable (fun p : (ℝ × (Torus1 × Vec3)) × ℝ =>
      ∫ τ in Icc p.2 p.1.1, nuChar f (shift1D (-p.1.1) p.1.2) τ) := by
    have hnu3 : Measurable (fun r : ((ℝ × (Torus1 × Vec3)) × ℝ) × ℝ =>
        nuChar f (shift1D (-r.1.1.1) r.1.1.2) r.2) :=
      hnu_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact measurable_setIntegral_Icc measurable_snd (measurable_fst.comp measurable_fst) hnu3
  have hQ_joint : Measurable (fun p : (ℝ × (Torus1 × Vec3)) × ℝ =>
      Qplus (fun w => h p.2 ((shift1D p.2 (shift1D (-p.1.1) p.1.2)).1, w))
            (fun w => h p.2 ((shift1D p.2 (shift1D (-p.1.1) p.1.2)).1, w))
            (shift1D (-p.1.1) p.1.2).2) := by
    have hm_Q := measurable_Qplus_planar hh hh
    have harg : Measurable (fun p : (ℝ × (Torus1 × Vec3)) × ℝ =>
        (p.2, shift1D p.2 (shift1D (-p.1.1) p.1.2))) :=
      measurable_snd.prodMk (measurable_shift1D.comp (measurable_snd.prodMk (hy.comp measurable_fst)))
    exact hm_Q.comp harg
  have hint : Measurable (fun q : ℝ × (Torus1 × Vec3) =>
      ∫ s in Icc (0 : ℝ) q.1,
        Real.exp (-(∫ τ in Icc s q.1, nuChar f (shift1D (-q.1) q.2) τ)) *
          Qplus (fun w => h s ((shift1D s (shift1D (-q.1) q.2)).1, w))
                (fun w => h s ((shift1D s (shift1D (-q.1) q.2)).1, w))
                (shift1D (-q.1) q.2).2) :=
    measurable_setIntegral_Icc measurable_const measurable_fst
      ((Real.continuous_exp.measurable.comp hEst.neg).mul hQ_joint)
  have hf0 : Measurable (fun q : ℝ × (Torus1 × Vec3) => f 0 (shift1D (-q.1) q.2)) :=
    (measurable_curry_left hf 0).comp hy
  have hmain : Measurable (fun q : ℝ × (Torus1 × Vec3) =>
      f 0 (shift1D (-q.1) q.2) * Real.exp (-(∫ τ in Icc (0 : ℝ) q.1, nuChar f (shift1D (-q.1) q.2) τ)) +
      ∫ s in Icc (0 : ℝ) q.1,
        Real.exp (-(∫ τ in Icc s q.1, nuChar f (shift1D (-q.1) q.2) τ)) *
          Qplus (fun w => h s ((shift1D s (shift1D (-q.1) q.2)).1, w))
                (fun w => h s ((shift1D s (shift1D (-q.1) q.2)).1, w))
                (shift1D (-q.1) q.2).2) :=
    (hf0.mul (Real.continuous_exp.measurable.comp hE0.neg)).add hint
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hmain measurable_const

/-- Evaluation of `duhamelStep` along a characteristic `shift1D t xv` (`t ≥ 0`). -/
lemma duhamelStep_shift1D (f h : ℝ → Torus1 × Vec3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (xv : Torus1 × Vec3) :
    duhamelStep f h t (shift1D t xv) =
      f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) +
      ∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
          Qplus (fun w => h s ((shift1D s xv).1, w)) (fun w => h s ((shift1D s xv).1, w)) xv.2 := by
  unfold duhamelStep
  simp only [ht, ite_true]
  have hinv : shift1D (-t) (shift1D t xv) = xv := by
    rw [shift1D_add, add_neg_cancel, shift1D_zero]
  simp only [hinv]

/-- Nonnegativity of `duhamelStep f h` when `f 0 ≥ 0` and `h ≥ 0` on `[0, ∞)`. -/
lemma duhamelStep_nonneg {f h : ℝ → Torus1 × Vec3 → ℝ}
    (hf0 : ∀ xv, 0 ≤ f 0 xv) (hh : ∀ s ≥ 0, ∀ xv, 0 ≤ h s xv) (t : ℝ) (xv : Torus1 × Vec3) :
    0 ≤ duhamelStep f h t xv := by
  unfold duhamelStep
  split_ifs with ht
  · refine add_nonneg (mul_nonneg (hf0 _) (Real.exp_pos _).le) ?_
    refine setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hh s hs.1 _) (hh s hs.1 _)))
  · exact le_rfl

/-- Clamped monotone Duhamel iterates `g₀ = 0`, `g_{n+1} = min(duhamelStep f g_n, f)`. -/
noncomputable def gIter (f : ℝ → Torus1 × Vec3 → ℝ) : ℕ → ℝ → Torus1 × Vec3 → ℝ
  | 0, _, _ => 0
  | n + 1, t, xv => min (duhamelStep f (gIter f n) t xv) (f t xv)

/-- Pointwise extended-real supremum limit `g(t, xv) = (⨆ n, ofReal (gIter f n t xv)).toReal`. -/
noncomputable def gLim (f : ℝ → Torus1 × Vec3 → ℝ) (t : ℝ) (xv : Torus1 × Vec3) : ℝ :=
  (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)).toReal

lemma measurable_gIter {f : ℝ → Torus1 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    ∀ n : ℕ, Measurable (Function.uncurry (gIter f n))
  | 0 => measurable_const
  | n + 1 => (measurable_duhamelStep hf (measurable_gIter hf n)).min hf

lemma measurable_gLim {f : ℝ → Torus1 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (gLim f)) :=
  ENNReal.measurable_toReal.comp
    (Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (measurable_gIter hf n))

lemma gIter_nonneg_le {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv) :
    ∀ n : ℕ, ∀ t ≥ 0, ∀ xv, 0 ≤ gIter f n t xv ∧ gIter f n t xv ≤ f t xv
  | 0, t, ht, xv => ⟨le_rfl, hf_nn t ht xv⟩
  | n + 1, t, ht, xv => by
      have ih := gIter_nonneg_le hf_nn n
      refine ⟨le_min (duhamelStep_nonneg (hf_nn 0 le_rfl) (fun s hs yv => (ih s hs yv).1) t xv) (hf_nn t ht xv),
        min_le_right _ _⟩

lemma gLim_nonneg_le {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv) {t : ℝ} (ht : 0 ≤ t) (xv : Torus1 × Vec3) :
    0 ≤ gLim f t xv ∧ gLim f t xv ≤ f t xv := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)) ≤ ENNReal.ofReal (f t xv) :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (gIter_nonneg_le hf_nn n t ht xv).2
  simpa [gLim, ENNReal.toReal_ofReal (hf_nn t ht xv)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup

/-- Good characteristic set for `f` (with uniform `‖f(t)‖₁₂ ≤ M`): along a.e. `xv`,
slices are bounded on every `[0, N]` and `f` satisfies the exact Duhamel identity for all `t ≥ 0`. -/
lemma ae_char_duhamel_f {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal M) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      (∀ N : ℕ, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        weightedSupENNVel 12 (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal M) ∧
      (∀ t ≥ 0, IntervalIntegrable (nuChar f xv) volume 0 t ∧
        IntervalIntegrable (fun s => Qplus (fun w => f s ((shift1D s xv).1, w))
          (fun w => f s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
        f t (shift1D t xv) = duhamelStep f f t (shift1D t xv)) := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  have hnat : ∀ N : ℕ, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ang xv.2 ^ (12 : ℝ) * f s (shift1D s xv) ≤ M) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        weightedSupENNVel 12 (fun w => f s ((shift1D s xv).1, w)) ≤ ENNReal.ofReal M) :=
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
  have hPf_int : IntervalIntegrable (fun s => Qplus (fun w => f s ((shift1D s xv).1, w))
      (fun w => f s ((shift1D s xv).1, w)) xv.2) volume 0 t := by
    have h1 := hP_int.const_mul (ang xv.2 ^ (12 : ℝ))⁻¹
    convert h1 using 1; ext s; field_simp [hang_pos12.ne']
  have hNf_int : IntervalIntegrable (fun s => nuChar f xv s * f s (shift1D s xv)) volume 0 t := by
    have h1 := hNy_int.const_mul (ang xv.2 ^ (12 : ℝ))⁻¹
    convert h1 using 1; ext s; unfold nuChar; field_simp [hang_pos12.ne']
  have hf_ac : ∀ s ∈ Icc (0 : ℝ) t, f s (shift1D s xv) = f 0 (shift1D 0 xv) +
      ∫ τ in (0 : ℝ)..s, (Qplus (fun w => f τ ((shift1D τ xv).1, w))
        (fun w => f τ ((shift1D τ xv).1, w)) xv.2 - nuChar f xv τ * f τ (shift1D τ xv)) := by
    intro s hs
    rw [shift1D_zero, (hmild s hs.1).2]
    congr 1; refine intervalIntegral.integral_congr fun τ _ => ?_
    unfold Q nuChar; dsimp only
    have hsh : ((shift1D τ xv).1, xv.2) = shift1D τ xv := rfl
    rw [hsh]; ring
  have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
  have hduh := duhamel_eq_ac (y := fun s => f s (shift1D s xv)) (N := nuChar f xv)
    ht hN_nn hN_int hPf_int hNf_int hf_ac
  rw [shift1D_zero] at hduh
  rw [duhamelStep_shift1D f f ht xv]
  exact ⟨hN_int, hPf_int, hduh⟩

/-- Along a.e. characteristic `xv`, for every `N : ℕ` and a.e. `s ∈ [0, N]`,
`Q⁺(h₁(s)) ≤ Q⁺(h₂(s))` whenever `0 ≤ h₁ ≤ᵐ h₂ ≤ f`. -/
lemma ae_char_Qplus_mono {M : ℝ}
    {f h1 h2 : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal M)
    (hm1 : Measurable (Function.uncurry h1)) (hm2 : Measurable (Function.uncurry h2))
    (hb1 : ∀ s ≥ 0, ∀ xv, 0 ≤ h1 s xv ∧ h1 s xv ≤ f s xv)
    (hb2 : ∀ s ≥ 0, ∀ xv, 0 ≤ h2 s xv ∧ h2 s xv ≤ f s xv)
    (hle : ∀ s ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, h1 s xv ≤ h2 s xv) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ N : ℕ, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
      Qplus (fun w => h1 s ((shift1D s xv).1, w)) (fun w => h1 s ((shift1D s xv).1, w)) xv.2 ≤
      Qplus (fun w => h2 s ((shift1D s xv).1, w)) (fun w => h2 s ((shift1D s xv).1, w)) xv.2 := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  rw [ae_all_iff]
  intro N
  have hQ1 := measurable_Qplus_planar hm1 hm1
  have hQ2 := measurable_Qplus_planar hm2 hm2
  refine ae_time_of_forall_ae_space
    (fun q : ℝ × (Torus1 × Vec3) =>
      Qplus (fun w => h1 q.1 ((shift1D q.1 q.2).1, w)) (fun w => h1 q.1 ((shift1D q.1 q.2).1, w)) q.2.2 ≤
      Qplus (fun w => h2 q.1 ((shift1D q.1 q.2).1, w)) (fun w => h2 q.1 ((shift1D q.1 q.2).1, w)) q.2.2) ?_ ?_
  · exact measurableSet_le
      (hQ1.comp (measurable_fst.prodMk measurable_shift1D))
      (hQ2.comp (measurable_fst.prodMk measurable_shift1D))
  · intro s hs
    let S : Set (Torus1 × Vec3) := {yv | ¬ (
      Qplus (fun w => h1 s (yv.1, w)) (fun w => h1 s (yv.1, w)) yv.2 ≤
      Qplus (fun w => h2 s (yv.1, w)) (fun w => h2 s (yv.1, w)) yv.2)}
    have hS_m : MeasurableSet S :=
      (measurableSet_le (hQ1.comp (measurable_const (a := s) |>.prodMk measurable_id))
        (hQ2.comp (measurable_const (a := s) |>.prodMk measurable_id))).compl
    let indS : Torus1 × Vec3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
    have hind_m : Measurable indS := measurable_const.indicator hS_m
    have hprod : ∀ᵐ yv : Torus1 × Vec3 ∂volume,
        Qplus (fun w => h1 s (yv.1, w)) (fun w => h1 s (yv.1, w)) yv.2 ≤
        Qplus (fun w => h2 s (yv.1, w)) (fun w => h2 s (yv.1, w)) yv.2 := by
      rw [ae_iff]
      have hvol : (volume : Measure (Torus1 × Vec3)) S = ∫⁻ yv : Torus1 × Vec3, indS yv :=
        (lintegral_indicator_one hS_m).symm
      change (volume : Measure (Torus1 × Vec3)) S = 0
      rw [hvol, Measure.volume_eq_prod, MeasureTheory.lintegral_prod indS hind_m.aemeasurable,
          lintegral_eq_zero_iff (hind_m.lintegral_prod_right' (ν := volume))]
      have hle_prod : ∀ᵐ y : Torus1 ∂volume, ∀ᵐ w : Vec3 ∂volume, h1 s (y, w) ≤ h2 s (y, w) := by
        have h0 := hle s hs.1
        rw [Measure.volume_eq_prod] at h0
        exact Measure.ae_ae_of_ae_prod h0
      filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1), hle_prod] with y hfy hley
      have hbd_of : ∀ (u : ℝ → Torus1 × Vec3 → ℝ), (∀ xv, 0 ≤ u s xv ∧ u s xv ≤ f s xv) →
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
    filter_upwards [(shift1D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
    exact hxv

/-- Monotonicity of `duhamelStep` along a.e. characteristic simultaneously for all `t ≥ 0`. -/
lemma ae_char_duhamel_mono {M : ℝ} (hM : 0 ≤ M)
    {f h1 h2 : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal M)
    (hm1 : Measurable (Function.uncurry h1)) (hm2 : Measurable (Function.uncurry h2))
    (hb1 : ∀ s ≥ 0, ∀ xv, 0 ≤ h1 s xv ∧ h1 s xv ≤ f s xv)
    (hb2 : ∀ s ≥ 0, ∀ xv, 0 ≤ h2 s xv ∧ h2 s xv ≤ f s xv)
    (hle : ∀ s ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, h1 s xv ≤ h2 s xv) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      duhamelStep f h1 t (shift1D t xv) ≤ duhamelStep f h2 t (shift1D t xv) := by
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
  have hPf_int : IntegrableOn (fun s => Qplus (fun w => f s ((shift1D s xv).1, w))
      (fun w => f s ((shift1D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
  have hm_exp : Measurable (fun s : ℝ => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) :=
    measurable_exp_neg_nuChar_tail hsol.meas xv t
  have hint_of : ∀ (u : ℝ → Torus1 × Vec3 → ℝ), Measurable (Function.uncurry u) →
      (∀ s ≥ 0, ∀ yv, 0 ≤ u s yv ∧ u s yv ≤ f s yv) →
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
        Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2 ≤
        Qplus (fun w => f s ((shift1D s xv).1, w)) (fun w => f s ((shift1D s xv).1, w)) xv.2) →
      IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
        Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2)
        (Icc (0 : ℝ) t) volume := by
    intro u hmu hbu huf
    have hm_Qu := measurable_Qplus_along_char hmu xv
    refine hPf_int.mono' (hm_exp.mul hm_Qu).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, huf] with s hs hsle
    have hQnn : 0 ≤ Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2 :=
      integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hbu s hs.1 _).1 (hbu s hs.1 _).1)
    have hexp1 : Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
        integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans hs.1 hτ.1) _)))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
    calc Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
          Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2
        ≤ 1 * Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2 :=
          mul_le_mul_of_nonneg_right hexp1 hQnn
      _ = Qplus (fun w => u s ((shift1D s xv).1, w)) (fun w => u s ((shift1D s xv).1, w)) xv.2 := one_mul _
      _ ≤ Qplus (fun w => f s ((shift1D s xv).1, w)) (fun w => f s ((shift1D s xv).1, w)) xv.2 := hsle
  rw [duhamelStep_shift1D f h1 ht xv, duhamelStep_shift1D f h2 ht xv]
  refine add_le_add le_rfl (setIntegral_mono_ae_restrict
    (hint_of h1 hm1 hb1 (ae_restrict_of_ae_restrict_of_subset hsub (h1f N)))
    (hint_of h2 hm2 hb2 (ae_restrict_of_ae_restrict_of_subset hsub (h2f N))) ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h12 N)] with s hs
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

/-- Steps 1 & 2 of `thm:G`: `gIter f n` is monotone in `n` and bounded a.e. by `barrierPsi Cstar R`. -/
lemma gIter_mono_and_le_barrierPsi
    {Cstar R Cbar C4 : ℝ} (hCstar : 0 < Cstar) (hR : 1 ≤ R) (hCbar : 0 < Cbar)
    (hR_small : Cbar * Cstar * R ^ (-8 : ℝ) * C4 ≤ 1 / 4)
    {f : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal (Cstar / 2))
    (hf0_half : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f 0 xv ≤ (1 / 2 : ℝ) * barrierPsi Cstar R xv.2)
    (hloss_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ∀ t ≥ 0, (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) ≤ C4)
    (hbar_R : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) → (∀ v, h v ≤ barrierPsi Cstar R v) →
      ∀ v : Vec3, R ≤ ‖v‖ →
        Qplus h h v ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
          Cbar * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v) :
    (∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, gIter f n t xv ≤ gIter f (n + 1) t xv) ∧
    (∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, gLim f t xv ≤ barrierPsi Cstar R xv.2) := by
  have hR_pos : 0 < R := by linarith
  let Ψ : Vec3 → ℝ := barrierPsi Cstar R
  have hΨ_meas : Measurable Ψ := measurable_barrierPsi Cstar R
  have hΨ_nn : ∀ v : Vec3, 0 ≤ Ψ v := fun v => barrierPsi_nonneg hCstar.le hR_pos v
  have hgIter_mono : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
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
      have hsh : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
          gIter f (n + 1) t (shift1D t xv) ≤ gIter f (n + 2) t (shift1D t xv) := by
        filter_upwards [hstep] with xv hxv
        exact min_le_min_right _ (hxv t ht)
      filter_upwards [(shift1D_measurePreserving (-t)).quasiMeasurePreserving.ae hsh] with xv hxv
      have hinv : shift1D t (shift1D (-t) xv) = xv := by rw [shift1D_add, neg_add_cancel, shift1D_zero]
      simpa [hinv] using hxv
  have hgIter_le_Ψ : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      gIter f n t xv ≤ Ψ xv.2 := by
    intro n
    induction n with
    | zero =>
      intro t _
      exact Eventually.of_forall fun xv => hΨ_nn xv.2
    | succ n ih =>
      intro t ht
      let h : ℝ → Torus1 × Vec3 → ℝ := fun s xv => min (gIter f n s xv) (Ψ xv.2)
      have hh_meas : Measurable (Function.uncurry h) :=
        (measurable_gIter hsol.meas n).min (hΨ_meas.comp (measurable_snd.comp measurable_snd))
      have hh_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ h s xv ∧ h s xv ≤ f s xv := fun s hs xv =>
        ⟨le_min (gIter_nonneg_le hsol.nonneg n s hs xv).1 (hΨ_nn xv.2),
         le_trans (min_le_left _ _) (gIter_nonneg_le hsol.nonneg n s hs xv).2⟩
      have hgn_le_h : ∀ s ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, gIter f n s xv ≤ h s xv := fun s hs => by
        filter_upwards [ih s hs] with xv hxv; exact le_min le_rfl hxv
      have hQ_le_h := ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hh_meas
        (gIter_nonneg_le hsol.nonneg n) hh_bd hgn_le_h
      have hQ_le_f := ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hsol.meas
        (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
        (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
      have hf_t_poly : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
          ang xv.2 ^ (12 : ℝ) * f t (shift1D t xv) ≤ Cstar / 2 := by
        have h1 : ∀ᵐ yv : Torus1 × Vec3 ∂volume, ang yv.2 ^ (12 : ℝ) * f t yv ≤ Cstar / 2 := by
          filter_upwards [ae_le_essSup (f := fun yv : Torus1 × Vec3 => ENNReal.ofReal (ang yv.2 ^ (12 : ℝ) * |f t yv|)) (μ := volume)]
            with yv hyv
          rw [abs_of_nonneg (hsol.nonneg t ht yv)] at hyv
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans hyv (hf_unif t ht))
        filter_upwards [(shift1D_measurePreserving t).quasiMeasurePreserving.ae h1] with xv hxv
        simpa [shift1D] using hxv
      obtain ⟨N, hNt⟩ := exists_nat_ge t
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
      have hsh : ∀ᵐ xv : Torus1 × Vec3 ∂volume, gIter f (n + 1) t (shift1D t xv) ≤ Ψ xv.2 := by
        filter_upwards [ae_char_duhamel_f (by positivity) hsol hf_unif,
                        hloss_ae, hf0_half, hf_t_poly, hQ_le_h, hQ_le_f]
          with xv hcf hloss h0 hpoly hQh hQf
        by_cases hv : ‖xv.2‖ ≤ R
        · have h1 : gIter f (n + 1) t (shift1D t xv) ≤ f t (shift1D t xv) := min_le_right _ _
          have hpos12 : 0 < ang xv.2 ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos xv.2) 12
          have h2 : f t (shift1D t xv) ≤ (Cstar / 2) * ang xv.2 ^ (-12 : ℝ) := by
            rw [Real.rpow_neg (ang_pos xv.2).le, ← div_eq_mul_inv, le_div_iff₀ hpos12, mul_comm]; exact hpoly
          dsimp only [Ψ]; unfold barrierPsi; simp only [hv, ite_true]
          have hnn : 0 ≤ Cstar * ang xv.2 ^ (-12 : ℝ) := mul_nonneg hCstar.le (Real.rpow_nonneg (ang_pos xv.2).le _)
          linarith
        · push Not at hv
          have hN_int : IntervalIntegrable (nuChar f xv) volume 0 t := (hcf.2 t ht).1
          have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
            integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
          have hPf_int : IntegrableOn (fun s => Qplus (fun w => f s ((shift1D s xv).1, w))
              (fun w => f s ((shift1D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
          have hm_exp := measurable_exp_neg_nuChar_tail hsol.meas xv t
          have hQn_int : IntegrableOn (fun s => Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
              Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                    (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2) (Icc (0 : ℝ) t) volume := by
            have hm_Q := measurable_Qplus_along_char (measurable_gIter hsol.meas n) xv
            refine hPf_int.mono' (hm_exp.mul hm_Q).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
                            ae_restrict_of_ae_restrict_of_subset hsub (hQf N)] with s hs hle
            have hQnn : 0 ≤ Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 :=
              integral_nonneg fun w => integral_nonneg fun σ =>
                mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n s hs.1 _).1
                  (gIter_nonneg_le hsol.nonneg n s hs.1 _).1)
            have hexp1 : Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
                hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩))
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
            calc Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
                  Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                        (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2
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
                Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                      (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
              ((1 / 2 : ℝ) * Ψ xv.2) * (Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) * nuChar f xv s) +
              (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) := by
            filter_upwards [ae_restrict_mem measurableSet_Icc,
                            ae_restrict_of_ae_restrict_of_subset hsub (hQh N),
                            ae_restrict_of_ae_restrict_of_subset hsub (hcf.1 N)] with s hs hqle hfs_bd
            have hbar_s := hbar_R (fun w => h s ((shift1D s xv).1, w))
              (measurable_slice_vel hh_meas s (shift1D s xv).1)
              (fun w => (hh_bd s hs.1 _).1) (fun w => min_le_right _ _) xv.2 hv.le
            have hnu_le : nu (fun w => h s ((shift1D s xv).1, w)) xv.2 ≤ nuChar f xv s := by
              have hdom : Integrable (fun w : Vec3 => (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ))) volume :=
                (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 12 - 1)).const_mul _
              have hf_ae : ∀ᵐ w : Vec3 ∂volume,
                  ‖xv.2 - w‖ * f s ((shift1D s xv).1, w) ≤ (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ)) := by
                filter_upwards [ae_le_essSup (f := fun w : Vec3 =>
                    ENNReal.ofReal (ang w ^ (12 : ℝ) * |f s ((shift1D s xv).1, w)|)) (μ := volume)] with w hw
                rw [abs_of_nonneg (hsol.nonneg s hs.1 _)] at hw
                have h1 : ang w ^ (12 : ℝ) * f s ((shift1D s xv).1, w) ≤ Cstar / 2 :=
                  (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans hw hfs_bd)
                have hfw : f s ((shift1D s xv).1, w) ≤ (Cstar / 2) * ang w ^ (-12 : ℝ) := by
                  have hpos : 0 < ang w ^ (12 : ℝ) := Real.rpow_pos_of_pos (ang_pos w) 12
                  rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
                have hang1 : ang w * ang w ^ (-12 : ℝ) = ang w ^ (-(12 - 1 : ℝ)) := by
                  rw [← Real.rpow_one_add' (ang_pos w).le (by norm_num)]; norm_num
                calc ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)
                    ≤ (2 * ang xv.2 * ang w) * ((Cstar / 2) * ang w ^ (-12 : ℝ)) :=
                      mul_le_mul (norm_sub_le_two_ang_mul xv.2 w) hfw (hsol.nonneg s hs.1 _)
                        (by have := ang_pos xv.2; have := ang_pos w; positivity)
                  _ = (2 * ang xv.2 * (Cstar / 2)) * (ang w * ang w ^ (-12 : ℝ)) := by ring
                  _ = (2 * ang xv.2 * (Cstar / 2)) * ang w ^ (-(12 - 1 : ℝ)) := by rw [hang1]
              have hInt_f : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * f s ((shift1D s xv).1, w)) volume := by
                refine hdom.mono' (((measurable_const.sub measurable_id).norm).mul
                  (measurable_slice_vel hsol.meas s (shift1D s xv).1)).aestronglyMeasurable ?_
                filter_upwards [hf_ae] with w hw
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg s hs.1 _))]; exact hw
              have hInt_h : Integrable (fun w : Vec3 => ‖xv.2 - w‖ * h s ((shift1D s xv).1, w)) volume := by
                refine hInt_f.mono' (((measurable_const.sub measurable_id).norm).mul
                  (measurable_slice_vel hh_meas s (shift1D s xv).1)).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh_bd s hs.1 _).1)]
                exact mul_le_mul_of_nonneg_left (hh_bd s hs.1 _).2 (norm_nonneg _)
              exact integral_mono hInt_h hInt_f fun w => mul_le_mul_of_nonneg_left (hh_bd s hs.1 _).2 (norm_nonneg _)
            have hQ_comb : Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
                (1 / 2 : ℝ) * nuChar f xv s * Ψ xv.2 + Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2 := by
              have h1 := le_trans hqle hbar_s
              have h2 : (1 / 2 : ℝ) * nu (fun w => h s ((shift1D s xv).1, w)) xv.2 * Ψ xv.2 ≤
                  (1 / 2 : ℝ) * nuChar f xv s * Ψ xv.2 := by
                have := mul_le_mul_of_nonneg_left hnu_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
                exact mul_le_mul_of_nonneg_right this (hΨ_nn xv.2)
              linarith
            have hmul := mul_le_mul_of_nonneg_left hQ_comb (Real.exp_pos (-(∫ τ in Icc s t, nuChar f xv τ))).le
            linarith
          have hint_le : (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ)) *
              Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
                    (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2) ≤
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
          have hstep : gIter f (n + 1) t (shift1D t xv) ≤ duhamelStep f (gIter f n) t (shift1D t xv) :=
            min_le_left _ _
          rw [duhamelStep_shift1D f (gIter f n) ht xv] at hstep
          have hfirst : f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) ≤
              ((1 / 2 : ℝ) * Ψ xv.2) * Real.exp (-(∫ τ in Icc (0 : ℝ) t, nuChar f xv τ)) :=
            mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
          have hlast : (Cbar * Cstar * R ^ (-8 : ℝ) * Ψ xv.2) * C4 ≤ (1 / 4 : ℝ) * Ψ xv.2 := by
            have h1 := mul_le_mul_of_nonneg_right hR_small (hΨ_nn xv.2)
            linarith
          have hΨnn := hΨ_nn xv.2
          linarith
      filter_upwards [(shift1D_measurePreserving (-t)).quasiMeasurePreserving.ae hsh] with xv hxv
      have hinv : shift1D t (shift1D (-t) xv) = xv := by rw [shift1D_add, neg_add_cancel, shift1D_zero]
      have hsh2 : (shift1D (-t) xv).2 = xv.2 := rfl
      simpa [hinv, hsh2] using hxv
  refine ⟨hgIter_mono, fun t ht => ?_⟩
  have hall : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ n : ℕ, gIter f n t xv ≤ Ψ xv.2 :=
    ae_all_iff.mpr fun n => hgIter_le_Ψ n t ht
  filter_upwards [hall] with xv hxv
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (gIter f n t xv)) ≤ ENNReal.ofReal (Ψ xv.2) :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (hxv n)
  simpa [gLim, ENNReal.toReal_ofReal (hΨ_nn xv.2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup

/-- Step 3a of `thm:G`: the monotone limit `g = gLim f` satisfies the mild equation
`(∂_t + v₁ ∂_x) g + ν_f g = Q⁺(g, g)` along a.e. characteristic for all `t ≥ 0`. -/
lemma gLim_mild_ae {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal M)
    (hgIter_mono : ∀ n : ℕ, ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, gIter f n t xv ≤ gIter f (n + 1) t xv) :
    ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => Qplus (fun w => gLim f s ((shift1D s xv).1, w))
        (fun w => gLim f s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
      IntervalIntegrable (fun s => nuChar f xv s * gLim f s (shift1D s xv)) volume 0 t ∧
      gLim f t (shift1D t xv) = f 0 xv +
        ∫ s in (0 : ℝ)..t, (Qplus (fun w => gLim f s ((shift1D s xv).1, w))
          (fun w => gLim f s ((shift1D s xv).1, w)) xv.2 - nuChar f xv s * gLim f s (shift1D s xv)) := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  let g : ℝ → Torus1 × Vec3 → ℝ := gLim f
  have hg_meas : Measurable (Function.uncurry g) := measurable_gLim hsol.meas
  have hg_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ g s xv ∧ g s xv ≤ f s xv := fun s hs xv => gLim_nonneg_le hsol.nonneg hs xv
  have hQ_lim_char : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ N : ℕ,
      ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        (∀ n : ℕ, Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
            (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift1D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift1D s xv).1, w)) xv.2) ∧
        (⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
            (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2)) =
          ENNReal.ofReal (Qplus (fun w => g s ((shift1D s xv).1, w))
            (fun w => g s ((shift1D s xv).1, w)) xv.2) := by
    have h1 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ n : ℕ, ∀ N : ℕ,
        ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
          Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
            (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift1D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift1D s xv).1, w)) xv.2 :=
      ae_all_iff.mpr fun n => ae_char_Qplus_mono hsol hf_unif
        (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas (n + 1))
        (gIter_nonneg_le hsol.nonneg n) (gIter_nonneg_le hsol.nonneg (n + 1)) (hgIter_mono n)
    have h2 : ∀ N : ℕ, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
          (⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
              (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2)) =
            ENNReal.ofReal (Qplus (fun w => g s ((shift1D s xv).1, w))
              (fun w => g s ((shift1D s xv).1, w)) xv.2) := by
      intro N
      let lhsFn : ℝ × (Torus1 × Vec3) → ℝ≥0∞ := fun q =>
        ⨆ n : ℕ, ENNReal.ofReal (Qplus (fun w => gIter f n q.1 (q.2.1, w))
          (fun w => gIter f n q.1 (q.2.1, w)) q.2.2)
      let rhsFn : ℝ × (Torus1 × Vec3) → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (Qplus (fun w => g q.1 (q.2.1, w)) (fun w => g q.1 (q.2.1, w)) q.2.2)
      have hlhs_m : Measurable lhsFn :=
        Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
          (measurable_Qplus_planar (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas n))
      have hrhs_m : Measurable rhsFn := ENNReal.measurable_ofReal.comp (measurable_Qplus_planar hg_meas hg_meas)
      refine ae_time_of_forall_ae_space
        (fun q : ℝ × (Torus1 × Vec3) => lhsFn (q.1, shift1D q.1 q.2) = rhsFn (q.1, shift1D q.1 q.2)) ?_ ?_
      · exact measurableSet_eq_fun
          (hlhs_m.comp (measurable_fst.prodMk measurable_shift1D))
          (hrhs_m.comp (measurable_fst.prodMk measurable_shift1D))
      · intro s hs
        let S : Set (Torus1 × Vec3) := {yv | ¬ (lhsFn (s, yv) = rhsFn (s, yv))}
        have hS_m : MeasurableSet S :=
          (measurableSet_eq_fun (hlhs_m.comp (measurable_const (a := s) |>.prodMk measurable_id))
            (hrhs_m.comp (measurable_const (a := s) |>.prodMk measurable_id))).compl
        let indS : Torus1 × Vec3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
        have hind_m : Measurable indS := measurable_const.indicator hS_m
        have hprod : ∀ᵐ yv : Torus1 × Vec3 ∂volume, lhsFn (s, yv) = rhsFn (s, yv) := by
          rw [ae_iff]
          have hvol : (volume : Measure (Torus1 × Vec3)) S = ∫⁻ yv : Torus1 × Vec3, indS yv :=
            (lintegral_indicator_one hS_m).symm
          change (volume : Measure (Torus1 × Vec3)) S = 0
          rw [hvol, Measure.volume_eq_prod, MeasureTheory.lintegral_prod indS hind_m.aemeasurable,
              lintegral_eq_zero_iff (hind_m.lintegral_prod_right' (ν := volume))]
          have hmono_y : ∀ᵐ y : Torus1 ∂volume, ∀ n : ℕ, ∀ᵐ w : Vec3 ∂volume,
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
        filter_upwards [(shift1D_measurePreserving s).quasiMeasurePreserving.ae hprod] with xv hxv
        exact hxv
    rw [← ae_all_iff] at h2
    filter_upwards [h1, h2] with xv h1x h2x
    intro N
    have h1N : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        ∀ n : ℕ, Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
            (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
          Qplus (fun w => gIter f (n + 1) s ((shift1D s xv).1, w))
            (fun w => gIter f (n + 1) s ((shift1D s xv).1, w)) xv.2 :=
      ae_all_iff.mpr fun n => h1x n N
    filter_upwards [h1N, h2x N] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  have hgn_le_f_duh : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ n : ℕ, ∀ t ≥ 0,
      duhamelStep f (gIter f n) t (shift1D t xv) ≤ duhamelStep f f t (shift1D t xv) :=
    ae_all_iff.mpr fun n => ae_char_duhamel_mono hM hsol hf_unif
      (measurable_gIter hsol.meas n) hsol.meas
      (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
      (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
  have hgn_mono_duh : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ n : ℕ, ∀ t ≥ 0,
      duhamelStep f (gIter f n) t (shift1D t xv) ≤ duhamelStep f (gIter f (n + 1)) t (shift1D t xv) :=
    ae_all_iff.mpr fun n => ae_char_duhamel_mono hM hsol hf_unif
      (measurable_gIter hsol.meas n) (measurable_gIter hsol.meas (n + 1))
      (gIter_nonneg_le hsol.nonneg n) (gIter_nonneg_le hsol.nonneg (n + 1)) (hgIter_mono n)
  have hQ_g_le_f := ae_char_Qplus_mono hsol hf_unif hg_meas hsol.meas hg_bd
    (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩) (fun s hs => Eventually.of_forall fun xv => (hg_bd s hs xv).2)
  have hQ_gn_le_f : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ n : ℕ, ∀ N : ℕ,
      ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        Qplus (fun w => gIter f n s ((shift1D s xv).1, w))
          (fun w => gIter f n s ((shift1D s xv).1, w)) xv.2 ≤
        Qplus (fun w => f s ((shift1D s xv).1, w))
          (fun w => f s ((shift1D s xv).1, w)) xv.2 :=
    ae_all_iff.mpr fun n => ae_char_Qplus_mono hsol hf_unif (measurable_gIter hsol.meas n) hsol.meas
      (gIter_nonneg_le hsol.nonneg n) (fun s hs xv => ⟨hsol.nonneg s hs xv, le_rfl⟩)
      (fun s hs => Eventually.of_forall fun xv => (gIter_nonneg_le hsol.nonneg n s hs xv).2)
  filter_upwards [ae_char_duhamel_f hM hsol hf_unif,
                  hgn_le_f_duh, hgn_mono_duh, hQ_lim_char, hQ_g_le_f, hQ_gn_le_f]
    with xv hcf hle_f hmono_d hQlim hQgf hQgnf
  have hg_duh_all : ∀ s ≥ 0, g s (shift1D s xv) = duhamelStep f g s (shift1D s xv) := by
    intro s hs
    have hseq_mono : Monotone (fun n : ℕ => gIter f n s (shift1D s xv)) :=
      monotone_nat_of_le_succ fun n => by
        cases n with
        | zero => exact (gIter_nonneg_le hsol.nonneg 1 s hs _).1
        | succ m => exact min_le_min_right _ (hmono_d m s hs)
    have hseq_eq : ∀ n : ℕ, gIter f (n + 1) s (shift1D s xv) =
        duhamelStep f (gIter f n) s (shift1D s xv) := fun n => by
      dsimp only [gIter]
      exact min_eq_left (le_trans (hle_f n s hs) (hcf.2 s hs).2.2.symm.le)
    have hseq_tend : Tendsto (fun n : ℕ => gIter f (n + 1) s (shift1D s xv)) atTop
        (nhds (g s (shift1D s xv))) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (gIter f n s (shift1D s xv))) atTop
          (nhds (⨆ n : ℕ, ENNReal.ofReal (gIter f n s (shift1D s xv)))) :=
        tendsto_atTop_iSup fun m n hmn => ENNReal.ofReal_le_ofReal (hseq_mono hmn)
      have hfin : (⨆ n : ℕ, ENNReal.ofReal (gIter f n s (shift1D s xv))) ≠ ⊤ :=
        (lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (gIter_nonneg_le hsol.nonneg n s hs _).2)
          ENNReal.ofReal_lt_top).ne
      have h2 := (ENNReal.continuousAt_toReal hfin).tendsto.comp h1
      have h3 : (fun n : ℕ => (ENNReal.ofReal (gIter f n s (shift1D s xv))).toReal) =
          fun n => gIter f n s (shift1D s xv) := by
        ext n; exact ENNReal.toReal_ofReal (gIter_nonneg_le hsol.nonneg n s hs _).1
      rw [Function.comp_def, h3] at h2
      exact h2.comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hNs⟩ := exists_nat_ge s
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNs
    have hPf_on : IntegrableOn (fun r => Qplus (fun w => f r ((shift1D r xv).1, w))
        (fun w => f r ((shift1D r xv).1, w)) xv.2) (Icc (0 : ℝ) s) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp (hcf.2 s hs).2.1
    have hm_exp := measurable_exp_neg_nuChar_tail hsol.meas xv s
    have hdom : Tendsto (fun n : ℕ => ∫ r in Icc (0 : ℝ) s,
        Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
          Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
                (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2) atTop
        (nhds (∫ r in Icc (0 : ℝ) s,
          Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
            Qplus (fun w => g r ((shift1D r xv).1, w))
                  (fun w => g r ((shift1D r xv).1, w)) xv.2)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun r => Qplus (fun w => f r ((shift1D r xv).1, w)) (fun w => f r ((shift1D r xv).1, w)) xv.2)
        (fun n => (hm_exp.mul (measurable_Qplus_along_char (measurable_gIter hsol.meas n) xv)).aestronglyMeasurable)
        hPf_on ?_ ?_
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Icc,
                        ae_restrict_of_ae_restrict_of_subset hsub (hQgnf n N)] with r hr hle
        have hQnn : 0 ≤ Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
            (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n r hr.1 _).1
              (gIter_nonneg_le hsol.nonneg n r hr.1 _).1)
        have hexp1 : Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (setIntegral_nonneg measurableSet_Icc fun τ hτ =>
            integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ (le_trans hr.1 hτ.1) _)))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hQnn)]
        calc Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
              Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
                    (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2
            ≤ 1 * _ := mul_le_mul_of_nonneg_right hexp1 hQnn
          _ = _ := one_mul _
          _ ≤ _ := hle
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
                        ae_restrict_of_ae_restrict_of_subset hsub (hQlim N)] with r hr ⟨hmQ, hsupQ⟩
        have hQ_nn_n : ∀ n, 0 ≤ Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
            (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2 := fun n =>
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (gIter_nonneg_le hsol.nonneg n r hr.1 _).1
              (gIter_nonneg_le hsol.nonneg n r hr.1 _).1)
        have hQ_nn_g : 0 ≤ Qplus (fun w => g r ((shift1D r xv).1, w))
            (fun w => g r ((shift1D r xv).1, w)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd r hr.1 _).1 (hg_bd r hr.1 _).1)
        have ht1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
            (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2)) atTop
            (nhds (ENNReal.ofReal (Qplus (fun w => g r ((shift1D r xv).1, w))
              (fun w => g r ((shift1D r xv).1, w)) xv.2))) := by
          rw [← hsupQ]
          exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hmQ n))
        have ht2 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht1
        have hrew : (fun n : ℕ => (ENNReal.ofReal (Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
            (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2)).toReal) =
            fun n => Qplus (fun w => gIter f n r ((shift1D r xv).1, w))
              (fun w => gIter f n r ((shift1D r xv).1, w)) xv.2 := by
          ext n; exact ENNReal.toReal_ofReal (hQ_nn_n n)
        rw [Function.comp_def, hrew, ENNReal.toReal_ofReal hQ_nn_g] at ht2
        exact ht2.const_mul _
    have hduh_tend : Tendsto (fun n : ℕ => duhamelStep f (gIter f n) s (shift1D s xv)) atTop
        (nhds (duhamelStep f g s (shift1D s xv))) := by
      simp_rw [duhamelStep_shift1D f _ hs xv]
      exact tendsto_const_nhds.add hdom
    simp_rw [hseq_eq] at hseq_tend
    exact tendsto_nhds_unique hseq_tend hduh_tend
  intro t ht
  obtain ⟨N, hNt⟩ := exists_nat_ge t
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hNt
  have hPg_int : IntervalIntegrable (fun s => Qplus (fun w => g s ((shift1D s xv).1, w))
      (fun w => g s ((shift1D s xv).1, w)) xv.2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hPf_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hcf.2 t ht).2.1
    have hm_Qg := measurable_Qplus_along_char hg_meas xv
    refine hPf_on.mono' hm_Qg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
                    ae_restrict_of_ae_restrict_of_subset hsub (hQgf N)] with s hs hle
    have hQnn : 0 ≤ Qplus (fun w => g s ((shift1D s xv).1, w)) (fun w => g s ((shift1D s xv).1, w)) xv.2 :=
      integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd s hs.1 _).1 (hg_bd s hs.1 _).1)
    rw [Real.norm_of_nonneg hQnn]; exact hle
  have hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ nuChar f xv τ := fun τ hτ =>
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ.1 _)
  have hduh_s : ∀ s ∈ Icc (0 : ℝ) t,
      g s (shift1D s xv) = f 0 xv * Real.exp (-(∫ τ in Icc (0 : ℝ) s, nuChar f xv τ)) +
        ∫ r in Icc (0 : ℝ) s, Real.exp (-(∫ τ in Icc r s, nuChar f xv τ)) *
          Qplus (fun w => g r ((shift1D r xv).1, w)) (fun w => g r ((shift1D r xv).1, w)) xv.2 :=
    fun s hs => (hg_duh_all s hs.1).trans (duhamelStep_shift1D f g hs.1 xv)
  obtain ⟨hNg_int, hmild_g⟩ := ac_of_duhamel_eq (g := fun s => g s (shift1D s xv))
    ht hN_nn (hcf.2 t ht).1 hPg_int hduh_s
  exact ⟨hPg_int, hNg_int, hmild_g⟩

set_option maxHeartbeats 600000 in
/-- Step 3b of `thm:G`: Gronwall on `E(t) = ∫ ⟨v⟩² (f(t) - g(t))` proves `f t =ᵐ g t` for all `t ≥ 0`. -/
lemma gLim_eq_f_ae {M : ℝ} (hM0 : 0 ≤ M)
    {f : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol 12 f)
    (hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal M)
    (hg_mild_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => Qplus (fun w => gLim f s ((shift1D s xv).1, w))
        (fun w => gLim f s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
      IntervalIntegrable (fun s => nuChar f xv s * gLim f s (shift1D s xv)) volume 0 t ∧
      gLim f t (shift1D t xv) = f 0 xv +
        ∫ s in (0 : ℝ)..t, (Qplus (fun w => gLim f s ((shift1D s xv).1, w))
          (fun w => gLim f s ((shift1D s xv).1, w)) xv.2 - nuChar f xv s * gLim f s (shift1D s xv))) :
    ∀ T ≥ 0, f T =ᵐ[volume] gLim f T := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  let g : ℝ → Torus1 × Vec3 → ℝ := gLim f
  have hg_meas : Measurable (Function.uncurry g) := measurable_gLim hsol.meas
  have hg_bd : ∀ s ≥ 0, ∀ xv, 0 ≤ g s xv ∧ g s xv ≤ f s xv := fun s hs xv => gLim_nonneg_le hsol.nonneg hs xv
  intro T hT
  let d : ℝ → Torus1 × Vec3 → ℝ := fun t xv => f t xv - g t xv
  have hd_meas : Measurable (Function.uncurry d) := hsol.meas.sub hg_meas
  have hd_nn : ∀ t ≥ 0, ∀ xv, 0 ≤ d t xv := fun t ht xv => sub_nonneg.mpr (hg_bd t ht xv).2
  let E : ℝ → ℝ := fun t => ∫ xv : Torus1 × Vec3, ang xv.2 ^ 2 * d t xv
  have hE_meas : Measurable E :=
    (((measurable_ang.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul hd_meas).stronglyMeasurable.integral_prod_right.measurable
  let Ip2 : ℝ := ∫ v : Vec3, ang v ^ (-(12 - 2 : ℝ))
  let B : ℝ := M * Ip2
  have hB0 : 0 ≤ B := mul_nonneg hM0 (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  have hd_int : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * d s xv) volume ∧ E s ≤ B := by
    intro s hs
    have hdom : Integrable (fun xv : Torus1 × Vec3 => M * ang xv.2 ^ (-(12 - 2 : ℝ))) volume := by
      rw [Measure.volume_eq_prod]
      have h1 := (integrable_const (1 : ℝ) : Integrable (fun _ : Torus1 => (1 : ℝ)) volume).mul_prod
        (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 12 - 2))
      simpa using h1.const_mul M
    have hfs_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ (12 : ℝ) * f s xv ≤ M := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ (12 : ℝ) * |f s xv|)) (μ := volume)]
        with xv hxv
      rw [abs_of_nonneg (hsol.nonneg s hs.1 xv)] at hxv
      exact (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hf_unif s hs.1))
    have hpt : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ 2 * d s xv ≤ M * ang xv.2 ^ (-(12 - 2 : ℝ)) := by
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
    have hint_s : Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * d s xv) volume := by
      refine hdom.mono' (((measurable_ang.comp measurable_snd).pow_const 2).mul (measurable_curry_left hd_meas s)).aestronglyMeasurable ?_
      filter_upwards [hpt] with xv hxv
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hd_nn s hs.1 xv))]; exact hxv
    refine ⟨hint_s, ?_⟩
    have hdom_eval : (∫ xv : Torus1 × Vec3, M * ang xv.2 ^ (-(12 - 2 : ℝ))) = B := by
      rw [Measure.volume_eq_prod, integral_const_mul]
      have h1 : (∫ xv : Torus1 × Vec3, ang xv.2 ^ (-(12 - 2 : ℝ)) ∂(volume.prod volume)) =
          (∫ _ : Torus1, (1 : ℝ)) * (∫ v : Vec3, ang v ^ (-(12 - 2 : ℝ))) := by
        have := integral_prod_mul (μ := (volume : Measure Torus1)) (ν := (volume : Measure Vec3))
          (f := fun _ : Torus1 => (1 : ℝ)) (g := fun v : Vec3 => ang v ^ (-(12 - 2 : ℝ)))
        simpa using this
      rw [h1, integral_const, show (volume : Measure Torus1).real Set.univ = 1 by simp [Measure.real]]
      simp [B, Ip2]
    exact (integral_mono_ae hint_s hdom hpt).trans_eq hdom_eval
  have hE_bd : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ E s ∧ E s ≤ B := fun s hs =>
    ⟨integral_nonneg fun xv => mul_nonneg (sq_nonneg _) (hd_nn s hs.1 xv), (hd_int s hs).2⟩
  let L : ℝ := 2 * M * (∫ v : Vec3, ang v ^ (-(12 - 3 : ℝ)))
  have hL0 : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  let D : ℝ × (Torus1 × Vec3) → ℝ := fun q =>
    ang q.2.2 ^ 2 * (Qplus (fun u => f q.1 ((shift1D q.1 q.2).1, u)) (fun u => f q.1 ((shift1D q.1 q.2).1, u)) q.2.2 -
      Qplus (fun u => g q.1 ((shift1D q.1 q.2).1, u)) (fun u => g q.1 ((shift1D q.1 q.2).1, u)) q.2.2 -
      nuChar f q.2 q.1 * d q.1 (shift1D q.1 q.2))
  have hD_meas : Measurable D := by
    have hsh := measurable_shift1D
    have hQf := (measurable_Qplus_planar hsol.meas hsol.meas).comp (measurable_fst.prodMk hsh)
    have hQg := (measurable_Qplus_planar hg_meas hg_meas).comp (measurable_fst.prodMk hsh)
    have hnu := (measurable_nu_planar hsol.meas).comp (measurable_fst.prodMk hsh)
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
    have hslice_maj : ∀ s ∈ Icc (0 : ℝ) t, (∫⁻ xv : Torus1 × Vec3, ‖D (s, xv)‖ₑ) ≤ 4 * Cq := by
      intro s hs
      let Ds : Torus1 × Vec3 → ℝ≥0∞ := fun yv =>
        ENNReal.ofReal (ang yv.2 ^ 2 *
          (Qplus (fun u => f s (yv.1, u)) (fun u => f s (yv.1, u)) yv.2 +
           f s yv * nu (fun u => f s (yv.1, u)) yv.2 +
           Qplus (fun u => g s (yv.1, u)) (fun u => g s (yv.1, u)) yv.2 +
           g s yv * nu (fun u => g s (yv.1, u)) yv.2))
      have hDs_m : Measurable Ds := by
        have hmQf := (measurable_Qplus_planar hsol.meas hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmQg := (measurable_Qplus_planar hg_meas hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnuf := (measurable_nu_planar hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        have hmnug := (measurable_nu_planar hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
        exact ENNReal.measurable_ofReal.comp
          (((measurable_ang.comp measurable_snd).pow_const 2).mul
            (((hmQf.add ((measurable_curry_left hsol.meas s).mul hmnuf)).add hmQg).add
              ((measurable_curry_left hg_meas s).mul hmnug)))
      have hpt_le : ∀ xv : Torus1 × Vec3, ‖D (s, xv)‖ₑ ≤ Ds (shift1D s xv) := by
        intro xv
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [D, Ds, nuChar, d]
        have hsh2 : (shift1D s xv).2 = xv.2 := rfl
        rw [hsh2, abs_mul, abs_of_nonneg (sq_nonneg (ang xv.2))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hQf_nn : 0 ≤ Qplus (fun u => f s ((shift1D s xv).1, u)) (fun u => f s ((shift1D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hsol.nonneg s hs.1 _) (hsol.nonneg s hs.1 _))
        have hQg_nn : 0 ≤ Qplus (fun u => g s ((shift1D s xv).1, u)) (fun u => g s ((shift1D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => integral_nonneg fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hg_bd s hs.1 _).1 (hg_bd s hs.1 _).1)
        have hnu_nn : 0 ≤ nu (fun u => f s ((shift1D s xv).1, u)) xv.2 :=
          integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg s hs.1 _)
        have hd_le_f : 0 ≤ f s (shift1D s xv) - g s (shift1D s xv) ∧
            f s (shift1D s xv) - g s (shift1D s xv) ≤ f s (shift1D s xv) :=
          ⟨sub_nonneg.mpr (hg_bd s hs.1 (shift1D s xv)).2, by linarith [(hg_bd s hs.1 (shift1D s xv)).1]⟩
        have hloss_le : 0 ≤ nu (fun u => f s ((shift1D s xv).1, u)) xv.2 * (f s (shift1D s xv) - g s (shift1D s xv)) ∧
            nu (fun u => f s ((shift1D s xv).1, u)) xv.2 * (f s (shift1D s xv) - g s (shift1D s xv)) ≤
            f s (shift1D s xv) * nu (fun u => f s ((shift1D s xv).1, u)) xv.2 :=
          ⟨mul_nonneg hnu_nn hd_le_f.1, by nlinarith⟩
        have hgn_nn : 0 ≤ g s (shift1D s xv) * nu (fun u => g s ((shift1D s xv).1, u)) xv.2 :=
          mul_nonneg (hg_bd s hs.1 (shift1D s xv)).1
            (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg_bd s hs.1 ((shift1D s xv).1, w)).1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (∫⁻ xv : Torus1 × Vec3, ‖D (s, xv)‖ₑ)
          ≤ ∫⁻ xv : Torus1 × Vec3, Ds (shift1D s xv) := lintegral_mono hpt_le
        _ = ∫⁻ yv : Torus1 × Vec3, Ds yv := (shift1D_measurePreserving s).lintegral_comp hDs_m
        _ = ∫⁻ x : Torus1, ∫⁻ v : Vec3, Ds (x, v) := by
              rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hDs_m.aemeasurable]
        _ ≤ ∫⁻ _ : Torus1, 4 * Cq := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_slice_weightedSupENNVel_le (hf_unif s hs.1)] with x hfx
              have hgx : weightedSupENNVel 12 (fun v => g s (x, v)) ≤ ENNReal.ofReal M :=
                le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (by
                  rw [abs_of_nonneg (hg_bd s hs.1 (x, v)).1, abs_of_nonneg (hsol.nonneg s hs.1 (x, v))]
                  exact mul_le_mul_of_nonneg_left (hg_bd s hs.1 (x, v)).2 (Real.rpow_nonneg (ang_pos v).le 12)))) hfx
              exact lintegral_ang_sq_Q_majorant_le hp12 hM0
                (measurable_slice_vel hsol.meas s x) (measurable_slice_vel hg_meas s x)
                (fun v => hsol.nonneg s hs.1 (x, v)) (fun v => (hg_bd s hs.1 (x, v)).1) hfx hgx
        _ = 4 * Cq := by rw [lintegral_const, volume_torus1_univ, mul_one]
    have hD_int : Integrable D ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
      refine ⟨hD_meas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [MeasureTheory.lintegral_prod _ hD_meas.eNorm.aemeasurable]
      have htot : (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus1 × Vec3, ‖D (s, xv)‖ₑ) ≤
          (4 * Cq) * volume (Icc (0 : ℝ) t) := by
        calc (∫⁻ s in Icc (0 : ℝ) t, ∫⁻ xv : Torus1 × Vec3, ‖D (s, xv)‖ₑ)
            ≤ ∫⁻ _ in Icc (0 : ℝ) t, (4 * Cq) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              exact hslice_maj s hs
          _ = (4 * Cq) * volume (Icc (0 : ℝ) t) := setLIntegral_const _ _
      exact lt_of_le_of_lt htot (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hCq_lt) measure_Icc_lt_top)
    have hae_char : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        ang xv.2 ^ 2 * d t (shift1D t xv) = ∫ s in Icc (0 : ℝ) t, D (s, xv) := by
      filter_upwards [hsol.mild_eq, hg_mild_ae] with xv hfm hgm
      obtain ⟨hPg, hNg, hg_eq⟩ := hgm t ht.1
      have hf_eq := (hfm t ht.1).2
      have hd_eq : d t (shift1D t xv) = ∫ s in (0 : ℝ)..t,
          (Qplus (fun u => f s ((shift1D s xv).1, u)) (fun u => f s ((shift1D s xv).1, u)) xv.2 -
           Qplus (fun u => g s ((shift1D s xv).1, u)) (fun u => g s ((shift1D s xv).1, u)) xv.2 -
           nuChar f xv s * d s (shift1D s xv)) := by
        dsimp only [d, g]
        rw [hf_eq, hg_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hfm t ht.1).1 (hPg.sub hNg)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        unfold Q nuChar; dsimp only
        have hsh : ((shift1D s xv).1, xv.2) = shift1D s xv := rfl
        rw [hsh]; ring
      rw [hd_eq, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hE_eq : E t = ∫ s in Icc (0 : ℝ) t, ∫ xv : Torus1 × Vec3, D (s, xv) := by
      have hsh_eq : E t = ∫ xv : Torus1 × Vec3, ang xv.2 ^ 2 * d t (shift1D t xv) :=
        ((shift1D_measurePreserving t).integral_comp (shift1DEquiv t).measurableEmbedding
          (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * d t xv)).symm
      rw [hsh_eq, integral_congr_ae hae_char, ← integral_prod_symm _ hD_int, integral_prod _ hD_int]
    have hspatial : ∀ s ∈ Icc (0 : ℝ) t, (∫ xv : Torus1 × Vec3, D (s, xv)) ≤ L * E s := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      let Ds : Torus1 × Vec3 → ℝ := fun yv =>
        ang yv.2 ^ 2 * (Qplus (fun u => f s (yv.1, u)) (fun u => f s (yv.1, u)) yv.2 -
          Qplus (fun u => g s (yv.1, u)) (fun u => g s (yv.1, u)) yv.2 -
          nu (fun u => f s (yv.1, u)) yv.2 * d s yv)
      have hD_sh : (∫ xv : Torus1 × Vec3, D (s, xv)) = ∫ yv : Torus1 × Vec3, Ds yv := by
        have hmp := (shift1D_measurePreserving s).integral_comp (shift1DEquiv s).measurableEmbedding Ds
        simpa [D, Ds, nuChar, shift1D] using hmp
      rw [hD_sh]
      have hDs_int : Integrable Ds volume := by
        have hDs_m : Measurable Ds := by
          have hmQf := (measurable_Qplus_planar hsol.meas hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          have hmQg := (measurable_Qplus_planar hg_meas hg_meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          have hmnuf := (measurable_nu_planar hsol.meas).comp (measurable_const (a := s) |>.prodMk measurable_id)
          exact ((measurable_ang.comp measurable_snd).pow_const 2).mul
            ((hmQf.sub hmQg).sub (hmnuf.mul (measurable_curry_left hd_meas s)))
        refine ⟨hDs_m.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        rw [← (shift1D_measurePreserving s).lintegral_comp hDs_m.eNorm]
        have heq_norm : (fun xv : Torus1 × Vec3 => ‖Ds (shift1D s xv)‖ₑ) = fun xv => ‖D (s, xv)‖ₑ := by
          ext xv; rfl
        rw [heq_norm]
        exact lt_of_le_of_lt (hslice_maj s hs) (ENNReal.mul_lt_top (by norm_num) hCq_lt)
      rw [Measure.volume_eq_prod, integral_prod _ hDs_int]
      have hEs_eq : L * E s = ∫ x : Torus1, L * (∫ v : Vec3, ang v ^ 2 * d s (x, v)) := by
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
  have hae0 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ 2 * d T xv = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun xv => mul_nonneg (sq_nonneg _) (hd_nn T hT xv))
      (hd_int T ⟨hT, le_rfl⟩).1).mp hET0
  filter_upwards [hae0] with xv hxv
  have hang_ne : ang xv.2 ^ 2 ≠ 0 := (pow_pos (ang_pos xv.2) 2).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxv).resolve_left hang_ne)

/-- Core `u = 0, p = 12` case of Theorem 2.4 (`thm:G`). -/
theorem thm_G_zero_p12
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (m0 temp K0 β0 : ℝ)
    (hm0 : 0 < m0) (htemp : 0 < temp) (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (f : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol 12 f)
    (hdat : PlanarDatum 12 (f 0) m0 0 temp)
    (hgauss0 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f 0 xv ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (K β : ℝ), 0 < K ∧ 0 < β ∧ β ≤ β0 ∧
      ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, f t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
  have hp12 : (6 : ℝ) < 12 := by norm_num
  obtain ⟨hH_cons, _⟩ := lem_H hZ4 hsol hdat
  let H0 : ℝ := relEntropy1D (f 0) (maxwellian m0 0 temp)
  have hH0 : 0 ≤ H0 := (hH_cons 0 le_rfl).2.2.2
  obtain ⟨CA, hCA_pos, hCA⟩ := thm_A_proved hZ2 hZ4 hZ5 hZ6 12 m0 0 temp H0 hp12 hm0 htemp hH0
  have hwn0 : 0 ≤ weightedNorm1D 12 (f 0) := ENNReal.toReal_nonneg
  let W : ℝ := CA * (1 + weightedNorm1D 12 (f 0))
  have hW_pos : 0 < W := mul_pos hCA_pos (by linarith)
  let Cstar : ℝ := 2 * W
  have hCstar_pos : 0 < Cstar := by dsimp [Cstar]; linarith
  have hf_unif : ∀ t ≥ 0, weightedSupENN1D 12 (f t) ≤ ENNReal.ofReal (Cstar / 2) := by
    intro t ht
    obtain ⟨Mt, _, hMt⟩ := hsol.bounded_on_Icc t ht
    have hfin : weightedSupENN1D 12 (f t) ≠ ⊤ :=
      (lt_of_le_of_lt (hMt t ⟨ht, le_rfl⟩) ENNReal.ofReal_lt_top).ne
    have hnorm : weightedNorm1D 12 (f t) ≤ Cstar / 2 := by
      have h1 := hCA f hsol hdat le_rfl t ht
      dsimp only [Cstar, W]; linarith
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hnorm
  obtain ⟨T0, c0, C4, _, _, hC4_pos, hloss_all⟩ := lem_loss hZ2 hZ4 12 m0 temp H0 hp12 hm0 htemp hH0
  have hloss_ae : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      ∀ t ≥ 0, (∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ τ in Icc s t, nuChar f xv τ))) ≤ C4 := by
    filter_upwards [hloss_all f hsol hdat le_rfl] with xv hxv t ht
    exact hxv.2 0 t le_rfl ht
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
  have hf0_half : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f 0 xv ≤ (1 / 2 : ℝ) * barrierPsi Cstar R xv.2 := by
    have hf0_poly : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ang xv.2 ^ (12 : ℝ) * f 0 xv ≤ Cstar / 2 := by
      filter_upwards [ae_le_essSup (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ (12 : ℝ) * |f 0 xv|)) (μ := volume)]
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
  obtain ⟨K, hK_pos, hΨ_gauss⟩ := barrierPsi_le_gaussian hCstar_pos.le hR_ge1
  refine ⟨K, 6 / R ^ 2, hK_pos, by positivity, ?_, fun t ht => ?_⟩
  · rw [div_le_iff₀ (pow_pos hR_pos 2)]; linarith
  · filter_upwards [hf_eq_g t ht, hgLim_le_Ψ t ht] with xv heq hle
    rw [heq]; exact le_trans hle (hΨ_gauss xv.2)

/-- **Theorem 2.4 (`thm:G`, Uniform Gaussian bound):**
Under the standing assumptions (`p > 6`), if `f₀(x, v) ≤ K₀ exp(-β₀ |v|²)` a.e. with
`K₀, β₀ > 0`, then there exist `K > 0` and `β ∈ (0, β₀]` such that for all `t ≥ 0` and
a.e. `(x, v) ∈ 𝕋 × ℝ³`, `f(t, x, v) ≤ K exp(-β |v|²)`. -/
theorem thm_G_proved
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (p m0 : ℝ) (u : Vec3) (temp K0 β0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (f : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol p f)
    (hdat : PlanarDatum p (f 0) m0 u temp)
    (hgauss0 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f 0 xv ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (K β : ℝ), 0 < K ∧ 0 < β ∧ β ≤ β0 ∧
      ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, f t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
  -- Step 1: Galilean shift to mean velocity `0`
  obtain ⟨_, _, _, _, hgal⟩ := galilean_shift_planar p u hp
  obtain ⟨hsol0, hdat0, _, _⟩ := hgal m0 temp f hsol hdat
  let f0 : ℝ → Torus1 × Vec3 → ℝ := galileanShift1D u f
  -- Gaussian bound for `f0 0`: `‖v‖² ≤ 2‖v + u‖² + 2‖u‖²`
  let K0' : ℝ := K0 * Real.exp (β0 * ‖u‖ ^ 2)
  let β0' : ℝ := β0 / 2
  have hK0'_pos : 0 < K0' := mul_pos hK0 (Real.exp_pos _)
  have hβ0'_pos : 0 < β0' := by dsimp [β0']; positivity
  have hgauss0' : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f0 0 xv ≤ K0' * Real.exp (-β0' * ‖xv.2‖ ^ 2) := by
    have hmp : MeasurePreserving (fun xv : Torus1 × Vec3 => (xv.1 + ((0 * u 0 : ℝ) : Torus1), xv.2 + u))
        (volume : Measure (Torus1 × Vec3)) volume :=
      (measurePreserving_add_right (volume : Measure Torus1) ((0 * u 0 : ℝ) : Torus1)).prod
        (measurePreserving_add_right (volume : Measure Vec3) u)
    filter_upwards [hmp.quasiMeasurePreserving.ae hgauss0] with xv hxv
    have hsq : ‖xv.2‖ ^ 2 ≤ 2 * ‖xv.2 + u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have htri : ‖xv.2‖ ≤ ‖xv.2 + u‖ + ‖u‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (xv.2 + u) u
      nlinarith [sq_nonneg (‖xv.2 + u‖ - ‖u‖), norm_nonneg xv.2, norm_nonneg (xv.2 + u), norm_nonneg u]
    have hexp_le : Real.exp (-β0 * ‖xv.2 + u‖ ^ 2) ≤
        Real.exp (β0 * ‖u‖ ^ 2) * Real.exp (-β0' * ‖xv.2‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [β0']; nlinarith
    calc f0 0 xv ≤ K0 * Real.exp (-β0 * ‖xv.2 + u‖ ^ 2) := hxv
      _ ≤ K0 * (Real.exp (β0 * ‖u‖ ^ 2) * Real.exp (-β0' * ‖xv.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hK0.le
      _ = K0' * Real.exp (-β0' * ‖xv.2‖ ^ 2) := by dsimp [K0']; ring
  -- Step 2: Upgrade `f0` to `p = 12` via `hZ6` + `mild_planar_unique` at `min p 12 > 6`
  obtain ⟨C12, hC12_pos, hC12⟩ := gaussian_weighted_bound (p := 12) (by norm_num) hK0'_pos hβ0'_pos
  have hf0_12 : weightedSupENN1D 12 (f0 0) < ⊤ := by
    have hle : weightedSupENN1D 12 (f0 0) ≤ ENNReal.ofReal C12 := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hgauss0'] with xv hxv
      rw [abs_of_nonneg (hsol0.nonneg 0 le_rfl xv)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact le_trans (mul_le_mul_of_nonneg_left hxv (Real.rpow_nonneg (ang_pos xv.2).le 12)) (hC12 xv.2)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hdat12 : PlanarDatum 12 (f0 0) m0 0 temp :=
    { hp := by norm_num
      meas := hdat0.meas
      nonneg := hdat0.nonneg
      hm0 := hdat0.hm0
      htemp := hdat0.htemp
      finite_norm := hf0_12
      eq_mass := hdat0.eq_mass
      eq_momentum := hdat0.eq_momentum
      eq_energy := hdat0.eq_energy }
  obtain ⟨hH_cons, _⟩ := lem_H hZ4 hsol0 hdat0
  have hH0 : 0 ≤ relEntropy1D (f0 0) (maxwellian m0 0 temp) := (hH_cons 0 le_rfl).2.2.2
  obtain ⟨hexist, _⟩ := hZ6 12 m0 temp (relEntropy1D (f0 0) (maxwellian m0 0 temp)) (by norm_num) hm0 htemp hH0
  obtain ⟨f12, hsol12, hf12_init⟩ := hexist (f0 0) hdat12
  have hmin_gt6 : 6 < min p 12 := lt_min hp (by norm_num)
  have hf0_eq_f12 : ∀ t ≥ 0, f0 t =ᵐ[volume] f12 t :=
    mild_planar_unique hmin_gt6 (hsol0.mono_p (min_le_left p 12)) (hsol12.mono_p (min_le_right p 12))
      (Eventually.of_forall fun xv => by rw [hf12_init])
  -- Step 3: Apply `thm_G_zero_p12` to `f12` and shift back by `-u`
  have hdat12' : PlanarDatum 12 (f12 0) m0 0 temp := by rwa [hf12_init]
  have hgauss12 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f12 0 xv ≤ K0' * Real.exp (-β0' * ‖xv.2‖ ^ 2) := by
    rwa [hf12_init]
  obtain ⟨K1, β1, hK1_pos, hβ1_pos, hβ1_le, hbound12⟩ :=
    thm_G_zero_p12 hZ2 hZ4 hZ5 hZ6 m0 temp K0' β0' hm0 htemp hK0'_pos hβ0'_pos f12 hsol12 hdat12' hgauss12
  refine ⟨K1 * Real.exp (β1 * ‖u‖ ^ 2), β1 / 2, mul_pos hK1_pos (Real.exp_pos _), by positivity,
    by dsimp [β0'] at hβ1_le; linarith, fun t ht => ?_⟩
  have hf0_bd : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f0 t xv ≤ K1 * Real.exp (-β1 * ‖xv.2‖ ^ 2) := by
    filter_upwards [hf0_eq_f12 t ht, hbound12 t ht] with xv heq hle
    rwa [heq]
  have hmp_back : MeasurePreserving (fun xv : Torus1 × Vec3 => (xv.1 + ((-(t * u 0) : ℝ) : Torus1), xv.2 + (-u)))
      (volume : Measure (Torus1 × Vec3)) volume :=
    (measurePreserving_add_right (volume : Measure Torus1) ((-(t * u 0) : ℝ) : Torus1)).prod
      (measurePreserving_add_right (volume : Measure Vec3) (-u))
  filter_upwards [hmp_back.quasiMeasurePreserving.ae hf0_bd] with xv hxv
  have hval : f0 t (xv.1 + ((-(t * u 0) : ℝ) : Torus1), xv.2 + (-u)) = f t xv := by
    dsimp only [f0, galileanShift1D]
    congr 1; ext
    · simp only [add_assoc, ← QuotientAddGroup.mk_add, neg_add_cancel, QuotientAddGroup.mk_zero, add_zero]
    · simp
  rw [hval] at hxv
  have hsq : ‖xv.2‖ ^ 2 ≤ 2 * ‖xv.2 + (-u)‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have htri : ‖xv.2‖ ≤ ‖xv.2 + (-u)‖ + ‖u‖ := by
      simpa [add_assoc, neg_add_cancel, add_zero] using norm_add_le (xv.2 + (-u)) u
    nlinarith [sq_nonneg (‖xv.2 + (-u)‖ - ‖u‖), norm_nonneg xv.2, norm_nonneg (xv.2 + (-u)), norm_nonneg u]
  have hexp_le : Real.exp (-β1 * ‖xv.2 + (-u)‖ ^ 2) ≤
      Real.exp (β1 * ‖u‖ ^ 2) * Real.exp (-(β1 / 2) * ‖xv.2‖ ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc f t xv ≤ K1 * Real.exp (-β1 * ‖xv.2 + (-u)‖ ^ 2) := hxv
    _ ≤ K1 * (Real.exp (β1 * ‖u‖ ^ 2) * Real.exp (-(β1 / 2) * ‖xv.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le hK1_pos.le
    _ = (K1 * Real.exp (β1 * ‖u‖ ^ 2)) * Real.exp (-(β1 / 2) * ‖xv.2‖ ^ 2) := by ring

end BoltzmannRelaxation
