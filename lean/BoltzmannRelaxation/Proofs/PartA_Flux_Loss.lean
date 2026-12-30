-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.PartA_H_K
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# Part A Tools: One-Dimensional Flux Identity (`lem:flux`) and Loss Along Characteristics (`lem:loss`)

Proves:
- `lem_flux` (Lemma 3.3): for a nonnegative mild solution `F` of `∂_t F + w₁ ∂_y F = q` on
  `[0, ∞) × 𝕋 × ℝ³` and any `b ∈ ℝ`, for a.e. `x ∈ 𝕋` and all intervals `I = [t₀, t₁]`,
  `|∫_I ∫ |w₁ - b| F(t, x + bt, w) dw dt - 𝒜| ≤ sup_{t ∈ I} ‖F(t)‖_{L¹} + (1/2) ∫_I ‖q(t)‖_{L¹} dt`.
- `lem_loss` (Lemma 3.4): there exist `T₀ ≥ 1`, `c₀ > 0`, and `C₄ > 0` depending only on
  `p, H₀, m₀, temp` such that along a.e. characteristic `(x, v)`,
  `∫_a^{a+T} ν_f(t, x + t v₁, v) dt ≥ c₀ ⟨v⟩ T` for all `a ≥ 0, T ≥ T₀`, and
  `∫_a^t exp(-∫_s^t ν_f(τ, x + τ v₁, v) dτ) ds ≤ C₄` for all `0 ≤ a ≤ t`.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ### Helper lemmas for `lem_flux` -/

private lemma measurable_coe_torus1 : Measurable (fun r : ℝ => (r : Torus1)) :=
  (QuotientAddGroup.continuous_mk : Continuous (fun r : ℝ => (r : Torus1))).measurable

/-- The 1-periodic sawtooth function `ψ(z) = 1/2 - z` on `[0, 1)`, lifted to `Torus1`. -/
private noncomputable def sawtooth (x : Torus1) : ℝ :=
  1 / 2 - (AddCircle.measurableEquivIco (1 : ℝ) 0 x : ℝ)

private lemma measurable_sawtooth : Measurable sawtooth := by
  unfold sawtooth
  exact measurable_const.sub
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

private lemma abs_sawtooth_le (x : Torus1) : |sawtooth x| ≤ 1 / 2 := by
  unfold sawtooth
  have hmem := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
  have h0 : (0 : ℝ) ≤ (AddCircle.measurableEquivIco (1 : ℝ) 0 x : ℝ) := hmem.1
  have h1 : (AddCircle.measurableEquivIco (1 : ℝ) 0 x : ℝ) < 1 := by
    have := hmem.2; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sawtooth_coe_of_mem_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    sawtooth (r : Torus1) = 1 / 2 - r := by
  unfold sawtooth
  have hr' : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
  change 1 / 2 - ((AddCircle.equivIco (1 : ℝ) 0) (r : Torus1) : ℝ) = 1 / 2 - r
  rw [AddCircle.equivIco_coe_eq hr']

private lemma integral_sawtooth : ∫ x : Torus1, sawtooth x = 0 := by
  have h1 := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 sawtooth
  rw [zero_add] at h1
  rw [← h1]
  have hcongr : ∫ r in (0 : ℝ)..1, sawtooth (r : Torus1) =
      ∫ r in (0 : ℝ)..1, (1 / 2 - r) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with r hr1 hrI
    rw [uIoc_of_le zero_le_one] at hrI
    exact sawtooth_coe_of_mem_Ico ⟨le_of_lt hrI.1, lt_of_le_of_ne hrI.2 hr1⟩
  rw [hcongr]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s - s ^ 2 / 2) (1 / 2 - r) r := by
    intro r _
    have h1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s) (1 / 2) r := by
      simpa using (hasDerivAt_id r).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa using hp.div_const 2
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma fourier_add_torus1 (n : ℤ) (x y : Torus1) :
    AddCircle.fourier (T := (1 : ℝ)) n (x + y) =
      AddCircle.fourier (T := (1 : ℝ)) n x * AddCircle.fourier (T := (1 : ℝ)) n y := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply,
    smul_add, AddCircle.toCircle_add]
  rfl

private lemma fourier_sub_torus1 (n : ℤ) (z u : Torus1) :
    AddCircle.fourier (T := (1 : ℝ)) n (z - u) =
      AddCircle.fourier (T := (1 : ℝ)) n z * AddCircle.fourier (T := (1 : ℝ)) (-n) u := by
  rw [sub_eq_add_neg, fourier_add_torus1]
  congr 1
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]

/-- Fourier convolution of `sawtooth`:
`∫ x : Torus1, fourier n x * sawtooth (z - x) = (1 / (2 π i n)) * fourier n z` for `n ≠ 0`. -/
private lemma integral_fourier_mul_sawtooth_sub {n : ℤ} (hn : n ≠ 0) (z : Torus1) :
    ∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (sawtooth (z - x) : ℂ) =
      (1 / (2 * Real.pi * Complex.I * (n : ℂ))) * AddCircle.fourier (T := (1 : ℝ)) n z := by
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (μ := (volume : Measure Torus1))
    (fun u : Torus1 => AddCircle.fourier (T := (1 : ℝ)) n (z - u) * (sawtooth u : ℂ)) z
  have hrew : (fun x : Torus1 =>
      AddCircle.fourier (T := (1 : ℝ)) n x * (sawtooth (z - x) : ℂ)) =
      (fun x : Torus1 =>
      AddCircle.fourier (T := (1 : ℝ)) n (z - (z - x)) * (sawtooth (z - x) : ℂ)) := by
    ext x; simp
  rw [hrew, hsub]
  simp_rw [fourier_sub_torus1, mul_assoc]
  rw [MeasureTheory.integral_const_mul, mul_comm (AddCircle.fourier (T := (1 : ℝ)) n z)]
  congr 1
  have hpre := AddCircle.intervalIntegral_preimage (1 : ℝ) 0
    (fun u : Torus1 => AddCircle.fourier (T := (1 : ℝ)) (-n) u * (sawtooth u : ℂ))
  rw [zero_add] at hpre
  rw [← hpre]
  let α : ℂ := -(2 * Real.pi * Complex.I * (n : ℂ))
  have hα : α ≠ 0 := by
    dsimp [α]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp [hpi, Complex.I_ne_zero, hnC]
  have hcongr :
      ∫ r in (0 : ℝ)..1,
        AddCircle.fourier (T := (1 : ℝ)) (-n) (r : Torus1) * (sawtooth (r : Torus1) : ℂ) =
      ∫ r in (0 : ℝ)..1, Complex.exp (α * (r : ℂ)) * ((1 / 2 - r : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with r hr1 hrI
    rw [uIoc_of_le zero_le_one] at hrI
    rw [sawtooth_coe_of_mem_Ico ⟨le_of_lt hrI.1, lt_of_le_of_ne hrI.2 hr1⟩,
      AddCircle.fourier_coe_apply]
    congr 1
    dsimp [α]
    push_cast
    ring_nf
  rw [hcongr]
  let G : ℝ → ℂ := fun r =>
    (((1 / 2 - r : ℝ) : ℂ) / α + 1 / α ^ 2) * Complex.exp (α * (r : ℂ))
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (Complex.exp (α * (r : ℂ)) * ((1 / 2 - r : ℝ) : ℂ)) r := by
    intro r _
    have hlin : HasDerivAt (fun s : ℝ => (((1 / 2 - s : ℝ) : ℂ) / α + 1 / α ^ 2))
        (-1 / α) r := by
      have hsub' : HasDerivAt (fun s : ℝ => ((1 / 2 - s : ℝ) : ℂ)) (-1 : ℂ) r := by
        have h1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) - s) (-1 : ℝ) r := by
          simpa using (hasDerivAt_id r).const_sub (1 / 2 : ℝ)
        simpa using h1.ofReal_comp
      simpa using (hsub'.div_const α).add_const (1 / α ^ 2)
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)))
        (Complex.exp (α * (r : ℂ)) * α) r := by
      have harg : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α r := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) r := by
          simpa using (hasDerivAt_id r).ofReal_comp
        simpa using h1.const_mul α
      exact harg.cexp
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [hα]
    ring
  have hcont : Continuous (fun r : ℝ => Complex.exp (α * (r : ℂ)) * ((1 / 2 - r : ℝ) : ℂ)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
    have : α * (1 : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [α]; push_cast; ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have hexp0 : Complex.exp (α * (0 : ℂ)) = 1 := by simp
  dsimp only [G]
  simp only [Complex.ofReal_one, Complex.ofReal_zero]
  rw [hexp1, hexp0, mul_one, mul_one]
  dsimp only [α]
  push_cast
  field_simp [hα]
  ring

/-- Fourier uniqueness in `L¹(Torus1, ℝ)`: if `g ∈ L¹(Torus1)` has `∫ fourier n * g = 0`
for every `n : ℤ`, then `g =ᵐ 0`. -/
private lemma ae_eq_zero_of_forall_integral_fourier_mul_eq_zero
    {g : Torus1 → ℝ} (hg : Integrable g volume)
    (hfourier : ∀ n : ℤ, ∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (g x : ℂ) = 0) :
    g =ᵐ[volume] 0 := by
  let L : C(Torus1, ℂ) → ℂ := fun h => ∫ x : Torus1, h x * (g x : ℂ)
  have hL_int : ∀ h : C(Torus1, ℂ), Integrable (fun x : Torus1 => h x * (g x : ℂ)) volume := by
    intro h
    have hbd : ∀ x : Torus1, ‖h x * (g x : ℂ)‖ ≤ ‖h‖ * ‖g x‖ := by
      intro x
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h x) (norm_nonneg _)
    exact (hg.norm.const_mul ‖h‖).mono'
      (h.continuous.measurable.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
      (Eventually.of_forall hbd)
  have hL_cont : Continuous L := by
    rw [Metric.continuous_iff]
    intro h ε hε
    let M : ℝ := ∫ x : Torus1, ‖g x‖
    have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    refine ⟨ε / (M + 1), by positivity, fun h' hh' => ?_⟩
    rw [dist_eq_norm] at hh' ⊢
    have hsub : L h' - L h = ∫ x : Torus1, (h' - h) x * (g x : ℂ) := by
      dsimp only [L]
      rw [← integral_sub (hL_int h') (hL_int h)]
      congr 1; ext x; simp [sub_mul]
    rw [hsub]
    calc ‖∫ x : Torus1, (h' - h) x * (g x : ℂ)‖
        ≤ ∫ x : Torus1, ‖(h' - h) x * (g x : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Torus1, ‖h' - h‖ * ‖g x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hg.norm.const_mul ‖h' - h‖) (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (h' - h) x) (norm_nonneg _)
      _ = ‖h' - h‖ * M := integral_const_mul _ _
      _ ≤ ‖h' - h‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (M + 1)) * (M + 1) :=
          mul_lt_mul_of_pos_right hh' (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hL_span : (Submodule.span ℂ (range (AddCircle.fourier (T := (1 : ℝ)))) : Set C(Torus1, ℂ)) ⊆
      {f : C(Torus1, ℂ) | L f = 0} := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨n, rfl⟩; exact hfourier n
    · simp [L]
    · intro x y _ _ hx hy
      have : L (x + y) = L x + L y := by
        dsimp only [L]
        simp_rw [FunLike.coe_add, Pi.add_apply, add_mul]
        exact integral_add (hL_int x) (hL_int y)
      show L (x + y) = 0
      rw [this, hx, hy, add_zero]
    · intro c x _ hx
      have : L (c • x) = c * L x := by
        dsimp only [L]
        simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _
      show L (c • x) = 0
      rw [this, hx, mul_zero]
  have hL_all : ∀ h : C(Torus1, ℂ), L h = 0 := by
    intro h
    have hmem : h ∈ (Submodule.span ℂ (range (AddCircle.fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [AddCircle.span_fourier_closure_eq_top]; trivial
    have hclosed : IsClosed {f : C(Torus1, ℂ) | L f = 0} :=
      isClosed_eq hL_cont continuous_const
    exact closure_minimal hL_span hclosed hmem
  have hreal : ∀ φ : C(Torus1, ℝ), ∫ x : Torus1, φ x * g x = 0 := by
    intro φ
    let h : C(Torus1, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have h0 : (∫ x : Torus1, ((φ x * g x : ℝ) : ℂ)) = 0 := by
      simpa [L, h, Complex.ofReal_mul] using hL_all h
    have hφg : Integrable (fun x : Torus1 => φ x * g x) volume := by
      refine (hg.norm.const_mul ‖φ‖).mono'
        (φ.continuous.measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ x) (norm_nonneg _)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hφg
    change (∫ x : Torus1, ((φ x * g x : ℝ) : ℂ)) = ((∫ x : Torus1, φ x * g x : ℝ) : ℂ) at hcomm
    rw [hcomm] at h0
    exact Complex.ofReal_eq_zero.mp h0
  let g0 : Torus1 → ℝ := hg.aestronglyMeasurable.mk g
  have hg0_meas : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgg0 : g =ᵐ[volume] g0 := hg.aestronglyMeasurable.ae_eq_mk
  let s : Torus1 → ℝ := fun x => if 0 ≤ g0 x then 1 else -1
  have hs_meas : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const hg0_meas) measurable_const measurable_const
  have hs_abs : ∀ x, |s x| = 1 := by
    intro x; dsimp only [s]; split_ifs <;> norm_num
  have hs_memLp : MemLp s 1 volume := by
    refine MemLp.of_bound hs_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, hs_abs x]
  have hdense : DenseRange (ContinuousMap.toLp (E := ℝ) 1 (volume : Measure Torus1) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (volume : Measure Torus1) ℝ (by simp)
  have hex : ∀ k : ℕ, ∃ φ : C(Torus1, ℝ),
      ∫⁻ x : Torus1, ENNReal.ofReal |φ x - s x| < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp hdense (hs_memLp.toLp s) ((1 / 2 : ℝ) ^ k) hε
    refine ⟨φ, ?_⟩
    rw [dist_comm, Lp.dist_edist] at hφ
    have hlt : edist (ContinuousMap.toLp 1 (volume : Measure Torus1) ℝ φ) (hs_memLp.toLp s) <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top _ _)).mpr hφ
    have hed : edist (ContinuousMap.toLp 1 (volume : Measure Torus1) ℝ φ) (hs_memLp.toLp s) =
        ∫⁻ x : Torus1, ENNReal.ofReal |φ x - s x| := by
      rw [eDist_eq_eNorm_sub, Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 (volume : Measure Torus1) ℝ φ) (hs_memLp.toLp s),
        φ.coeFn_toLp (p := 1) (volume : Measure Torus1) (𝕜 := ℝ),
        hs_memLp.coeFn_toLp] with x h0 h1 h2
      simp only [h0, Pi.sub_apply, h1, h2, Real.eNorm_eq_ofReal_abs]
    rwa [← hed]
  choose φ hφ using hex
  let ψ : ℕ → C(Torus1, ℝ) := fun k =>
    ⟨fun x => max (-1 : ℝ) (min 1 (φ k x)),
      continuous_const.max (continuous_const.min (φ k).continuous)⟩
  have hψ_bd : ∀ k x, |ψ k x| ≤ 1 := by
    intro k x
    dsimp only [ψ, ContinuousMap.coe_mk]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hψ_lip : ∀ k x, |ψ k x - s x| ≤ |φ k x - s x| := by
    intro k x
    dsimp only [ψ, ContinuousMap.coe_mk, s]
    split_ifs
    · -- `s x = 1`: show `|max (-1) (min 1 y) - 1| ≤ |y - 1|`
      rcases le_total (φ k x) (-1) with h1 | h1
      · have hmin : min 1 (φ k x) = φ k x := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 (φ k x)) = -1 := by rw [hmin, max_eq_left h1]
        rw [hmax, abs_of_nonpos (by norm_num), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (φ k x) 1 with h2 | h2
        · have hmin : min 1 (φ k x) = φ k x := min_eq_right h2
          have hmax : max (-1) (min 1 (φ k x)) = φ k x := by rw [hmin, max_eq_right h1]
          rw [hmax]
        · have hmin : min 1 (φ k x) = 1 := min_eq_left h2
          have hmax : max (-1) (min 1 (φ k x)) = 1 := by rw [hmin, max_eq_right (by norm_num)]
          rw [hmax, sub_self, abs_zero]; exact abs_nonneg _
    · -- `s x = -1`: show `|max (-1) (min 1 y) - (-1)| ≤ |y - (-1)|`
      rcases le_total (φ k x) (-1) with h1 | h1
      · have hmin : min 1 (φ k x) = φ k x := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 (φ k x)) = -1 := by rw [hmin, max_eq_left h1]
        rw [hmax, sub_self, abs_zero]; exact abs_nonneg _
      · rcases le_total (φ k x) 1 with h2 | h2
        · have hmin : min 1 (φ k x) = φ k x := min_eq_right h2
          have hmax : max (-1) (min 1 (φ k x)) = φ k x := by rw [hmin, max_eq_right h1]
          rw [hmax]
        · have hmin : min 1 (φ k x) = 1 := min_eq_left h2
          have hmax : max (-1) (min 1 (φ k x)) = 1 := by rw [hmin, max_eq_right (by norm_num)]
          rw [hmax, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith
  have hterm_meas : ∀ k : ℕ, Measurable (fun x : Torus1 => ENNReal.ofReal |ψ k x - s x|) := fun k =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((ψ k).continuous.measurable.sub hs_meas))
  have hsum_fin : (∫⁻ x : Torus1, ∑' k : ℕ, ENNReal.ofReal |ψ k x - s x|) < ⊤ := by
    rw [lintegral_tsum (fun k => (hterm_meas k).aemeasurable)]
    have hle : (∑' k : ℕ, ∫⁻ x : Torus1, ENNReal.ofReal |ψ k x - s x|) ≤
        ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      tsum_le_tsum fun k => le_trans
        (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hψ_lip k x)) (le_of_lt (hφ k))
    refine lt_of_le_of_lt hle ?_
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  have hae_lim : ∀ᵐ x : Torus1 ∂volume, Tendsto (fun k => ψ k x) atTop (nhds (s x)) := by
    have htsum_meas : Measurable (fun x : Torus1 => ∑' k : ℕ, ENNReal.ofReal |ψ k x - s x|) := by
      have hrew : (fun x : Torus1 => ∑' k : ℕ, ENNReal.ofReal |ψ k x - s x|) =
          fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal |ψ k x - s x| := by
        ext x; exact ENNReal.tsum_eq_iSup_nat
      rw [hrew]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => hterm_meas k
    have hfin_ae := ae_lt_top htsum_meas (ne_of_lt hsum_fin)
    filter_upwards [hfin_ae] with x hx
    have h0 : Tendsto (fun k => ENNReal.ofReal |ψ k x - s x|) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt hx)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem := (ENNReal.tendsto_atTop_zero.mp h0) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    rcases hmem with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hle' : |ψ k x - s x| ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hN k hk)
    linarith
  have hlim : Tendsto (fun k => ∫ x : Torus1, ψ k x * g x) atTop (nhds (∫ x : Torus1, s x * g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun k => (ψ k).continuous.measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      hg.norm ?_ ?_
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs]
      calc |ψ k x| * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right (hψ_bd k x) (norm_nonneg _)
        _ = ‖g x‖ := one_mul _
    · filter_upwards [hae_lim] with x hx
      exact hx.mul tendsto_const_nhds
  have hconst0 : (fun k => ∫ x : Torus1, ψ k x * g x) = fun _ => (0 : ℝ) := by
    ext k; exact hreal (ψ k)
  rw [hconst0] at hlim
  have hs_int0 : ∫ x : Torus1, s x * g x = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have habs_int0 : ∫ x : Torus1, |g x| = 0 := by
    rw [← hs_int0]
    refine integral_congr_ae ?_
    filter_upwards [hgg0] with x hx
    rw [hx]
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have habs_ae : (fun x : Torus1 => |g x|) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg (g x))
      hg.abs).mp habs_int0
  filter_upwards [habs_ae] with x hx
  exact abs_eq_zero.mp hx

/-- Integration by parts for a `C¹` complex function `u` and an AC function `v(t) = v(t0) + ∫_{t0}^t q`
on `[t0, t1]`, proved via Fubini on the triangle `t0 ≤ s ≤ t ≤ t1`. -/
private lemma ibp_c1_ac
    {t0 t1 : ℝ} (ht01 : t0 ≤ t1)
    {u u' : ℝ → ℂ} {v q : ℝ → ℂ}
    (hu : ∀ t ∈ Icc t0 t1, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Icc t0 t1))
    (hq_int : IntervalIntegrable q volume t0 t1)
    (hv : ∀ t ∈ Icc t0 t1, v t = v t0 + ∫ s in t0..t, q s) :
    u t1 * v t1 - u t0 * v t0 =
      (∫ t in t0..t1, u' t * v t) + (∫ t in t0..t1, u t * q t) := by
  have hu'_int : ∀ a b, a ∈ Icc t0 t1 → b ∈ Icc t0 t1 → IntervalIntegrable u' volume a b := by
    intro a b ha hb
    exact (hu'_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu_ftc : ∀ a b, a ∈ Icc t0 t1 → b ∈ Icc t0 t1 → ∫ t in a..b, u' t = u b - u a := by
    intro a b ha hb
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hu t (uIcc_subset_Icc ha hb ht)) (hu'_int a b ha hb)
  have hu_cont : ContinuousOn u (Icc t0 t1) := fun t ht =>
    (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
  have hq_Ioc : IntegrableOn q (Ioc t0 t1) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht01).mp hq_int
  let F : ℝ → ℝ → ℂ := fun t s => if s ≤ t then u' t * q s else 0
  let μI : Measure ℝ := volume.restrict (Ioc t0 t1)
  have hF_int : Integrable (Function.uncurry F) (μI.prod μI) := by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => u' p.1 * q p.2) (μI.prod μI) :=
      ((hu'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.comp_fst).mul
        (hq_Ioc.aestronglyMeasurable.comp_snd)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μI.prod μI) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hEq : Function.uncurry F = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => u' p.1 * q p.2) := by
        ext p; simp [Function.uncurry, F, Set.indicator]
      rw [hEq]
      exact hprod_meas.indicator hset
    have hdom : Integrable (fun p : ℝ × ℝ => max M' 0 * ‖q p.2‖) (μI.prod μI) :=
      (integrable_const (max M' 0)).mul_prod hq_Ioc.norm
    refine hdom.mono' hF_meas ?_
    have hμ : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ Ioc t0 t1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μI)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hμ] with p hp1
    dsimp only [Function.uncurry, F]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM' p.1 (Ioc_subset_Icc_self hp1)).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hfub := MeasureTheory.integral_integral_swap hF_int
  have hL : (∫ t : ℝ, ∫ s : ℝ, F t s ∂μI ∂μI) =
      ∫ t in t0..t1, u' t * ∫ s in t0..t, q s := by
    rw [intervalIntegral.integral_of_le ht01]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hinner : (∫ s : ℝ, F t s ∂μI) = ∫ s in Ioc t0 t, u' t * q s := by
      have hset : Ioc t0 t = Iic t ∩ Ioc t0 t1 := by
        ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩, fun ⟨h2, h1, _⟩ => ⟨h1, h2⟩⟩
      rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Iic]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp [F, Set.indicator, mem_Iic]
    rw [hinner, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt ht.1)]
  have hR : (∫ s : ℝ, ∫ t : ℝ, F t s ∂μI ∂μI) =
      u t1 * (∫ s in t0..t1, q s) - ∫ s in t0..t1, u s * q s := by
    have hinner : ∀ s ∈ Ioc t0 t1, (∫ t : ℝ, F t s ∂μI) = (u t1 - u s) * q s := by
      intro s hs
      have hEq : (∫ t : ℝ, F t s ∂μI) = ∫ t in Ioc s t1, u' t * q s := by
        have h1 : (∫ t : ℝ, F t s ∂μI) = ∫ t in Ici s, u' t * q s ∂μI := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ici]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp [F, Set.indicator, mem_Ici]
        rw [h1, Measure.restrict_restrict measurableSet_Ici]
        have hdiff : Ici s ∩ Ioc t0 t1 =ᵐ[volume] Ioc s t1 := by
          have hsub : Ioc s t1 ⊆ Ici s ∩ Ioc t0 t1 := fun t ⟨h1, h2⟩ =>
            ⟨le_of_lt h1, lt_trans hs.1 h1, h2⟩
          have hsub' : Ici s ∩ Ioc t0 t1 ⊆ Ioc s t1 ∪ {s} := fun t ⟨h1, _, h2⟩ => by
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, h2⟩
          exact MeasureTheory.ae_eq_set.mpr ⟨
            measure_mono_null (fun t ht => by
              rcases hsub' ht.1 with h | h
              · exact absurd h ht.2
              · exact h) Real.volume_singleton,
            measure_mono_null (fun t ht => absurd (hsub ht.1) ht.2) measure_empty⟩
        rw [Measure.restrict_congr_set hdiff]
      rw [hEq, MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hs.2,
        hu_ftc s t1 (Ioc_subset_Icc_self hs) (right_mem_Icc.mpr ht01)]
    have hR1 : (∫ s : ℝ, ∫ t : ℝ, F t s ∂μI ∂μI) =
        ∫ s in Ioc t0 t1, (u t1 - u s) * q s :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner
    rw [hR1]
    have huq_int : IntegrableOn (fun s => u s * q s) (Ioc t0 t1) volume := by
      obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
      refine (hq_Ioc.norm.const_mul (max Mu 0)).mono'
        (((hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
          hq_Ioc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hMu s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _)
    have hsplit : (fun s => (u t1 - u s) * q s) =
        fun s => u t1 * q s - u s * q s := by ext s; ring
    rw [hsplit, MeasureTheory.integral_sub (hq_Ioc.const_mul (u t1)) huq_int,
      MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le ht01, ← intervalIntegral.integral_of_le ht01]
  have hdouble : (∫ t in t0..t1, u' t * ∫ s in t0..t, q s) =
      u t1 * (∫ s in t0..t1, q s) - ∫ s in t0..t1, u s * q s := by
    rw [← hL, hfub, hR]
  have hv_expand : (∫ t in t0..t1, u' t * v t) =
      (∫ t in t0..t1, u' t * v t0) + ∫ t in t0..t1, u' t * ∫ s in t0..t, q s := by
    have hcongr : ∫ t in t0..t1, u' t * v t =
        ∫ t in t0..t1, (u' t * v t0 + u' t * ∫ s in t0..t, q s) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ht01] at ht
      rw [hv t ht, mul_add]
    rw [hcongr]
    have h1 : IntervalIntegrable (fun t => u' t * v t0) volume t0 t1 :=
      (hu'_int t0 t1 (left_mem_Icc.mpr ht01) (right_mem_Icc.mpr ht01)).mul_const _
    have h2 : IntervalIntegrable (fun t => u' t * ∫ s in t0..t, q s) volume t0 t1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht01]
      have hint_fst := hF_int.integral_prod_left
      refine hint_fst.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      have hset : Ioc t0 t = Iic t ∩ Ioc t0 t1 := by
        ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.2⟩, fun ⟨h2, h1, _⟩ => ⟨h1, h2⟩⟩
      have : (∫ s : ℝ, F t s ∂μI) = ∫ s in Ioc t0 t, u' t * q s := by
        rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
          ← MeasureTheory.integral_indicator measurableSet_Iic]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp [F, Set.indicator, mem_Iic]
      change (∫ s : ℝ, F t s ∂μI) = u' t * ∫ s in t0..t, q s
      rw [this, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt ht.1)]
    exact intervalIntegral.integral_add h1 h2
  rw [hv_expand, intervalIntegral.integral_mul_const,
    hu_ftc t0 t1 (left_mem_Icc.mpr ht01) (right_mem_Icc.mpr ht01), hdouble,
    hv t1 (right_mem_Icc.mpr ht01)]
  ring

private noncomputable def sgnR (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

private lemma measurable_sgnR : Measurable sgnR :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

private lemma abs_sgnR (r : ℝ) : |sgnR r| = 1 := by
  unfold sgnR; split_ifs <;> norm_num

private lemma sgnR_mul_self (r : ℝ) : sgnR r * r = |r| := by
  unfold sgnR
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma integral_fourier_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x = 0 := by
  have hpre := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (AddCircle.fourier (T := (1 : ℝ)) n)
  rw [zero_add] at hpre
  rw [← hpre]
  let α : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
  have hα : α ≠ 0 := by
    dsimp [α]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp [hpi, Complex.I_ne_zero, hnC]
  have hcongr : (fun r : ℝ => AddCircle.fourier (T := (1 : ℝ)) n (r : Torus1)) =
      fun r : ℝ => Complex.exp (α * (r : ℂ)) := by
    ext r
    rw [AddCircle.fourier_coe_apply]
    dsimp [α]; congr 1; ring
  rw [hcongr]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)) / α) (Complex.exp (α * (r : ℂ))) r := by
    intro r _
    have harg : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α r := by
      simpa using ((hasDerivAt_id r).ofReal_comp).const_mul α
    convert harg.cexp.div_const α using 1
    field_simp [hα]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ => Complex.exp (α * (r : ℂ))).intervalIntegrable 0 1)]
  have hexp1 : Complex.exp (α * (1 : ℂ)) = 1 := by
    have : α * (1 : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [α]; ring
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I n
  change Complex.exp (α * (1 : ℂ)) / α - Complex.exp (α * (0 : ℂ)) / α = 0
  rw [hexp1, mul_zero, Complex.exp_zero, sub_self]

private lemma hasDerivAt_fourier_shift {n : ℤ} (hn : n ≠ 0) (y : Torus1) (a t : ℝ) :
    HasDerivAt
      (fun s : ℝ => (1 / (2 * Real.pi * Complex.I * (n : ℂ))) *
        AddCircle.fourier (T := (1 : ℝ)) n (y + ((a * s : ℝ) : Torus1)))
      ((a : ℂ) * AddCircle.fourier (T := (1 : ℝ)) n (y + ((a * t : ℝ) : Torus1))) t := by
  let α : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
  have hα : α ≠ 0 := by
    dsimp [α]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp [hpi, Complex.I_ne_zero, hnC]
  have hrew : (fun s : ℝ => (1 / α) *
      AddCircle.fourier (T := (1 : ℝ)) n (y + ((a * s : ℝ) : Torus1))) =
      fun s : ℝ => ((1 / α) * AddCircle.fourier (T := (1 : ℝ)) n y) *
        Complex.exp ((α * (a : ℂ)) * (s : ℂ)) := by
    ext s
    rw [fourier_add_torus1, AddCircle.fourier_coe_apply, ← mul_assoc]
    congr 1
    exact congrArg Complex.exp (by dsimp [α]; simp only [div_one]; push_cast; ring)
  rw [hrew]
  have harg : HasDerivAt (fun s : ℝ => (α * (a : ℂ)) * (s : ℂ)) (α * (a : ℂ)) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (α * (a : ℂ))
  have hd := harg.cexp.const_mul ((1 / α) * AddCircle.fourier (T := (1 : ℝ)) n y)
  convert hd using 1
  rw [fourier_add_torus1, AddCircle.fourier_coe_apply]
  have hexp : Complex.exp (α * (a : ℂ) * (t : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ↑n * ↑(a * t) / ↑(1 : ℝ)) := by
    dsimp [α]; congr 1; push_cast; ring
  rw [hexp]
  field_simp [hα]

/-! ### Measure-preserving equivalences for `lem_flux` -/

private noncomputable def reassocEquiv :
    Torus1 × (ℝ × Vec3) ≃ᵐ ℝ × (Torus1 × Vec3) :=
  (MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.prodAssoc).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm))

private lemma reassocEquiv_apply (p : Torus1 × (ℝ × Vec3)) :
    reassocEquiv p = (p.2.1, (p.1, p.2.2)) := rfl

private lemma reassocEquiv_mp (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving reassocEquiv
      ((volume : Measure Torus1).prod (μ.prod (volume : Measure Vec3)))
      (μ.prod (volume : Measure (Torus1 × Vec3))) := by
  refine ⟨reassocEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply reassocEquiv.measurable (hs.prod hu),
    Measure.prod_apply (reassocEquiv.measurable (hs.prod hu))]
  have hinner : ∀ x : Torus1,
      (μ.prod (volume : Measure Vec3)) (Prod.mk x ⁻¹' (reassocEquiv ⁻¹' (s ×ˢ u))) =
        μ s * (volume : Measure Vec3) (Prod.mk x ⁻¹' u) := by
    intro x
    have hset : Prod.mk x ⁻¹' (reassocEquiv ⁻¹' (s ×ˢ u)) = s ×ˢ (Prod.mk x ⁻¹' u) := by
      ext ⟨t, w⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hu)]
  congr 1
  rw [Measure.volume_eq_prod, Measure.prod_apply hu]

private noncomputable def shiftBSliceEquiv (b t : ℝ) : Torus1 × Vec3 ≃ᵐ Torus1 × Vec3 :=
  (MeasurableEquiv.addRight ((b * t : ℝ) : Torus1)).prodCongr (MeasurableEquiv.refl Vec3)

private lemma shiftBSliceEquiv_apply (b t : ℝ) (xw : Torus1 × Vec3) :
    shiftBSliceEquiv b t xw = (xw.1 + ((b * t : ℝ) : Torus1), xw.2) := rfl

private lemma shiftBSliceEquiv_mp (b t : ℝ) :
    MeasurePreserving (shiftBSliceEquiv b t) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right (volume : Measure Torus1) ((b * t : ℝ) : Torus1)).prod
    (MeasurePreserving.id volume)

private noncomputable def shiftBTimeEquiv (b : ℝ) :
    ℝ × (Torus1 × Vec3) ≃ᵐ ℝ × (Torus1 × Vec3) where
  toFun p := (p.1, (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2))
  invFun p := (p.1, (p.2.1 - ((b * p.1 : ℝ) : Torus1), p.2.2))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add
        (measurable_coe_torus1.comp (measurable_const.mul measurable_fst))).prodMk
        (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).sub
        (measurable_coe_torus1.comp (measurable_const.mul measurable_fst))).prodMk
        (measurable_snd.comp measurable_snd))

private lemma shiftBTimeEquiv_mp (b : ℝ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (shiftBTimeEquiv b) (μ.prod volume) (μ.prod volume) := by
  refine ⟨(shiftBTimeEquiv b).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shiftBTimeEquiv b).measurable hs, Measure.prod_apply hs,
    Measure.prod_apply ((shiftBTimeEquiv b).measurable hs)]
  refine lintegral_congr fun t => ?_
  have hsec : MeasurableSet (Prod.mk t ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hpre := (shiftBSliceEquiv_mp b t).measure_preimage hsec.nullMeasurableSet
  exact hpre

private noncomputable def shift1DTimeEquiv :
    ℝ × (Torus1 × Vec3) ≃ᵐ ℝ × (Torus1 × Vec3) where
  toFun p := (p.1, shift1D p.1 p.2)
  invFun p := (p.1, shift1D (-p.1) p.2)
  left_inv p := by
    ext
    · rfl
    · dsimp only [shift1D]; rw [add_assoc, ← QuotientAddGroup.mk_add]; ring_nf; simp
    · rfl
  right_inv p := by
    ext
    · rfl
    · dsimp only [shift1D]; rw [add_assoc, ← QuotientAddGroup.mk_add]; ring_nf; simp
    · rfl
  measurable_toFun :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add
        (measurable_coe_torus1.comp
          (measurable_fst.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable.comp
              (measurable_snd.comp measurable_snd))))).prodMk
        (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add
        (measurable_coe_torus1.comp
          (measurable_fst.neg.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable.comp
              (measurable_snd.comp measurable_snd))))).prodMk
        (measurable_snd.comp measurable_snd))

private lemma torus1_coe_sub (r s : ℝ) :
    ((r - s : ℝ) : Torus1) = (r : Torus1) - (s : Torus1) :=
  map_sub (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) r s

private lemma shift1DTimeEquiv_mp (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving shift1DTimeEquiv (μ.prod volume) (μ.prod volume) := by
  refine ⟨shift1DTimeEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shift1DTimeEquiv.measurable hs, Measure.prod_apply hs,
    Measure.prod_apply (shift1DTimeEquiv.measurable hs)]
  refine lintegral_congr fun t => ?_
  have hsec : MeasurableSet (Prod.mk t ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hpre_eq : Prod.mk t ⁻¹' (shift1DTimeEquiv ⁻¹' s) = shift1D t ⁻¹' (Prod.mk t ⁻¹' s) := rfl
  rw [hpre_eq]
  exact (shift1D_measurePreserving t).measure_preimage hsec.nullMeasurableSet

private lemma vel_sub_le_mul_ang (b : ℝ) (w : Vec3) : |w 0 - b| ≤ (1 + |b|) * ang w := by
  have hw0 : |w 0| ≤ ‖w‖ := by
    have hsq := norm_sq_vec3 w
    have : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, hsq]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    nlinarith [abs_nonneg (w 0), norm_nonneg w]
  have hnw : ‖w‖ ≤ ang w := by
    have hsq := ang_sq w
    have hang_nn : 0 ≤ ang w := le_of_lt (angR_pos ‖w‖)
    nlinarith [norm_nonneg w]
  have h1 : 1 ≤ ang w := one_le_angR ‖w‖
  calc |w 0 - b| ≤ |w 0| + |b| := abs_sub _ _
    _ ≤ ‖w‖ + |b| := by linarith
    _ ≤ ang w + |b| * ang w := by nlinarith [abs_nonneg b]
    _ = (1 + |b|) * ang w := by ring

private lemma complex_ofReal_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    ((∫ a, f a ∂μ : ℝ) : ℂ) = ∫ a, (f a : ℂ) ∂μ :=
  (Complex.ofRealCLM.integral_comp_comm hf).symm

set_option maxHeartbeats 400000 in
/-- Fixed-interval version of Lemma 3.3 (`lem_flux`): for fixed `0 ≤ t0 ≤ t1`, the flux identity
holds for a.e. `x ∈ Torus1`. -/
private lemma lem_flux_fixed
    (F q : ℝ → Torus1 × Vec3 → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hq_meas : Measurable (Function.uncurry q))
    (hF_nonneg : ∀ t ≥ 0, ∀ yw, 0 ≤ F t yw)
    (hF_mom : ∃ M : ℝ, ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F t yw) ∧
      (∫ yw : Torus1 × Vec3, ang yw.2 * F t yw) ≤ M)
    (hq_int : ∀ T ≥ 0, IntegrableOn (Function.uncurry q) (Icc (0 : ℝ) T ×ˢ univ) volume)
    (hmild : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => q s (shift1D s yw)) volume 0 t ∧
      F t (shift1D t yw) = F 0 yw + ∫ s in (0 : ℝ)..t, q s (shift1D s yw))
    (b : ℝ) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (ht01 : t0 ≤ t1) :
    ∀ᵐ x : Torus1 ∂volume,
      let flux := ∫ t in Icc t0 t1, ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)
      let avg := ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw
      |flux - avg| ≤
        (sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1)) +
        (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
  obtain ⟨M, hM⟩ := hF_mom
  have ht1 : 0 ≤ t1 := le_trans ht0 ht01
  have hF_meas_t : ∀ t : ℝ, Measurable (F t) := fun t =>
    hF_meas.comp (measurable_const.prodMk measurable_id)
  have hF_int : ∀ t ≥ 0, Integrable (F t) volume := by
    intro t ht
    refine (hM t ht).1.mono' (hF_meas_t t).aestronglyMeasurable (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (hF_nonneg t ht yw)]
    have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
    nlinarith [hF_nonneg t ht yw]
  have hF_int_le : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, F t yw ≤ M := by
    intro t ht
    refine le_trans (integral_mono (hF_int t ht) (hM t ht).1 fun yw => ?_) (hM t ht).2
    have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
    nlinarith [hF_nonneg t ht yw]
  have hvelF_int_t : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - b| * F t yw) volume := by
    intro t ht
    refine ((hM t ht).1.const_mul (1 + |b|)).mono'
      (((by fun_prop : Measurable fun yw : Torus1 × Vec3 => |yw.2 0 - b|).mul
        (hF_meas_t t)).aestronglyMeasurable) (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nonneg t ht yw))]
    have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang b yw.2) (hF_nonneg t ht yw)
    linarith [mul_assoc (1 + |b|) (ang yw.2) (F t yw)]
  have hvelF_int_le : ∀ t ≥ 0,
      ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw ≤ (1 + |b|) * M := by
    intro t ht
    have hle : ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw ≤
        ∫ yw : Torus1 × Vec3, (1 + |b|) * (ang yw.2 * F t yw) := by
      refine integral_mono (hvelF_int_t t ht) ((hM t ht).1.const_mul (1 + |b|)) fun yw => ?_
      have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang b yw.2) (hF_nonneg t ht yw)
      linarith [mul_assoc (1 + |b|) (ang yw.2) (F t yw)]
    rw [integral_const_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left (hM t ht).2 (by positivity))
  let μI : Measure ℝ := volume.restrict (Icc t0 t1)
  have hμI_univ : μI univ = ENNReal.ofReal (t1 - t0) := by
    simp [μI, Real.volume_Icc]
  -- Joint integrability of `(t, yw) ↦ |yw.2 0 - b| * F t yw` on `μI.prod volume`
  have hvelF_joint : Integrable (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 p.2)
      (μI.prod volume) := by
    have hm : Measurable (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 p.2) :=
      ((by fun_prop : Measurable fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b|).mul hF_meas)
    have hfin : (∫⁻ p : ℝ × (Torus1 × Vec3),
        ENNReal.ofReal ‖|p.2.2 0 - b| * F p.1 p.2‖ ∂(μI.prod volume)) < ⊤ := by
      rw [MeasureTheory.lintegral_prod (fun p : ℝ × (Torus1 × Vec3) =>
          ENNReal.ofReal ‖|p.2.2 0 - b| * F p.1 p.2‖)
        (ENNReal.measurable_ofReal.comp hm.norm).aemeasurable]
      have hbd : ∀ t ∈ Icc t0 t1,
          (∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal ‖|yw.2 0 - b| * F t yw‖) ≤
            ENNReal.ofReal ((1 + |b|) * M) := by
        intro t ht
        have ht' : 0 ≤ t := le_trans ht0 ht.1
        have hrew : (fun yw : Torus1 × Vec3 => ENNReal.ofReal ‖|yw.2 0 - b| * F t yw‖) =
            fun yw => ENNReal.ofReal (|yw.2 0 - b| * F t yw) := by
          ext yw; rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nonneg t ht' yw))]
        rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (hvelF_int_t t ht')
          (Eventually.of_forall fun yw => mul_nonneg (abs_nonneg _) (hF_nonneg t ht' yw))]
        exact ENNReal.ofReal_le_ofReal (hvelF_int_le t ht')
      calc (∫⁻ t : ℝ, ∫⁻ yw : Torus1 × Vec3,
              ENNReal.ofReal ‖|yw.2 0 - b| * F t yw‖ ∂volume ∂μI)
          ≤ ∫⁻ _ : ℝ, ENNReal.ofReal ((1 + |b|) * M) ∂μI := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact hbd t ht
        _ = ENNReal.ofReal ((1 + |b|) * M) * μI univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [hμI_univ]; exact ENNReal.ofReal_lt_top)
    exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hfin⟩
  -- Joint integrability of `q` on `μI.prod volume`
  have hq_joint : Integrable (Function.uncurry q) (μI.prod volume) := by
    have hsub : Icc t0 t1 ×ˢ (univ : Set (Torus1 × Vec3)) ⊆ Icc (0 : ℝ) t1 ×ˢ univ :=
      prod_mono (Icc_subset_Icc_left ht0) Subset.rfl
    have h := (hq_int t1 ht1).mono_set hsub
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  let flux : Torus1 → ℝ := fun x =>
    ∫ t in Icc t0 t1, ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)
  let avg : ℝ := ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw
  let Phi : ℝ → Torus1 → ℝ := fun t x =>
    ∫ yw : Torus1 × Vec3, sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * F t yw
  let Rem : Torus1 → ℝ := fun x =>
    ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3,
      sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * q t yw
  let diff : Torus1 → ℝ := fun x => flux x - avg - (Phi t1 x - Phi t0 x - Rem x)
  -- Measure-preserving shifted joint integrability
  have hvelF_shift_joint : Integrable
      (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2))
      (μI.prod volume) :=
    ((shiftBTimeEquiv_mp b μI).integrable_comp_emb (shiftBTimeEquiv b).measurableEmbedding).mpr hvelF_joint
  have hjoint2 : Integrable
      (fun p : Torus1 × (ℝ × Vec3) =>
        |p.2.2 0 - b| * F p.2.1 (p.1 + ((b * p.2.1 : ℝ) : Torus1), p.2.2))
      ((volume : Measure Torus1).prod (μI.prod (volume : Measure Vec3))) :=
    ((reassocEquiv_mp μI).integrable_comp_emb reassocEquiv.measurableEmbedding).mpr hvelF_shift_joint
  have hflux_ae_eq : (fun x : Torus1 => ∫ tw : ℝ × Vec3,
      |tw.2 0 - b| * F tw.1 (x + ((b * tw.1 : ℝ) : Torus1), tw.2) ∂(μI.prod volume)) =ᵐ[volume] flux := by
    filter_upwards [hjoint2.prod_right_ae] with x hx
    exact MeasureTheory.integral_prod _ hx
  have hflux_int : Integrable flux volume :=
    hjoint2.integral_prod_left.congr hflux_ae_eq
  have hPhi_joint : ∀ t ≥ 0, Integrable
      (fun p : Torus1 × (Torus1 × Vec3) =>
        sawtooth (p.2.1 - p.1 - ((b * t : ℝ) : Torus1)) * sgnR (p.2.2 0 - b) * F t p.2)
      ((volume : Measure Torus1).prod (volume : Measure (Torus1 × Vec3))) := by
    intro t ht
    have hm : Measurable (fun p : Torus1 × (Torus1 × Vec3) =>
        sawtooth (p.2.1 - p.1 - ((b * t : ℝ) : Torus1)) * sgnR (p.2.2 0 - b) * F t p.2) := by
      have h1 : Measurable (fun p : Torus1 × (Torus1 × Vec3) =>
          sawtooth (p.2.1 - p.1 - ((b * t : ℝ) : Torus1))) :=
        measurable_sawtooth.comp ((measurable_fst.comp measurable_snd).sub measurable_fst |>.sub measurable_const)
      have h2 : Measurable (fun p : Torus1 × (Torus1 × Vec3) => sgnR (p.2.2 0 - b)) :=
        measurable_sgnR.comp (by fun_prop)
      exact (h1.mul h2).mul ((hF_meas_t t).comp measurable_snd)
    have hdom : Integrable (fun p : Torus1 × (Torus1 × Vec3) => (1 / 2 : ℝ) * F t p.2)
        ((volume : Measure Torus1).prod (volume : Measure (Torus1 × Vec3))) :=
      (integrable_const (1 / 2 : ℝ)).mul_prod (hF_int t ht)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sgnR, mul_one, abs_of_nonneg (hF_nonneg t ht p.2)]
    exact mul_le_mul_of_nonneg_right (abs_sawtooth_le _) (hF_nonneg t ht p.2)
  have hPhi_int : ∀ t ≥ 0, Integrable (Phi t) volume := fun t ht =>
    (hPhi_joint t ht).integral_prod_left
  have hRem_joint : Integrable
      (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) =>
        sawtooth (p.2.2.1 - p.1 - ((b * p.2.1 : ℝ) : Torus1)) * sgnR (p.2.2.2 0 - b) * q p.2.1 p.2.2)
      ((volume : Measure Torus1).prod (μI.prod volume)) := by
    have hm : Measurable (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) =>
        sawtooth (p.2.2.1 - p.1 - ((b * p.2.1 : ℝ) : Torus1)) * sgnR (p.2.2.2 0 - b) * q p.2.1 p.2.2) := by
      have harg : Measurable (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) =>
          p.2.2.1 - p.1 - ((b * p.2.1 : ℝ) : Torus1)) :=
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub measurable_fst).sub
          (measurable_coe_torus1.comp (measurable_const.mul (measurable_fst.comp measurable_snd)))
      have h2 : Measurable (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) => sgnR (p.2.2.2 0 - b)) :=
        measurable_sgnR.comp (by fun_prop)
      exact ((measurable_sawtooth.comp harg).mul h2).mul (hq_meas.comp measurable_snd)
    have hdom : Integrable (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) => (1 / 2 : ℝ) * ‖q p.2.1 p.2.2‖)
        ((volume : Measure Torus1).prod (μI.prod volume)) :=
      (integrable_const (1 / 2 : ℝ)).mul_prod hq_joint.norm
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sgnR, mul_one, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sawtooth_le _) (abs_nonneg _)
  have hRem_ae_eq : (fun x : Torus1 => ∫ tyw : ℝ × (Torus1 × Vec3),
      sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1)) * sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2
      ∂(μI.prod volume)) =ᵐ[volume] Rem := by
    filter_upwards [hRem_joint.prod_right_ae] with x hx
    exact MeasureTheory.integral_prod _ hx
  have hRem_int : Integrable Rem volume :=
    hRem_joint.integral_prod_left.congr hRem_ae_eq
  have hdiff_int : Integrable diff volume :=
    (hflux_int.sub (integrable_const avg)).sub (((hPhi_int t1 ht1).sub (hPhi_int t0 ht0)).sub hRem_int)
  have hmul_fourier_int : ∀ (n : ℤ) (g : Torus1 → ℝ), Integrable g volume →
      Integrable (fun x : Torus1 => AddCircle.fourier (T := (1 : ℝ)) n x * (g x : ℂ)) volume := by
    intro n g hg
    refine hg.norm.mono'
      ((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
  -- Prove all Fourier coefficients of `diff` vanish!
  have hfourier_zero : ∀ n : ℤ,
      ∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (diff x : ℂ) = 0 := by
    intro n
    have hsplit : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (diff x : ℂ)) =
        (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (flux x : ℂ)) -
        (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (avg : ℂ)) -
        ((∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t1 x : ℂ)) -
         (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t0 x : ℂ)) -
         (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Rem x : ℂ))) := by
      have h1 := hmul_fourier_int n flux hflux_int
      have h2 := hmul_fourier_int n (fun _ => avg) (integrable_const avg)
      have h3 := hmul_fourier_int n (Phi t1) (hPhi_int t1 ht1)
      have h4 := hmul_fourier_int n (Phi t0) (hPhi_int t0 ht0)
      have h5 := hmul_fourier_int n Rem hRem_int
      have heq : (fun x : Torus1 => AddCircle.fourier (T := (1 : ℝ)) n x * (diff x : ℂ)) =
          fun x =>
            (AddCircle.fourier (T := (1 : ℝ)) n x * (flux x : ℂ) -
             AddCircle.fourier (T := (1 : ℝ)) n x * (avg : ℂ)) -
            ((AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t1 x : ℂ) -
              AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t0 x : ℂ)) -
             AddCircle.fourier (T := (1 : ℝ)) n x * (Rem x : ℂ)) := by
        ext x; dsimp only [diff]; push_cast; ring
      have h12 : Integrable (fun x : Torus1 =>
          AddCircle.fourier (T := (1 : ℝ)) n x * (flux x : ℂ) -
          AddCircle.fourier (T := (1 : ℝ)) n x * (avg : ℂ)) volume := h1.sub h2
      have h34 : Integrable (fun x : Torus1 =>
          AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t1 x : ℂ) -
          AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t0 x : ℂ)) volume := h3.sub h4
      have h345 : Integrable (fun x : Torus1 =>
          (AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t1 x : ℂ) -
           AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t0 x : ℂ)) -
          AddCircle.fourier (T := (1 : ℝ)) n x * (Rem x : ℂ)) volume := h34.sub h5
      rw [heq, integral_sub h12 h345, integral_sub h1 h2, integral_sub h34 h5, integral_sub h3 h4]
    rw [hsplit]
    by_cases hn : n = 0
    · subst hn
      simp only [AddCircle.fourier_zero, one_mul]
      rw [← complex_ofReal_integral_eq hflux_int,
        ← complex_ofReal_integral_eq (integrable_const avg),
        ← complex_ofReal_integral_eq (hPhi_int t1 ht1),
        ← complex_ofReal_integral_eq (hPhi_int t0 ht0),
        ← complex_ofReal_integral_eq hRem_int]
      have hflux0 : ∫ x : Torus1, flux x = avg := by
        rw [← integral_congr_ae hflux_ae_eq, ← MeasureTheory.integral_prod _ hjoint2]
        have hcomp := (reassocEquiv_mp μI).integral_comp'
          (g := fun p : ℝ × (Torus1 × Vec3) =>
            |p.2.2 0 - b| * F p.1 (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2))
        dsimp only [reassocEquiv_apply] at hcomp
        rw [hcomp, MeasureTheory.integral_prod _ hvelF_shift_joint]
        dsimp only [avg]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        exact (shiftBSliceEquiv_mp b t).integral_comp'
          (g := fun yw : Torus1 × Vec3 => |yw.2 0 - b| * F t yw)
      have havg0 : ∫ _ : Torus1, avg = avg := by
        rw [integral_const, smul_eq_mul, measureReal_def, volume_torus1_univ]; simp
      have hPhi0 : ∀ t ≥ 0, ∫ x : Torus1, Phi t x = 0 := by
        intro t ht
        dsimp only [Phi]
        rw [MeasureTheory.integral_integral_swap (hPhi_joint t ht)]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun yw => ?_)
        simp_rw [mul_assoc]
        rw [MeasureTheory.integral_mul_const]
        have hsaw : ∫ x : Torus1, sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) = 0 := by
          have hrew : (fun x : Torus1 => sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1))) =
              fun x => sawtooth ((yw.1 - ((b * t : ℝ) : Torus1)) - x) := by
            ext x; congr 1; abel
          rw [hrew, MeasureTheory.integral_sub_left_eq_self sawtooth, integral_sawtooth]
        rw [hsaw, zero_mul]; rfl
      have hRem0 : ∫ x : Torus1, Rem x = 0 := by
        rw [← integral_congr_ae hRem_ae_eq, MeasureTheory.integral_integral_swap hRem_joint]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun tyw => ?_)
        simp_rw [mul_assoc]
        rw [MeasureTheory.integral_mul_const]
        have hsaw : ∫ x : Torus1, sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1)) = 0 := by
          have hrew : (fun x : Torus1 => sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1))) =
              fun x => sawtooth ((tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1)) - x) := by
            ext x; congr 1; abel
          rw [hrew, MeasureTheory.integral_sub_left_eq_self sawtooth, integral_sawtooth]
        rw [hsaw, zero_mul]; rfl
      rw [hflux0, havg0, hPhi0 t1 ht1, hPhi0 t0 ht0, hRem0]
      simp
    · let cn : ℂ := 1 / (2 * Real.pi * Complex.I * (n : ℂ))
      have havg_n : ∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (avg : ℂ) = 0 := by
        rw [MeasureTheory.integral_mul_const, integral_fourier_ne_zero hn, zero_mul]
      have hvelF_s : Integrable
          (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 (shift1D p.1 p.2))
          (μI.prod volume) := by
        have h := ((shift1DTimeEquiv_mp μI).integrable_comp_emb shift1DTimeEquiv.measurableEmbedding).mpr hvelF_joint
        exact h
      have hflux_jointC : Integrable
          (fun p : ℝ × (Torus1 × Vec3) =>
            AddCircle.fourier (T := (1 : ℝ)) n (p.2.1 + (((p.2.2 0 - b) * p.1 : ℝ) : Torus1)) *
              ((|p.2.2 0 - b| * F p.1 (shift1D p.1 p.2) : ℝ) : ℂ))
          (μI.prod volume) := by
        have hmeas_f : Measurable (fun p : ℝ × (Torus1 × Vec3) =>
            AddCircle.fourier (T := (1 : ℝ)) n (p.2.1 + (((p.2.2 0 - b) * p.1 : ℝ) : Torus1))) :=
          (AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp
            ((measurable_fst.comp measurable_snd).add
              (measurable_coe_torus1.comp (by fun_prop)))
        refine hvelF_s.norm.mono'
          (hmeas_f.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hvelF_s.aestronglyMeasurable))
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
      have hflux_n : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (flux x : ℂ)) =
          ∫ yw : Torus1 × Vec3, ∫ t in Icc t0 t1,
            AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((|yw.2 0 - b| * F t (shift1D t yw) : ℝ) : ℂ) := by
        have hjoint2C : Integrable
            (fun p : Torus1 × (ℝ × Vec3) =>
              AddCircle.fourier (T := (1 : ℝ)) n p.1 *
                ((|p.2.2 0 - b| * F p.2.1 (p.1 + ((b * p.2.1 : ℝ) : Torus1), p.2.2) : ℝ) : ℂ))
            ((volume : Measure Torus1).prod (μI.prod (volume : Measure Vec3))) := by
          refine hjoint2.norm.mono'
            (((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hjoint2.aestronglyMeasurable))
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
        have h1 : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (flux x : ℂ)) =
            ∫ x : Torus1, ∫ tw : ℝ × Vec3,
              AddCircle.fourier (T := (1 : ℝ)) n x *
                ((|tw.2 0 - b| * F tw.1 (x + ((b * tw.1 : ℝ) : Torus1), tw.2) : ℝ) : ℂ)
              ∂(μI.prod volume) := by
          refine integral_congr_ae ?_
          filter_upwards [hflux_ae_eq, hjoint2.prod_right_ae] with x hx hint_x
          rw [← hx, complex_ofReal_integral_eq hint_x, ← MeasureTheory.integral_const_mul]
        rw [h1, ← MeasureTheory.integral_prod _ hjoint2C]
        have hrew_mp2 : (∫ p : Torus1 × (ℝ × Vec3),
            AddCircle.fourier (T := (1 : ℝ)) n p.1 *
              ((|p.2.2 0 - b| * F p.2.1 (p.1 + ((b * p.2.1 : ℝ) : Torus1), p.2.2) : ℝ) : ℂ)
            ∂((volume : Measure Torus1).prod (μI.prod (volume : Measure Vec3)))) =
          ∫ p : ℝ × (Torus1 × Vec3),
            AddCircle.fourier (T := (1 : ℝ)) n p.2.1 *
              ((|p.2.2 0 - b| * F p.1 (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2) : ℝ) : ℂ)
            ∂(μI.prod volume) :=
          (reassocEquiv_mp μI).integral_comp' (g := fun p : ℝ × (Torus1 × Vec3) =>
            AddCircle.fourier (T := (1 : ℝ)) n p.2.1 *
              ((|p.2.2 0 - b| * F p.1 (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2) : ℝ) : ℂ))
        rw [hrew_mp2]
        have hshift_intC : Integrable
            (fun p : ℝ × (Torus1 × Vec3) =>
              AddCircle.fourier (T := (1 : ℝ)) n p.2.1 *
                ((|p.2.2 0 - b| * F p.1 (p.2.1 + ((b * p.1 : ℝ) : Torus1), p.2.2) : ℝ) : ℂ))
            (μI.prod volume) := by
          refine hvelF_shift_joint.norm.mono'
            (((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp
              (measurable_fst.comp measurable_snd)).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hvelF_shift_joint.aestronglyMeasurable))
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
        rw [MeasureTheory.integral_prod _ hshift_intC]
        have hstep_t : (∫ t : ℝ, ∫ xw : Torus1 × Vec3,
            AddCircle.fourier (T := (1 : ℝ)) n xw.1 *
              ((|xw.2 0 - b| * F t (xw.1 + ((b * t : ℝ) : Torus1), xw.2) : ℝ) : ℂ) ∂volume ∂μI) =
          ∫ t : ℝ, ∫ yw : Torus1 × Vec3,
            AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((|yw.2 0 - b| * F t (shift1D t yw) : ℝ) : ℂ) ∂volume ∂μI := by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
          have hA := (shiftBSliceEquiv_mp b t).integral_comp'
            (g := fun yw : Torus1 × Vec3 =>
              AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
                ((|yw.2 0 - b| * F t yw : ℝ) : ℂ))
          have hB := (shift1DEquiv_mp t).integral_comp'
            (g := fun yw : Torus1 × Vec3 =>
              AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
                ((|yw.2 0 - b| * F t yw : ℝ) : ℂ))
          have hA' : (∫ xw : Torus1 × Vec3,
              AddCircle.fourier (T := (1 : ℝ)) n xw.1 *
                ((|xw.2 0 - b| * F t (xw.1 + ((b * t : ℝ) : Torus1), xw.2) : ℝ) : ℂ)) =
            ∫ yw : Torus1 × Vec3,
              AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
                ((|yw.2 0 - b| * F t yw : ℝ) : ℂ) := by
            convert hA using 2 with xw
            simp [shiftBSliceEquiv_apply]
          dsimp only
          rw [hA', ← hB]
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun yw => ?_)
          simp only [shift1DEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shift1D]
          rw [add_sub_assoc]
          have hmk : (((yw.2 0 - b) * t : ℝ) : Torus1) =
              ((t * yw.2 0 : ℝ) : Torus1) - ((b * t : ℝ) : Torus1) := by
            rw [sub_mul, mul_comm (yw.2 0) t]
            exact torus1_coe_sub (t * yw.2 0) (b * t)
          rw [← hmk]
        rw [hstep_t, MeasureTheory.integral_integral_swap hflux_jointC]
      have hPhi_intC : ∀ t ≥ 0, Integrable
          (fun yw : Torus1 × Vec3 =>
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * F t (shift1D t yw) : ℝ) : ℂ)) volume := by
        intro t ht
        have hFs : Integrable (fun yw : Torus1 × Vec3 => F t (shift1D t yw)) volume :=
          ((shift1DEquiv_mp t).integrable_comp_emb (shift1DEquiv t).measurableEmbedding).mpr (hF_int t ht)
        have hmeas_u : Measurable (fun yw : Torus1 × Vec3 =>
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1))) :=
          measurable_const.mul ((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp
            (measurable_fst.add (measurable_coe_torus1.comp (by fun_prop))))
        have hmeas_s : Measurable (fun yw : Torus1 × Vec3 => ((sgnR (yw.2 0 - b) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_sgnR.comp (by fun_prop))
        refine (hFs.norm.const_mul ‖cn‖).mono'
          ((hmeas_u.aestronglyMeasurable.mul
            (hmeas_s.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hFs.aestronglyMeasurable))).congr
            (Eventually.of_forall fun yw => by dsimp only [Pi.mul_apply]; push_cast; ring))
          (Eventually.of_forall fun yw => ?_)
        rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgnR, one_mul, ← Real.norm_eq_abs]
      have hPhi_n : ∀ t ≥ 0,
          (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t x : ℂ)) =
            ∫ yw : Torus1 × Vec3,
              cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
                ((sgnR (yw.2 0 - b) * F t (shift1D t yw) : ℝ) : ℂ) := by
        intro t ht
        have hjointC : Integrable
            (fun p : Torus1 × (Torus1 × Vec3) =>
              AddCircle.fourier (T := (1 : ℝ)) n p.1 *
                ((sawtooth (p.2.1 - p.1 - ((b * t : ℝ) : Torus1)) *
                  sgnR (p.2.2 0 - b) * F t p.2 : ℝ) : ℂ))
            ((volume : Measure Torus1).prod (volume : Measure (Torus1 × Vec3))) := by
          refine (hPhi_joint t ht).norm.mono'
            (((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable (hPhi_joint t ht).aestronglyMeasurable))
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
        have h1 : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Phi t x : ℂ)) =
            ∫ x : Torus1, ∫ yw : Torus1 × Vec3,
              AddCircle.fourier (T := (1 : ℝ)) n x *
                ((sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) *
                  sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [(hPhi_joint t ht).prod_right_ae] with x hint_x
          dsimp only [Phi]
          rw [complex_ofReal_integral_eq hint_x, ← MeasureTheory.integral_const_mul]
        rw [h1, MeasureTheory.integral_integral_swap hjointC]
        have hinner : (∫ yw : Torus1 × Vec3, ∫ x : Torus1,
            AddCircle.fourier (T := (1 : ℝ)) n x *
              ((sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) *
                sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ)) =
          ∫ yw : Torus1 × Vec3,
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun yw => ?_)
          dsimp only
          have hrew : (fun x : Torus1 =>
              AddCircle.fourier (T := (1 : ℝ)) n x *
                ((sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) *
                  sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ)) =
            fun x =>
              (AddCircle.fourier (T := (1 : ℝ)) n x *
                (sawtooth ((yw.1 - ((b * t : ℝ) : Torus1)) - x) : ℂ)) *
              ((sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ) := by
            ext x
            have hs : yw.1 - x - ((b * t : ℝ) : Torus1) = (yw.1 - ((b * t : ℝ) : Torus1)) - x := by abel
            rw [hs]; push_cast; ring
          rw [hrew, MeasureTheory.integral_mul_const, integral_fourier_mul_sawtooth_sub hn]
        rw [hinner, ← (shift1DEquiv_mp t).integral_comp'
          (g := fun yw : Torus1 × Vec3 =>
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * F t yw : ℝ) : ℂ))]
        refine integral_congr_ae (Eventually.of_forall fun yw => ?_)
        simp only [shift1DEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shift1D]
        rw [add_sub_assoc]
        have hmk : (((yw.2 0 - b) * t : ℝ) : Torus1) =
            ((t * yw.2 0 : ℝ) : Torus1) - ((b * t : ℝ) : Torus1) := by
          rw [sub_mul, mul_comm (yw.2 0) t]; exact torus1_coe_sub (t * yw.2 0) (b * t)
        rw [← hmk]
      have hqs : Integrable (fun p : ℝ × (Torus1 × Vec3) => q p.1 (shift1D p.1 p.2))
          (μI.prod volume) :=
        ((shift1DTimeEquiv_mp μI).integrable_comp_emb shift1DTimeEquiv.measurableEmbedding).mpr hq_joint
      have hRem_jointC : Integrable
          (fun p : ℝ × (Torus1 × Vec3) =>
            cn * AddCircle.fourier (T := (1 : ℝ)) n (p.2.1 + (((p.2.2 0 - b) * p.1 : ℝ) : Torus1)) *
              ((sgnR (p.2.2 0 - b) * q p.1 (shift1D p.1 p.2) : ℝ) : ℂ))
          (μI.prod volume) := by
        have hmeas_u : Measurable (fun p : ℝ × (Torus1 × Vec3) =>
            cn * AddCircle.fourier (T := (1 : ℝ)) n (p.2.1 + (((p.2.2 0 - b) * p.1 : ℝ) : Torus1))) :=
          measurable_const.mul ((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp
            ((measurable_fst.comp measurable_snd).add (measurable_coe_torus1.comp (by fun_prop))))
        have hmeas_s : Measurable (fun p : ℝ × (Torus1 × Vec3) => ((sgnR (p.2.2 0 - b) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_sgnR.comp (by fun_prop))
        refine (hqs.norm.const_mul ‖cn‖).mono'
          ((hmeas_u.aestronglyMeasurable.mul
            (hmeas_s.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hqs.aestronglyMeasurable))).congr
            (Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; push_cast; ring))
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgnR, one_mul, ← Real.norm_eq_abs]
      have hRem_n : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Rem x : ℂ)) =
          ∫ yw : Torus1 × Vec3, ∫ t in Icc t0 t1,
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * q t (shift1D t yw) : ℝ) : ℂ) := by
        have hjointC : Integrable
            (fun p : Torus1 × (ℝ × (Torus1 × Vec3)) =>
              AddCircle.fourier (T := (1 : ℝ)) n p.1 *
                ((sawtooth (p.2.2.1 - p.1 - ((b * p.2.1 : ℝ) : Torus1)) *
                  sgnR (p.2.2.2 0 - b) * q p.2.1 p.2.2 : ℝ) : ℂ))
            ((volume : Measure Torus1).prod (μI.prod volume)) := by
          refine hRem_joint.norm.mono'
            (((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable hRem_joint.aestronglyMeasurable))
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
        have h1 : (∫ x : Torus1, AddCircle.fourier (T := (1 : ℝ)) n x * (Rem x : ℂ)) =
            ∫ x : Torus1, ∫ tyw : ℝ × (Torus1 × Vec3),
              AddCircle.fourier (T := (1 : ℝ)) n x *
                ((sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1)) *
                  sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ)
              ∂(μI.prod volume) := by
          refine integral_congr_ae ?_
          filter_upwards [hRem_ae_eq, hRem_joint.prod_right_ae] with x hx hint_x
          rw [← hx, complex_ofReal_integral_eq hint_x, ← MeasureTheory.integral_const_mul]
        rw [h1, MeasureTheory.integral_integral_swap hjointC]
        have hinner : (∫ tyw : ℝ × (Torus1 × Vec3), ∫ x : Torus1,
            AddCircle.fourier (T := (1 : ℝ)) n x *
              ((sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1)) *
                sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ) ∂volume ∂(μI.prod volume)) =
          ∫ tyw : ℝ × (Torus1 × Vec3),
            cn * AddCircle.fourier (T := (1 : ℝ)) n (tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1)) *
              ((sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ) ∂(μI.prod volume) := by
          refine integral_congr_ae (Eventually.of_forall fun tyw => ?_)
          dsimp only
          have hrew : (fun x : Torus1 =>
              AddCircle.fourier (T := (1 : ℝ)) n x *
                ((sawtooth (tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1)) *
                  sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ)) =
            fun x =>
              (AddCircle.fourier (T := (1 : ℝ)) n x *
                (sawtooth ((tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1)) - x) : ℂ)) *
              ((sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ) := by
            ext x
            have hs : tyw.2.1 - x - ((b * tyw.1 : ℝ) : Torus1) =
                (tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1)) - x := by abel
            rw [hs]; push_cast; ring
          rw [hrew, MeasureTheory.integral_mul_const, integral_fourier_mul_sawtooth_sub hn]
        rw [hinner]
        have hq_sub_int : Integrable
            (fun tyw : ℝ × (Torus1 × Vec3) =>
              cn * AddCircle.fourier (T := (1 : ℝ)) n (tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1)) *
                ((sgnR (tyw.2.2 0 - b) * q tyw.1 tyw.2 : ℝ) : ℂ))
            (μI.prod volume) := by
          have hmeas_u : Measurable (fun tyw : ℝ × (Torus1 × Vec3) =>
              cn * AddCircle.fourier (T := (1 : ℝ)) n (tyw.2.1 - ((b * tyw.1 : ℝ) : Torus1))) :=
            measurable_const.mul ((AddCircle.fourier (T := (1 : ℝ)) n).continuous.measurable.comp
              ((measurable_fst.comp measurable_snd).sub
                (measurable_coe_torus1.comp (measurable_const.mul measurable_fst))))
          have hmeas_s : Measurable (fun tyw : ℝ × (Torus1 × Vec3) => ((sgnR (tyw.2.2 0 - b) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_sgnR.comp (by fun_prop))
          refine (hq_joint.norm.const_mul ‖cn‖).mono'
            ((hmeas_u.aestronglyMeasurable.mul
              (hmeas_s.aestronglyMeasurable.mul
                (Complex.continuous_ofReal.comp_aestronglyMeasurable hq_joint.aestronglyMeasurable))).congr
              (Eventually.of_forall fun p => by dsimp only [Pi.mul_apply, Function.uncurry]; push_cast; ring))
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgnR, one_mul, ← Real.norm_eq_abs]
          exact le_rfl
        rw [MeasureTheory.integral_prod _ hq_sub_int]
        have hstep_t : (∫ t : ℝ, ∫ yw : Torus1 × Vec3,
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * q t yw : ℝ) : ℂ) ∂volume ∂μI) =
          ∫ t : ℝ, ∫ yw : Torus1 × Vec3,
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * q t (shift1D t yw) : ℝ) : ℂ) ∂volume ∂μI := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← (shift1DEquiv_mp t).integral_comp'
            (g := fun yw : Torus1 × Vec3 =>
              cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 - ((b * t : ℝ) : Torus1)) *
                ((sgnR (yw.2 0 - b) * q t yw : ℝ) : ℂ))]
          refine integral_congr_ae (Eventually.of_forall fun yw => ?_)
          simp only [shift1DEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shift1D]
          rw [add_sub_assoc]
          have hmk : (((yw.2 0 - b) * t : ℝ) : Torus1) =
              ((t * yw.2 0 : ℝ) : Torus1) - ((b * t : ℝ) : Torus1) := by
            rw [sub_mul, mul_comm (yw.2 0) t]; exact torus1_coe_sub (t * yw.2 0) (b * t)
          rw [← hmk]
        rw [hstep_t, MeasureTheory.integral_integral_swap hRem_jointC]
      rw [havg_n, sub_zero, hflux_n, hPhi_n t1 ht1, hPhi_n t0 ht0, hRem_n]
      have hI1 : Integrable (fun yw : Torus1 × Vec3 => ∫ t in Icc t0 t1,
          AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
            ((|yw.2 0 - b| * F t (shift1D t yw) : ℝ) : ℂ)) volume :=
        hflux_jointC.integral_prod_right
      have hI2 := hPhi_intC t1 ht1
      have hI3 := hPhi_intC t0 ht0
      have hI4 : Integrable (fun yw : Torus1 × Vec3 => ∫ t in Icc t0 t1,
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
            ((sgnR (yw.2 0 - b) * q t (shift1D t yw) : ℝ) : ℂ)) volume :=
        hRem_jointC.integral_prod_right
      have hI23 : Integrable (fun yw : Torus1 × Vec3 =>
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t1 : ℝ) : Torus1)) *
            ((sgnR (yw.2 0 - b) * F t1 (shift1D t1 yw) : ℝ) : ℂ) -
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t0 : ℝ) : Torus1)) *
            ((sgnR (yw.2 0 - b) * F t0 (shift1D t0 yw) : ℝ) : ℂ)) volume :=
        hI2.sub hI3
      have hI234 : Integrable (fun yw : Torus1 × Vec3 =>
          (cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t1 : ℝ) : Torus1)) *
            ((sgnR (yw.2 0 - b) * F t1 (shift1D t1 yw) : ℝ) : ℂ) -
           cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t0 : ℝ) : Torus1)) *
            ((sgnR (yw.2 0 - b) * F t0 (shift1D t0 yw) : ℝ) : ℂ)) -
          ∫ t in Icc t0 t1,
            cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + (((yw.2 0 - b) * t : ℝ) : Torus1)) *
              ((sgnR (yw.2 0 - b) * q t (shift1D t yw) : ℝ) : ℂ)) volume :=
        hI23.sub hI4
      rw [← integral_sub hI2 hI3, ← integral_sub hI23 hI4, ← integral_sub hI1 hI234]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hmild] with yw hyw
      let a : ℝ := yw.2 0 - b
      let u : ℝ → ℂ := fun t =>
        cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1))
      let u' : ℝ → ℂ := fun t =>
        (a : ℂ) * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1))
      let v : ℝ → ℂ := fun t => (F t (shift1D t yw) : ℂ)
      let qc : ℝ → ℂ := fun t => (q t (shift1D t yw) : ℂ)
      have hu : ∀ t ∈ Icc t0 t1, HasDerivAt u (u' t) t := fun t _ =>
        hasDerivAt_fourier_shift hn yw.1 a t
      have hu'_cont : ContinuousOn u' (Icc t0 t1) := by
        have hc : Continuous u' := by
          dsimp only [u']
          exact continuous_const.mul ((AddCircle.fourier (T := (1 : ℝ)) n).continuous.comp
            (continuous_const.add
              ((QuotientAddGroup.continuous_mk : Continuous (fun r : ℝ => (r : Torus1))).comp
                (continuous_const.mul continuous_id))))
        exact hc.continuousOn
      have hq_int_01 : IntervalIntegrable (fun s => q s (shift1D s yw)) volume t0 t1 :=
        ((hyw t1 ht1).1).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le ht1]; exact ⟨ht0, ht01⟩)
          right_mem_uIcc)
      have hqc_int : IntervalIntegrable qc volume t0 t1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht01).mpr
          (Complex.ofRealCLM.integrable_comp
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht01).mp hq_int_01))
      have hv_eq : ∀ t ∈ Icc t0 t1, v t = v t0 + ∫ s in t0..t, qc s := by
        intro t ht
        have ht' : 0 ≤ t := le_trans ht0 ht.1
        have hF_t := (hyw t ht').2
        have hF_0 := (hyw t0 ht0).2
        have hq_0t : IntervalIntegrable (fun s => q s (shift1D s yw)) volume 0 t := (hyw t ht').1
        have hq_0t0 : IntervalIntegrable (fun s => q s (shift1D s yw)) volume 0 t0 := (hyw t0 ht0).1
        have hq_t0t : IntervalIntegrable (fun s => q s (shift1D s yw)) volume t0 t :=
          hq_0t.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le ht']; exact ⟨ht0, ht.1⟩) right_mem_uIcc)
        have hdiff_F : F t (shift1D t yw) = F t0 (shift1D t0 yw) + ∫ s in t0..t, q s (shift1D s yw) := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals hq_0t0 hq_t0t
          linarith
        dsimp only [v, qc]
        rw [hdiff_F, Complex.ofReal_add]
        congr 1
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact complex_ofReal_integral_eq
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hq_t0t)
      have hibp := ibp_c1_ac ht01 hu hu'_cont hqc_int hv_eq
      have hIcc_eq_Ioc : ∀ g : ℝ → ℂ, (∫ t in Icc t0 t1, g t) = ∫ t in t0..t1, g t := by
        intro g
        rw [intervalIntegral.integral_of_le ht01, MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hmul_ibp := congrArg (fun z : ℂ => ((sgnR a : ℝ) : ℂ) * z) hibp
      dsimp only [u, u', v, qc] at hmul_ibp
      rw [hIcc_eq_Ioc, hIcc_eq_Ioc]
      have h1 : (∫ t in t0..t1,
          AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1)) *
            ((|a| * F t (shift1D t yw) : ℝ) : ℂ)) =
        ((sgnR a : ℝ) : ℂ) * ∫ t in t0..t1,
          (a : ℂ) * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1)) *
            (F t (shift1D t yw) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t
        rw [← sgnR_mul_self a]; push_cast; ring
      have h2 : (∫ t in t0..t1,
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1)) *
            ((sgnR a * q t (shift1D t yw) : ℝ) : ℂ)) =
        ((sgnR a : ℝ) : ℂ) * ∫ t in t0..t1,
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t : ℝ) : Torus1)) *
            (q t (shift1D t yw) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t; push_cast; ring
      rw [h1, h2]
      have h3 : cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t1 : ℝ) : Torus1)) *
            ((sgnR a * F t1 (shift1D t1 yw) : ℝ) : ℂ) -
          cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t0 : ℝ) : Torus1)) *
            ((sgnR a * F t0 (shift1D t0 yw) : ℝ) : ℂ) =
        ((sgnR a : ℝ) : ℂ) *
          (cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t1 : ℝ) : Torus1)) *
            (F t1 (shift1D t1 yw) : ℂ) -
           cn * AddCircle.fourier (T := (1 : ℝ)) n (yw.1 + ((a * t0 : ℝ) : Torus1)) *
            (F t0 (shift1D t0 yw) : ℂ)) := by push_cast; ring
      rw [h3]
      change _ = (0 : ℂ)
      linear_combination -hmul_ibp
  have hdiff_ae : diff =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_integral_fourier_mul_eq_zero hdiff_int hfourier_zero
  have hbdd : BddAbove ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hF_int_le t (le_trans ht0 ht.1)
  have hPhi_bd : ∀ t ≥ 0, ∀ x : Torus1, |Phi t x| ≤ (1 / 2 : ℝ) * ∫ yw : Torus1 × Vec3, F t yw := by
    intro t ht x
    dsimp only [Phi]
    calc |∫ yw : Torus1 × Vec3, sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) *
            sgnR (yw.2 0 - b) * F t yw|
        ≤ ∫ yw : Torus1 × Vec3, |sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) *
            sgnR (yw.2 0 - b) * F t yw| := abs_integral_le_integral_abs
      _ ≤ ∫ yw : Torus1 × Vec3, (1 / 2 : ℝ) * F t yw := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hF_int t ht).const_mul (1 / 2)) (Eventually.of_forall fun yw => ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_sgnR, mul_one, abs_of_nonneg (hF_nonneg t ht yw)]
          exact mul_le_mul_of_nonneg_right (abs_sawtooth_le _) (hF_nonneg t ht yw)
      _ = (1 / 2 : ℝ) * ∫ yw : Torus1 × Vec3, F t yw := integral_const_mul _ _
  have hRem_bd : ∀ x : Torus1,
      |Rem x| ≤ (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
    intro x
    dsimp only [Rem]
    have hq_norm_t : ∀ᵐ t ∂μI, Integrable (fun yw : Torus1 × Vec3 => |q t yw|) volume := by
      filter_upwards [hq_joint.norm.prod_right_ae] with t ht
      simpa [Real.norm_eq_abs] using ht
    calc |∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3,
            sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * q t yw|
        ≤ ∫ t in Icc t0 t1, |∫ yw : Torus1 × Vec3,
            sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * q t yw| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc t0 t1, (1 / 2 : ℝ) * ∫ yw : Torus1 × Vec3, |q t yw| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hq_joint.norm.integral_prod_left.congr (Eventually.of_forall fun t => by
              simp [Real.norm_eq_abs])).const_mul (1 / 2)) ?_
          filter_upwards [hq_norm_t] with t ht
          calc |∫ yw : Torus1 × Vec3,
                  sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * q t yw|
              ≤ ∫ yw : Torus1 × Vec3,
                  |sawtooth (yw.1 - x - ((b * t : ℝ) : Torus1)) * sgnR (yw.2 0 - b) * q t yw| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ yw : Torus1 × Vec3, (1 / 2 : ℝ) * |q t yw| := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (ht.const_mul (1 / 2)) (Eventually.of_forall fun yw => ?_)
                dsimp only
                rw [abs_mul, abs_mul, abs_sgnR, mul_one]
                exact mul_le_mul_of_nonneg_right (abs_sawtooth_le _) (abs_nonneg _)
            _ = (1 / 2 : ℝ) * ∫ yw : Torus1 × Vec3, |q t yw| := integral_const_mul _ _
      _ = (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := integral_const_mul _ _
  filter_upwards [hdiff_ae] with x hx
  have hEq : flux x - avg = Phi t1 x - Phi t0 x - Rem x := by
    have : diff x = 0 := hx
    dsimp only [diff] at this
    linarith
  have ht1_le : ∫ yw : Torus1 × Vec3, F t1 yw ≤
      sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) :=
    le_csSup hbdd ⟨t1, right_mem_Icc.mpr ht01, rfl⟩
  have ht0_le : ∫ yw : Torus1 × Vec3, F t0 yw ≤
      sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) :=
    le_csSup hbdd ⟨t0, left_mem_Icc.mpr ht01, rfl⟩
  calc |flux x - avg|
      = |Phi t1 x - Phi t0 x - Rem x| := by rw [hEq]
    _ ≤ |Phi t1 x - Phi t0 x| + |Rem x| := abs_sub _ _
    _ ≤ |Phi t1 x| + |Phi t0 x| + |Rem x| := by linarith [abs_sub (Phi t1 x) (Phi t0 x)]
    _ ≤ (1 / 2 : ℝ) * (∫ yw : Torus1 × Vec3, F t1 yw) +
        (1 / 2 : ℝ) * (∫ yw : Torus1 × Vec3, F t0 yw) +
        (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
        linarith [hPhi_bd t1 ht1 x, hPhi_bd t0 ht0 x, hRem_bd x]
    _ ≤ sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) +
        (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
        linarith

/-- **Lemma 3.3 (`lem:flux`, Flux along a characteristic):**
For a nonnegative mild solution `F` of `∂_t F + w₁ ∂_y F = q` on `[0, ∞) × 𝕋 × ℝ³` with
`q` integrable on bounded time intervals and `sup_{t ≥ 0} ∫ ⟨w⟩ F(t) < ∞`, and any `b ∈ ℝ`,
for a.e. `x ∈ 𝕋` and all `0 ≤ t₀ ≤ t₁`, the flux along `x + bt` differs from its space average
`𝒜 = ∫_{t₀}^{t₁} ∫ |w₁ - b| F(t, y, w) dw dy dt` by at most
`sup_{t ∈ [t₀, t₁]} ‖F(t)‖_{L¹} + (1/2) ∫_{t₀}^{t₁} ‖q(t)‖_{L¹} dt`. -/
theorem lem_flux
    (F q : ℝ → Torus1 × Vec3 → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hq_meas : Measurable (Function.uncurry q))
    (hF_nonneg : ∀ t ≥ 0, ∀ yw, 0 ≤ F t yw)
    (hF_mom : ∃ M : ℝ, ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F t yw) ∧
      (∫ yw : Torus1 × Vec3, ang yw.2 * F t yw) ≤ M)
    (hq_int : ∀ T ≥ 0, IntegrableOn (Function.uncurry q) (Icc (0 : ℝ) T ×ˢ univ) volume)
    (hmild : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => q s (shift1D s yw)) volume 0 t ∧
      F t (shift1D t yw) = F 0 yw + ∫ s in (0 : ℝ)..t, q s (shift1D s yw))
    (b : ℝ) :
    ∀ᵐ x : Torus1 ∂volume, ∀ t0 t1 : ℝ, 0 ≤ t0 → t0 ≤ t1 →
      let flux := ∫ t in Icc t0 t1, ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)
      let avg := ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw
      |flux - avg| ≤
        (sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1)) +
        (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
  obtain ⟨M, hM⟩ := hF_mom
  have hF_meas_t : ∀ t : ℝ, Measurable (F t) := fun t =>
    hF_meas.comp (measurable_const.prodMk measurable_id)
  have hF_int_le : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, F t yw ≤ M := by
    intro t ht
    have hF_int : Integrable (F t) volume := by
      refine (hM t ht).1.mono' (hF_meas_t t).aestronglyMeasurable (Eventually.of_forall fun yw => ?_)
      rw [Real.norm_of_nonneg (hF_nonneg t ht yw)]
      have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
      nlinarith [hF_nonneg t ht yw]
    refine le_trans (integral_mono hF_int (hM t ht).1 fun yw => ?_) (hM t ht).2
    have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
    nlinarith [hF_nonneg t ht yw]
  -- Helper: joint integrability of `(t, yw) ↦ |yw.2 0 - b| * F t yw` on `Icc a c`
  have hvelF_joint_Icc : ∀ a c : ℝ, 0 ≤ a → a ≤ c →
      Integrable (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 p.2)
        ((volume.restrict (Icc a c)).prod volume) := by
    intro a c ha hac
    let μI : Measure ℝ := volume.restrict (Icc a c)
    have hm : Measurable (fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b| * F p.1 p.2) :=
      ((by fun_prop : Measurable fun p : ℝ × (Torus1 × Vec3) => |p.2.2 0 - b|).mul hF_meas)
    have hfin : (∫⁻ p : ℝ × (Torus1 × Vec3),
        ENNReal.ofReal ‖|p.2.2 0 - b| * F p.1 p.2‖ ∂(μI.prod volume)) < ⊤ := by
      rw [MeasureTheory.lintegral_prod (fun p : ℝ × (Torus1 × Vec3) =>
          ENNReal.ofReal ‖|p.2.2 0 - b| * F p.1 p.2‖)
        (ENNReal.measurable_ofReal.comp hm.norm).aemeasurable]
      calc (∫⁻ t : ℝ, ∫⁻ yw : Torus1 × Vec3,
              ENNReal.ofReal ‖|yw.2 0 - b| * F t yw‖ ∂volume ∂μI)
          ≤ ∫⁻ _ : ℝ, ENNReal.ofReal ((1 + |b|) * M) ∂μI := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            have ht' : 0 ≤ t := le_trans ha ht.1
            have hti : Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - b| * F t yw) volume := by
              refine ((hM t ht').1.const_mul (1 + |b|)).mono'
                (((by fun_prop : Measurable fun yw : Torus1 × Vec3 => |yw.2 0 - b|).mul
                  (hF_meas_t t)).aestronglyMeasurable) (Eventually.of_forall fun yw => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nonneg t ht' yw))]
              have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang b yw.2) (hF_nonneg t ht' yw)
              linarith [mul_assoc (1 + |b|) (ang yw.2) (F t yw)]
            have hrew : (fun yw : Torus1 × Vec3 => ENNReal.ofReal ‖|yw.2 0 - b| * F t yw‖) =
                fun yw => ENNReal.ofReal (|yw.2 0 - b| * F t yw) := by
              ext yw; rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nonneg t ht' yw))]
            rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hti
              (Eventually.of_forall fun yw => mul_nonneg (abs_nonneg _) (hF_nonneg t ht' yw))]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw
                ≤ ∫ yw : Torus1 × Vec3, (1 + |b|) * (ang yw.2 * F t yw) := by
                  refine integral_mono hti ((hM t ht').1.const_mul (1 + |b|)) fun yw => ?_
                  have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang b yw.2) (hF_nonneg t ht' yw)
                  linarith [mul_assoc (1 + |b|) (ang yw.2) (F t yw)]
              _ = (1 + |b|) * ∫ yw : Torus1 × Vec3, ang yw.2 * F t yw := integral_const_mul _ _
              _ ≤ (1 + |b|) * M := mul_le_mul_of_nonneg_left (hM t ht').2 (by positivity)
        _ = ENNReal.ofReal ((1 + |b|) * M) * μI univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [μI, Real.volume_Icc])
    exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hfin⟩
  -- For each `N : ℕ`, flux integrand is integrable on `[0, N]` for a.e. `x`
  have hflux_int_N : ∀ N : ℕ, ∀ᵐ x : Torus1 ∂volume,
      IntegrableOn (fun t => ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w))
        (Icc (0 : ℝ) (N : ℝ)) volume := by
    intro N
    let μN : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
    have hvelF_N := hvelF_joint_Icc 0 (N : ℝ) le_rfl (Nat.cast_nonneg N)
    have hshift_N :=
      ((shiftBTimeEquiv_mp b μN).integrable_comp_emb (shiftBTimeEquiv b).measurableEmbedding).mpr hvelF_N
    have hjoint :=
      ((reassocEquiv_mp μN).integrable_comp_emb reassocEquiv.measurableEmbedding).mpr hshift_N
    filter_upwards [hjoint.prod_right_ae] with x hx
    exact hx.integral_prod_left
  have hae_N : ∀ᵐ x : Torus1 ∂volume, ∀ N : ℕ,
      IntegrableOn (fun t => ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w))
        (Icc (0 : ℝ) (N : ℝ)) volume :=
    ae_all_iff.mpr hflux_int_N
  have hae_rat : ∀ᵐ x : Torus1 ∂volume, ∀ q0 q1 : ℚ, (0 : ℚ) ≤ q0 → q0 ≤ q1 →
      let flux := ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
        ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)
      let avg := ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
        ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw
      |flux - avg| ≤
        (sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc (q0 : ℝ) (q1 : ℝ))) +
        (1 / 2 : ℝ) * ∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw| := by
    rw [ae_all_iff]
    intro q0
    rw [ae_all_iff]
    intro q1
    by_cases hq : (0 : ℚ) ≤ q0 ∧ q0 ≤ q1
    · have h0 : (0 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq.1
      have h01 : (q0 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq.2
      filter_upwards [lem_flux_fixed F q hF_meas hq_meas hF_nonneg ⟨M, hM⟩ hq_int hmild b
        h0 h01] with x hx _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hq
  filter_upwards [hae_N, hae_rat] with x hxN hxrat t0 t1 ht0 ht01
  have ht1 : 0 ≤ t1 := le_trans ht0 ht01
  have hbdd : BddAbove ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hF_int_le t (le_trans ht0 ht.1)
  rcases eq_or_lt_of_le ht01 with rfl | hlt
  · simp only [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
      integral_zero_measure, sub_self, abs_zero, mul_zero, add_zero]
    have h0le : 0 ≤ ∫ yw : Torus1 × Vec3, F t0 yw :=
      integral_nonneg fun yw => hF_nonneg t0 ht0 yw
    have hbdd' : BddAbove ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' {t0}) := by
      rw [← Icc_self]; exact hbdd
    exact le_trans h0le (le_csSup hbdd' ⟨t0, mem_singleton t0, rfl⟩)
  · let mid : ℝ := (t0 + t1) / 2
    have hq0_ex : ∀ n : ℕ, ∃ r : ℚ, t0 < (r : ℝ) ∧ (r : ℝ) < min (t0 + 1 / (n + 1 : ℝ)) mid := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact exists_rat_btwn (lt_min (by linarith) (by dsimp [mid]; linarith))
    have hq1_ex : ∀ n : ℕ, ∃ r : ℚ, max (t1 - 1 / (n + 1 : ℝ)) mid < (r : ℝ) ∧ (r : ℝ) < t1 := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact exists_rat_btwn (max_lt (by linarith) (by dsimp [mid]; linarith))
    choose q0 hq0 using hq0_ex
    choose q1 hq1 using hq1_ex
    have hq0_le_q1 : ∀ n : ℕ, q0 n ≤ q1 n := by
      intro n
      have h1 : (q0 n : ℝ) < mid := lt_of_lt_of_le (hq0 n).2 (min_le_right _ _)
      have h2 : mid < (q1 n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hq1 n).1
      exact_mod_cast le_of_lt (lt_trans h1 h2)
    have hq0_nn : ∀ n : ℕ, (0 : ℚ) ≤ q0 n := by
      intro n; exact_mod_cast le_of_lt (lt_of_le_of_lt ht0 (hq0 n).1)
    have hsub_n : ∀ n : ℕ, Icc (q0 n : ℝ) (q1 n : ℝ) ⊆ Icc t0 t1 := fun n t ht =>
      ⟨le_trans (le_of_lt (hq0 n).1) ht.1, le_trans ht.2 (le_of_lt (hq1 n).2)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt t1
    have hflux_I : IntegrableOn (fun t => ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w))
        (Icc t0 t1) volume :=
      (hxN N).mono_set (Icc_subset_Icc ht0 (le_of_lt hN))
    have havg_I : IntegrableOn (fun t => ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw)
        (Icc t0 t1) volume :=
      (hvelF_joint_Icc t0 t1 ht0 ht01).integral_prod_left
    have hq_I : IntegrableOn (fun t => ∫ yw : Torus1 × Vec3, |q t yw|) (Icc t0 t1) volume := by
      have hsub : Icc t0 t1 ×ˢ (univ : Set (Torus1 × Vec3)) ⊆ Icc (0 : ℝ) t1 ×ˢ univ :=
        prod_mono (Icc_subset_Icc_left ht0) Subset.rfl
      have h := (hq_int t1 ht1).mono_set hsub
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
      exact h.norm.integral_prod_left.congr (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
    have hle_n : ∀ n : ℕ,
        |(∫ t in Icc (q0 n : ℝ) (q1 n : ℝ),
            ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)) -
         (∫ t in Icc (q0 n : ℝ) (q1 n : ℝ),
            ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw)| ≤
        (sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1)) +
        (1 / 2 : ℝ) * ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| := by
      intro n
      have hrat := hxrat (q0 n) (q1 n) (hq0_nn n) (hq0_le_q1 n)
      have hsup_le :
          sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc (q0 n : ℝ) (q1 n : ℝ)) ≤
          sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc t0 t1) := by
        refine csSup_le_csSup hbdd ?_ (image_mono (hsub_n n))
        exact ⟨∫ yw : Torus1 × Vec3, F (q0 n : ℝ) yw,
          (q0 n : ℝ), left_mem_Icc.mpr (by exact_mod_cast hq0_le_q1 n), rfl⟩
      have hq_le :
          ∫ t in Icc (q0 n : ℝ) (q1 n : ℝ), ∫ yw : Torus1 × Vec3, |q t yw| ≤
          ∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |q t yw| :=
        setIntegral_mono_set hq_I
          (Eventually.of_forall fun t => integral_nonneg fun _ => abs_nonneg _)
          (Eventually.of_forall fun t ht => hsub_n n ht)
      linarith
    have hconv : ∀ (g : ℝ → ℝ), IntegrableOn g (Icc t0 t1) volume →
        Tendsto (fun n : ℕ => ∫ t in Icc (q0 n : ℝ) (q1 n : ℝ), g t) atTop
          (nhds (∫ t in Icc t0 t1, g t)) := by
      intro g hg
      have hrew : ∀ n : ℕ, (∫ t in Icc (q0 n : ℝ) (q1 n : ℝ), g t) =
          ∫ t in Icc t0 t1, Set.indicator (Icc (q0 n : ℝ) (q1 n : ℝ)) g t := by
        intro n
        rw [MeasureTheory.setIntegral_indicator measurableSet_Icc,
          inter_eq_self_of_subset_right (hsub_n n)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖)
        (fun n => hg.aestronglyMeasurable.indicator measurableSet_Icc) hg.norm ?_ ?_
      · intro n
        exact Eventually.of_forall fun t => by
          by_cases ht : t ∈ Icc (q0 n : ℝ) (q1 n : ℝ)
          · simp [Set.indicator_of_mem ht]
          · simp [Set.indicator_of_notMem ht]
      · have hne : ∀ᵐ t ∂(volume.restrict (Icc t0 t1)), t ∈ Ioo t0 t1 := by
          have hmem : ∀ᵐ t ∂(volume.restrict (Icc t0 t1)), t ∈ Icc t0 t1 :=
            ae_restrict_mem measurableSet_Icc
          have hneq0 : ∀ᵐ t ∂(volume.restrict (Icc t0 t1)), t ≠ t0 :=
            ae_restrict_of_ae (by
              rw [ae_iff]
              have h : {t : ℝ | ¬t ≠ t0} = {t0} := by ext t; simp
              rw [h]; exact Real.volume_singleton)
          have hneq1 : ∀ᵐ t ∂(volume.restrict (Icc t0 t1)), t ≠ t1 :=
            ae_restrict_of_ae (by
              rw [ae_iff]
              have h : {t : ℝ | ¬t ≠ t1} = {t1} := by ext t; simp
              rw [h]; exact Real.volume_singleton)
          filter_upwards [hmem, hneq0, hneq1] with t ht h0 h1
          exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
        filter_upwards [hne] with t ht
        refine tendsto_const_nhds.congr' ?_
        have hN0 : ∃ N0 : ℕ, ∀ n ≥ N0, (q0 n : ℝ) ≤ t ∧ t ≤ (q1 n : ℝ) := by
          obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (t - t0))
          obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / (t1 - t))
          refine ⟨max N1 N2, fun n hn => ⟨?_, ?_⟩⟩
          · have h1 : (q0 n : ℝ) < t0 + 1 / (n + 1 : ℝ) :=
              lt_of_lt_of_le (hq0 n).2 (min_le_left _ _)
            have h2 : 1 / (n + 1 : ℝ) < t - t0 := by
              have hdt : 0 < t - t0 := sub_pos.mpr ht.1
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
              have hn1 : (N1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
              have h3 : 1 / (t - t0) < n + 1 := by linarith
              rw [div_lt_iff₀ hdt] at h3
              linarith
            linarith
          · have h1 : t1 - 1 / (n + 1 : ℝ) < (q1 n : ℝ) :=
              lt_of_le_of_lt (le_max_left _ _) (hq1 n).1
            have h2 : 1 / (n + 1 : ℝ) < t1 - t := by
              have hdt : 0 < t1 - t := sub_pos.mpr ht.2
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
              have hn2 : (N2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
              have h3 : 1 / (t1 - t) < n + 1 := by linarith
              rw [div_lt_iff₀ hdt] at h3
              linarith
            linarith
        rcases hN0 with ⟨N0, hN0⟩
        filter_upwards [eventually_ge_atTop N0] with n hn
        exact (Set.indicator_of_mem (hN0 n hn) g).symm
    have htend : Tendsto (fun n : ℕ =>
        |(∫ t in Icc (q0 n : ℝ) (q1 n : ℝ),
            ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)) -
         (∫ t in Icc (q0 n : ℝ) (q1 n : ℝ),
            ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw)|) atTop
        (nhds |(∫ t in Icc t0 t1, ∫ w : Vec3, |w 0 - b| * F t (x + ((b * t : ℝ) : Torus1), w)) -
               (∫ t in Icc t0 t1, ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * F t yw)|) :=
      ((hconv _ hflux_I).sub (hconv _ havg_I)).abs
    exact le_of_tendsto htend (Eventually.of_forall hle_n)

/-! ### Helper lemmas for `lem_loss` (and reused in Parts A/B/G) -/

private lemma prodAssoc_symm_coll_mp :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3,
      ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) =
        (Prod.mk v ⁻¹' s) ×ˢ u := by ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

private lemma lintegral_abs_Q_slice_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|)
        ∂sphereProb := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hg_meas hg_meas measurable_const hg_nn hg_nn hg_bd hg_bd (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 =>
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1)))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (g v * g ws.1))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  refine lintegral_mono_ae ?_
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus g g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : g v * nu g v =
      ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have habs_le : |Q g v| ≤
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [hQ_eq]
    calc |∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
            ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ ws : Vec3 × Sphere2,
            |‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)|
            ∂((volume : Measure Vec3).prod sphereProb) := abs_integral_le_integral_abs
      _ = ∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
            ∂((volume : Measure Vec3).prod sphereProb) := by
          congr 1; ext ws; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h_abs_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
      ((volume : Measure Vec3).prod sphereProb) :=
    hdiff_int.abs.congr (Eventually.of_forall fun ws => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)])
  have h_ofReal : ENNReal.ofReal |Q g v| ≤
      ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ *
          |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int
      (Eventually.of_forall fun ws => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hvp_meas : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) :=
    (by unfold vPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1).measurable
  have hwp_meas : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) :=
    (by unfold wPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1).measurable
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ *
        |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).norm).mul
        (continuous_abs.measurable.comp
          (((hg_meas.comp hvp_meas).mul (hg_meas.comp hwp_meas)).sub
            (measurable_const.mul (hg_meas.comp measurable_fst)))))
  rw [MeasureTheory.lintegral_prod _ hmeas_ws.aemeasurable] at h_ofReal
  exact h_ofReal

set_option maxHeartbeats 400000 in
/-- The space-time `L¹` norm of `Q(f, f)` on `[a, b]` is bounded by the collision imbalance
`collisionImbalance1D f a b`. -/
lemma lintegral_abs_Q_le_collisionImbalance
    {p : ℝ} (hp : 6 < p) {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ t in Icc a b, ∫⁻ yw : Torus1 × Vec3,
      ENNReal.ofReal |Q (fun u => f t (yw.1, u)) yw.2|) ≤
      collisionImbalance1D f a b := by
  have hb : 0 ≤ b := le_trans ha hab
  obtain ⟨Mb, hMb_nn, hMb⟩ := hsol.bounded_on_Icc b hb
  unfold collisionImbalance1D
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 ≤ t := le_trans ha ht.1
  have ht_bd : weightedSupENN1D p (f t) ≤ ENNReal.ofReal Mb := hMb t ⟨ht0, ht.2⟩
  have hf_t_meas : Measurable (f t) := hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hQ_t_meas : Measurable (fun yw : Torus1 × Vec3 => Q (fun u => f t (yw.1, u)) yw.2) :=
    measurable_Q_planar_slice hf_t_meas
  rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod
    (fun yw : Torus1 × Vec3 => ENNReal.ofReal |Q (fun u => f t (yw.1, u)) yw.2|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hQ_t_meas)).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_slice_weightedSupENNVel_le ht_bd] with x hx
  exact lintegral_abs_Q_slice_le hp hMb_nn
    (hf_t_meas.comp (measurable_const.prodMk measurable_id))
    (fun u => hsol.nonneg t ht0 (x, u)) hx

/-- Volume of a velocity slab `{w : ‖w‖ ≤ R ∧ |w₀ - b| < κ}` in `ℝ³` is at most `8 R² κ`. -/
private lemma volume_slab_vec3_le {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (b : ℝ) :
    (volume : Measure Vec3) {w : Vec3 | ‖w‖ ≤ R ∧ |w 0 - b| < κ} ≤
      ENNReal.ofReal (8 * R ^ 2 * κ) := by
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc (b - κ) (b + κ), Icc (-R) R, Icc (-R) R]
  let e : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hsub : {w : Vec3 | ‖w‖ ≤ R ∧ |w 0 - b| < κ} ⊆ e ⁻¹' box := by
    intro w ⟨hwR, hwb⟩
    simp only [mem_preimage, box, mem_univ_pi]
    intro i
    have hwi : |w i| ≤ R :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i) hwR
    fin_cases i
    · have h1 := abs_lt.mp hwb
      change w 0 ∈ Icc (b - κ) (b + κ)
      exact ⟨by linarith, by linarith⟩
    · change w 1 ∈ Icc (-R) R
      exact abs_le.mp hwi
    · change w 2 ∈ Icc (-R) R
      exact abs_le.mp hwi
  have hvol_box : (volume : Measure (Fin 3 → ℝ)) box = ENNReal.ofReal (8 * R ^ 2 * κ) := by
    dsimp only [box]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.volume_Icc]
    have h1 : b + κ - (b - κ) = 2 * κ := by ring
    have h2 : R - -R = 2 * R := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hbox_meas : MeasurableSet box := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i <;> exact measurableSet_Icc
  calc (volume : Measure Vec3) {w : Vec3 | ‖w‖ ≤ R ∧ |w 0 - b| < κ}
      ≤ (volume : Measure Vec3) (e ⁻¹' box) := measure_mono hsub
    _ = (volume : Measure (Fin 3 → ℝ)) box := hmp.measure_preimage hbox_meas.nullMeasurableSet
    _ = ENNReal.ofReal (8 * R ^ 2 * κ) := hvol_box

set_option maxHeartbeats 400000 in
/-- Single-time velocity-average lower bound for `lem_loss`:
using mass/energy conservation and relative entropy `≤ H₀`, the truncated distribution
`F t (y, w) = 1_{|w| ≤ R₁} f t (y, w)` satisfies `∫ |w₀ - b| F t ≥ c₁ ⟨b⟩`. -/
private lemma lem_loss_avg_lower
    {p m0 temp H0 R1 A κ c1 : ℝ}
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp)
    (hR1_ge1 : 1 ≤ R1) (hR1_sq : 12 * temp ≤ R1 ^ 2)
    (hA_pos : 0 < A) (hlogA_ge2 : 2 ≤ Real.log A)
    (hH0_div : (2 / Real.log A) * H0 ≤ m0 / 8)
    (hκ_pos : 0 < κ)
    (hκ_slab : A * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) * (8 * R1 ^ 2 * κ) ≤ m0 / 8)
    (hc1_pos : 0 < c1)
    (hc1_le1 : c1 ≤ κ * m0 / (2 * angR (2 * R1)))
    (hc1_le2 : c1 ≤ m0 / (4 * Real.sqrt 2))
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hmass_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, f t yw = m0)
    (hen_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, ‖yw.2‖ ^ 2 * f t yw = 3 * m0 * temp)
    (hH_t_le : ∀ t ≥ 0, relEntropy1D (f t) (maxwellian m0 0 temp) ≤ H0)
    (hf_int : ∀ t ≥ 0, Integrable (f t) volume)
    (hf_int_ang : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * f t yw) volume)
    (hf_int_en : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ‖yw.2‖ ^ 2 * f t yw) volume)
    (hf_int_ang2 : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 ^ 2 * f t yw) volume)
    {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    c1 * angR b ≤
      ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0) := by
  let Meq : Vec3 → ℝ := maxwellian m0 0 temp
  let Mmax : ℝ := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hMmax_pos : 0 < Mmax := by dsimp [Mmax]; positivity
  have hR1_pos : 0 < R1 := by linarith
  have hM_pos : ∀ w, 0 < Meq w := fun w => maxwellian_pos hm0 htemp 0 w
  have hM_le_max : ∀ w, Meq w ≤ Mmax := by
    intro w
    have hEq : Meq w = Mmax * Real.exp (-‖w - 0‖ ^ 2 / (2 * temp)) := rfl
    rw [hEq]
    have hexp : Real.exp (-‖w - 0‖ ^ 2 / (2 * temp)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hMmax_nn : 0 ≤ Mmax := le_of_lt hMmax_pos
    nlinarith
  have hf_meas_t : Measurable (f t) := hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hMeq_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hnorm_meas : Measurable (fun yw : Torus1 × Vec3 => ‖yw.2‖) := measurable_norm.comp measurable_snd
  have habs_meas : Measurable (fun yw : Torus1 × Vec3 => |yw.2 0 - b|) :=
    continuous_abs.measurable.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable.comp measurable_snd).sub
        measurable_const)
  have hB_meas : MeasurableSet {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1} :=
    measurableSet_le hnorm_meas measurable_const
  -- Entropy integrability at time `t`
  have hent_int : Integrable (fun yw : Torus1 × Vec3 =>
      f t yw * Real.log (f t yw / Meq yw.2) - f t yw + Meq yw.2) volume := by
    obtain ⟨Mt, hMt_nn, hMt⟩ := hsol.bounded_on_Icc t ht
    have hbd := hMt t (right_mem_Icc.mpr ht)
    have hMeq_int : Integrable (fun yw : Torus1 × Vec3 => Meq yw.2) volume := by
      rw [Measure.volume_eq_prod]
      have h1 : Integrable (fun _ : Torus1 => (1 : ℝ)) volume := integrable_const 1
      have h2 : Integrable Meq volume := by
        have hrew : Meq = fun w : Vec3 => Mmax * Real.exp (-(1 / (2 * temp)) * ‖w‖ ^ 2) := by
          ext w; dsimp only [Meq, maxwellian, Mmax]; simp only [sub_zero]; congr 2; ring
        rw [hrew]
        exact (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < 1 / (2 * temp))).const_mul Mmax
      simpa using h1.mul_prod h2
    let C : ℝ := max 0 (Real.log ((Mt + 1) / Mmax)) + 1 / (2 * temp)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hdom : Integrable (fun yw : Torus1 × Vec3 => C * ang yw.2 ^ 2 * f t yw + Meq yw.2) volume :=
      (((hf_int_ang2 t ht).const_mul C).congr (Eventually.of_forall fun yw => by ring)).add hMeq_int
    have hm : Measurable (fun yw : Torus1 × Vec3 =>
        f t yw * Real.log (f t yw / Meq yw.2) - f t yw + Meq yw.2) :=
      ((hf_meas_t.mul (Real.measurable_log.comp (hf_meas_t.div (hMeq_meas.comp measurable_snd)))).sub
        hf_meas_t).add (hMeq_meas.comp measurable_snd)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_le_essSup (μ := volume)
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f t xv|))] with yw hyw
    rw [Real.norm_of_nonneg (relEntropy_integrand_nonneg (hsol.nonneg t ht yw) (hM_pos yw.2))]
    have hf_nn : 0 ≤ f t yw := hsol.nonneg t ht yw
    have hf_le_Mt : f t yw ≤ Mt := by
      have hle := (ENNReal.ofReal_le_ofReal_iff hMt_nn).mp (le_trans hyw hbd)
      rw [abs_of_nonneg hf_nn] at hle
      have h1 : 1 ≤ ang yw.2 ^ p := Real.one_le_rpow (one_le_angR ‖yw.2‖) (by linarith)
      nlinarith
    by_cases hf0 : f t yw = 0
    · simp only [hf0, zero_div, Real.log_zero, mul_zero, sub_zero, zero_add, mul_zero]
      exact le_rfl
    · have hf_pos : 0 < f t yw := lt_of_le_of_ne hf_nn (Ne.symm hf0)
      have hlog1 : Real.log (f t yw / Meq yw.2) =
          Real.log (f t yw / Mmax) + ‖yw.2‖ ^ 2 / (2 * temp) := by
        dsimp only [Meq, maxwellian, Mmax]
        simp only [sub_zero]
        rw [Real.log_div (ne_of_gt hf_pos) (ne_of_gt (mul_pos hMmax_pos (Real.exp_pos _))),
          Real.log_mul (ne_of_gt hMmax_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
          Real.log_div (ne_of_gt hf_pos) (ne_of_gt hMmax_pos)]
        ring
      have hlog2 : Real.log (f t yw / Mmax) ≤ Real.log ((Mt + 1) / Mmax) :=
        Real.log_le_log (div_pos hf_pos hMmax_pos)
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hMmax_pos))
      have hsq := ang_sq yw.2
      have h1 : 1 ≤ ang yw.2 ^ 2 := by nlinarith [sq_nonneg ‖yw.2‖]
      have h2 : ‖yw.2‖ ^ 2 ≤ ang yw.2 ^ 2 := by linarith
      have hlog_le : Real.log (f t yw / Meq yw.2) ≤ C * ang yw.2 ^ 2 := by
        dsimp only [C]
        have hpos_t : 0 < 1 / (2 * temp) := by positivity
        have hmax1 : 0 ≤ max 0 (Real.log ((Mt + 1) / Mmax)) := le_max_left _ _
        have hmax2 : Real.log ((Mt + 1) / Mmax) ≤ max 0 (Real.log ((Mt + 1) / Mmax)) := le_max_right _ _
        have : ‖yw.2‖ ^ 2 / (2 * temp) = (1 / (2 * temp)) * ‖yw.2‖ ^ 2 := by ring
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog_le hf_nn]
  -- Tail mass bound `≤ m0 / 4`
  have htail_mass : ∫ yw in {yw : Torus1 × Vec3 | R1 < ‖yw.2‖}, f t yw ≤ m0 / 4 := by
    have hset : MeasurableSet {yw : Torus1 × Vec3 | R1 < ‖yw.2‖} :=
      measurableSet_lt measurable_const hnorm_meas
    have hle : R1 ^ 2 * ∫ yw in {yw : Torus1 × Vec3 | R1 < ‖yw.2‖}, f t yw ≤
        ∫ yw : Torus1 × Vec3, ‖yw.2‖ ^ 2 * f t yw := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator hset]
      refine integral_mono (((hf_int t ht).const_mul (R1 ^ 2)).indicator hset)
        (hf_int_en t ht) fun yw => ?_
      by_cases h : R1 < ‖yw.2‖
      · rw [Set.indicator_of_mem h]
        have hsq : R1 ^ 2 ≤ ‖yw.2‖ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (hsol.nonneg t ht yw)
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (sq_nonneg _) (hsol.nonneg t ht yw)
    rw [hen_t t ht] at hle
    have hint_nn : 0 ≤ ∫ yw in {yw : Torus1 × Vec3 | R1 < ‖yw.2‖}, f t yw :=
      setIntegral_nonneg hset fun yw _ => hsol.nonneg t ht yw
    nlinarith
  -- Slab mass bound `≤ m0 / 4`
  have hslab_mass : ∫ yw in {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1 ∧ |yw.2 0 - b| < κ}, f t yw ≤ m0 / 4 := by
    let S : Set (Torus1 × Vec3) := {yw | ‖yw.2‖ ≤ R1 ∧ |yw.2 0 - b| < κ}
    let S1 : Set (Torus1 × Vec3) := S ∩ {yw | f t yw ≤ A * Meq yw.2}
    let S2 : Set (Torus1 × Vec3) := S ∩ {yw | A * Meq yw.2 < f t yw}
    have hS_meas : MeasurableSet S :=
      hB_meas.inter (measurableSet_lt habs_meas measurable_const)
    have hS1_meas : MeasurableSet S1 :=
      hS_meas.inter (measurableSet_le hf_meas_t (measurable_const.mul (hMeq_meas.comp measurable_snd)))
    have hS2_meas : MeasurableSet S2 :=
      hS_meas.inter (measurableSet_lt (measurable_const.mul (hMeq_meas.comp measurable_snd)) hf_meas_t)
    have hS_eq : S = S1 ∪ S2 := by
      ext yw; simp only [S1, S2, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h; rcases le_or_gt (f t yw) (A * Meq yw.2) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S1 S2 := by
      rw [Set.disjoint_iff]
      rintro yw ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      simp only [mem_ofPred_eq] at h1 h2
      linarith
    have hsplit : (∫ yw in S, f t yw) = (∫ yw in S1, f t yw) + ∫ yw in S2, f t yw := by
      rw [hS_eq, setIntegral_union hdisj hS2_meas (hf_int t ht).integrableOn (hf_int t ht).integrableOn]
    have hvol_S : (volume : Measure (Torus1 × Vec3)) S ≤ ENNReal.ofReal (8 * R1 ^ 2 * κ) := by
      have hprod : S = (univ : Set Torus1) ×ˢ {w : Vec3 | ‖w‖ ≤ R1 ∧ |w 0 - b| < κ} := by
        ext ⟨y, w⟩; simp [S]
      rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, volume_torus1_univ, one_mul]
      exact volume_slab_vec3_le (le_of_lt hR1_pos) (le_of_lt hκ_pos) b
    have hS1_le : ∫ yw in S1, f t yw ≤ m0 / 8 := by
      have hle : ∫ yw in S1, f t yw ≤ ∫ _ in S1, (A * Mmax) := by
        refine setIntegral_mono_on (hf_int t ht).integrableOn
          (integrableOn_const (hs := lt_of_le_of_lt (measure_mono inter_subset_left)
            (lt_of_le_of_lt hvol_S ENNReal.ofReal_lt_top) |>.ne)) hS1_meas fun yw hyw => ?_
        exact le_trans hyw.2 (mul_le_mul_of_nonneg_left (hM_le_max yw.2) (le_of_lt hA_pos))
      rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
      have hvol_real : ((volume : Measure (Torus1 × Vec3)) S1).toReal ≤ 8 * R1 ^ 2 * κ :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono inter_subset_left) hvol_S)
      have : ((volume : Measure (Torus1 × Vec3)) S1).toReal * (A * Mmax) ≤
          (8 * R1 ^ 2 * κ) * (A * Mmax) :=
        mul_le_mul_of_nonneg_right hvol_real (by positivity)
      dsimp only [Mmax] at hle this
      linarith
    have hS2_le : ∫ yw in S2, f t yw ≤ m0 / 8 := by
      have hlogA_pos : 0 < Real.log A := by linarith
      have hle : (Real.log A / 2) * ∫ yw in S2, f t yw ≤ relEntropy1D (f t) Meq := by
        rw [← integral_const_mul, ← MeasureTheory.integral_indicator hS2_meas]
        unfold relEntropy1D
        refine integral_mono (((hf_int t ht).const_mul (Real.log A / 2)).indicator hS2_meas)
          hent_int fun yw => ?_
        by_cases h : yw ∈ S2
        · rw [Set.indicator_of_mem h]
          have hgt : A * Meq yw.2 < f t yw := h.2
          have hf_pos : 0 < f t yw := lt_trans (mul_pos hA_pos (hM_pos yw.2)) hgt
          have hdiv : A < f t yw / Meq yw.2 := (lt_div_iff₀ (hM_pos yw.2)).mpr hgt
          have hlog : Real.log A ≤ Real.log (f t yw / Meq yw.2) :=
            Real.log_le_log hA_pos (le_of_lt hdiv)
          have hM_nn : 0 ≤ Meq yw.2 := le_of_lt (hM_pos yw.2)
          nlinarith
        · rw [Set.indicator_of_notMem h]
          exact relEntropy_integrand_nonneg (hsol.nonneg t ht yw) (hM_pos yw.2)
      have hle2 : (Real.log A / 2) * ∫ yw in S2, f t yw ≤ H0 := le_trans hle (hH_t_le t ht)
      have hle3 : ∫ yw in S2, f t yw ≤ (2 / Real.log A) * H0 := by
        have hpos2 : 0 < Real.log A / 2 := by positivity
        have heq : H0 / (Real.log A / 2) = (2 / Real.log A) * H0 := by field_simp
        rw [← heq, le_div_iff₀ hpos2]
        linarith
      exact le_trans hle3 hH0_div
    linarith
  -- Combine tail and slab bounds to get `c1 * angR b ≤ ∫ |w₀ - b| F t`
  have hball_mass : (3 / 4 : ℝ) * m0 ≤ ∫ yw in {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1}, f t yw := by
    have hcompl : {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1}ᶜ = {yw : Torus1 × Vec3 | R1 < ‖yw.2‖} := by
      ext yw; simp
    have hadd := integral_add_compl hB_meas (hf_int t ht)
    rw [hcompl, hmass_t t ht] at hadd
    linarith
  have hvelF_int : Integrable (fun yw : Torus1 × Vec3 =>
      |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0)) volume := by
    have hFm : Measurable (fun yw : Torus1 × Vec3 => if ‖yw.2‖ ≤ R1 then f t yw else 0) :=
      Measurable.ite hB_meas hf_meas_t measurable_const
    refine ((hf_int_ang t ht).const_mul (1 + |b|)).mono'
      (habs_meas.mul hFm).aestronglyMeasurable (Eventually.of_forall fun yw => ?_)
    have hF_nn : 0 ≤ (if ‖yw.2‖ ≤ R1 then f t yw else 0) := by
      split_ifs; exact hsol.nonneg t ht yw; exact le_rfl
    have hF_le : (if ‖yw.2‖ ≤ R1 then f t yw else 0) ≤ f t yw := by
      split_ifs; exact le_rfl; exact hsol.nonneg t ht yw
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hF_nn)]
    have hang_nn : 0 ≤ ang yw.2 := le_of_lt (angR_pos ‖yw.2‖)
    have h1 := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang b yw.2) hF_nn
    have h2 := mul_le_mul_of_nonneg_left hF_le hang_nn
    nlinarith [abs_nonneg b]
  by_cases hb : |b| ≤ 2 * R1
  · let Sgood : Set (Torus1 × Vec3) := {yw | ‖yw.2‖ ≤ R1 ∧ κ ≤ |yw.2 0 - b|}
    let Sbad : Set (Torus1 × Vec3) := {yw | ‖yw.2‖ ≤ R1 ∧ |yw.2 0 - b| < κ}
    have hSg_meas : MeasurableSet Sgood :=
      hB_meas.inter (measurableSet_le measurable_const habs_meas)
    have hSb_meas : MeasurableSet Sbad :=
      hB_meas.inter (measurableSet_lt habs_meas measurable_const)
    have hunion : {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1} = Sgood ∪ Sbad := by
      ext yw; simp only [Sgood, Sbad, mem_union, mem_ofPred_eq]
      constructor
      · intro h; rcases le_or_gt κ |yw.2 0 - b| with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint Sgood Sbad := by
      rw [Set.disjoint_iff]; rintro yw ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; linarith
    have hgood_mass : m0 / 2 ≤ ∫ yw in Sgood, f t yw := by
      have hu := setIntegral_union hdisj hSb_meas (hf_int t ht).integrableOn (hf_int t ht).integrableOn
      rw [← hunion] at hu
      linarith
    have hle : κ * ∫ yw in Sgood, f t yw ≤
        ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0) := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator hSg_meas]
      refine integral_mono (((hf_int t ht).const_mul κ).indicator hSg_meas)
        hvelF_int fun yw => ?_
      by_cases h : yw ∈ Sgood
      · rw [Set.indicator_of_mem h]
        have hcond : (if ‖yw.2‖ ≤ R1 then f t yw else 0) = f t yw := by split_ifs; rfl; exact absurd h.1 ‹_›
        rw [hcond]
        exact mul_le_mul_of_nonneg_right h.2 (hsol.nonneg t ht yw)
      · rw [Set.indicator_of_notMem h]
        refine mul_nonneg (abs_nonneg _) ?_
        split_ifs; exact hsol.nonneg t ht yw; exact le_rfl
    have hang_b : angR b ≤ angR (2 * R1) := by
      unfold angR; refine Real.sqrt_le_sqrt ?_
      have : b ^ 2 ≤ (2 * R1) ^ 2 := by rw [← sq_abs b]; nlinarith [abs_nonneg b]
      linarith
    have h1 : c1 * angR b ≤ c1 * angR (2 * R1) :=
      mul_le_mul_of_nonneg_left hang_b (le_of_lt hc1_pos)
    have h2 : c1 * angR (2 * R1) ≤ κ * m0 / 2 := by
      have hpos : 0 < angR (2 * R1) := angR_pos (2 * R1)
      have := mul_le_mul_of_nonneg_right hc1_le1 (le_of_lt hpos)
      have heq : κ * m0 / (2 * angR (2 * R1)) * angR (2 * R1) = κ * m0 / 2 := by field_simp
      linarith
    nlinarith
  · have hb' : 2 * R1 < |b| := lt_of_not_ge hb
    have hle : (|b| / 2) * ∫ yw in {yw : Torus1 × Vec3 | ‖yw.2‖ ≤ R1}, f t yw ≤
        ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0) := by
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator hB_meas]
      refine integral_mono (((hf_int t ht).const_mul (|b| / 2)).indicator hB_meas)
        hvelF_int fun yw => ?_
      by_cases h : ‖yw.2‖ ≤ R1
      · rw [Set.indicator_of_mem h]
        have hcond : (if ‖yw.2‖ ≤ R1 then f t yw else 0) = f t yw := by
          split_ifs; rfl
        rw [hcond]
        have hw0 : |yw.2 0| ≤ R1 :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le yw.2 0) h
        have hsub : |b| / 2 ≤ |yw.2 0 - b| := by
          have h1 := abs_sub_abs_le_abs_sub b (yw.2 0)
          rw [abs_sub_comm] at h1
          linarith
        exact mul_le_mul_of_nonneg_right hsub (hsol.nonneg t ht yw)
      · rw [Set.indicator_of_notMem h]
        refine mul_nonneg (abs_nonneg _) ?_
        have hcond : (if ‖yw.2‖ ≤ R1 then f t yw else 0) = 0 := by
          split_ifs; rfl
        rw [hcond]
    have hang_le : angR b ≤ Real.sqrt 2 * |b| := by
      have hsq : angR b ^ 2 ≤ (Real.sqrt 2 * |b|) ^ 2 := by
        rw [angR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
        have : 1 ≤ b ^ 2 := by rw [← sq_abs b]; nlinarith
        linarith
      have hpos1 : 0 ≤ angR b := le_of_lt (angR_pos b)
      have hpos2 : 0 ≤ Real.sqrt 2 * |b| := by positivity
      nlinarith
    have h1 : c1 * angR b ≤ (m0 / (4 * Real.sqrt 2)) * (Real.sqrt 2 * |b|) :=
      mul_le_mul hc1_le2 hang_le (le_of_lt (angR_pos b)) (by positivity)
    have h2 : (m0 / (4 * Real.sqrt 2)) * (Real.sqrt 2 * |b|) = (|b| / 2) * (m0 / 2) := by
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp; ring
    nlinarith

set_option maxHeartbeats 400000 in
/-- Fubini assembly for `lem_loss`: for a.e. `(x, v) ∈ Torus1 × Vec3`, the collision kernel along
the characteristic is integrable on every `[0, N]` and the rational-interval flux lower bound holds. -/
private lemma lem_loss_good_ae
    {p m0 temp H0 CK R1 c1 : ℝ}
    (hp : 6 < p) (_hm0 : 0 < m0) (_htemp : 0 < temp) (_hH0 : 0 ≤ H0)
    (hCK_pos : 0 < CK) (hR1_pos : 0 < R1) (_hc1_pos : 0 < c1)
    {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hmass_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, f t yw = m0)
    (hen_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, ‖yw.2‖ ^ 2 * f t yw = 3 * m0 * temp)
    (hK_imbal : ∀ a b : ℝ, 0 ≤ a → 1 ≤ b - a →
      collisionImbalance1D f a b ≤ ENNReal.ofReal (CK * Real.sqrt (b - a) * Real.sqrt H0))
    (hf_int : ∀ t ≥ 0, Integrable (f t) volume)
    (hf_int_en : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ‖yw.2‖ ^ 2 * f t yw) volume)
    (havg_slice : ∀ t ≥ 0, ∀ b : ℝ, c1 * angR b ≤
      ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0)) :
    let F : ℝ → Torus1 × Vec3 → ℝ := fun t yw => if ‖yw.2‖ ≤ R1 then f t yw else 0
    ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      (∀ N : ℕ, (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
        ENNReal.ofReal (‖xv.2 - w‖ * f t ((shift1D t xv).1, w))) < ⊤) ∧
      (∀ q0 q1 : ℚ, (0 : ℚ) ≤ q0 → (1 : ℚ) ≤ q1 - q0 →
        c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
          (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
        ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
          ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w)) := by
  intro F
  let q : ℝ → Torus1 × Vec3 → ℝ := fun t yw => if ‖yw.2‖ ≤ R1 then Q (fun u => f t (yw.1, u)) yw.2 else 0
  have hnorm_p : Measurable (fun p : ℝ × Torus1 × Vec3 => ‖p.2.2‖) :=
    measurable_norm.comp (measurable_snd.comp measurable_snd)
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le hnorm_p measurable_const) hsol.meas measurable_const
  have hq_meas : Measurable (Function.uncurry q) :=
    Measurable.ite (measurableSet_le hnorm_p measurable_const)
      (measurable_Q_planar hsol.meas) measurable_const
  have hF_nn : ∀ t ≥ 0, ∀ yw, 0 ≤ F t yw := fun t ht yw => by
    dsimp only [F]; split_ifs; exact hsol.nonneg t ht yw; exact le_rfl
  have hf_meas_t : ∀ t : ℝ, Measurable (f t) := fun t =>
    hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hF_mom : ∃ M : ℝ, ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F t yw) volume ∧
      (∫ yw : Torus1 × Vec3, ang yw.2 * F t yw) ≤ M := by
    refine ⟨angR R1 * m0, fun t ht => ?_⟩
    have hFi : Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * F t yw) volume := by
      refine ((hf_int t ht).const_mul (angR R1)).mono'
        (((by unfold ang angR; fun_prop : Measurable fun yw : Torus1 × Vec3 => ang yw.2).mul
          (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun yw => ?_)
      have hang_nn : 0 ≤ ang yw.2 := le_of_lt (angR_pos ‖yw.2‖)
      rw [Real.norm_of_nonneg (mul_nonneg hang_nn (hF_nn t ht yw))]
      dsimp only [F]
      split_ifs with h
      · have hang : ang yw.2 ≤ angR R1 := by
          unfold ang angR; refine Real.sqrt_le_sqrt ?_; nlinarith [norm_nonneg yw.2]
        exact mul_le_mul_of_nonneg_right hang (hsol.nonneg t ht yw)
      · rw [mul_zero]; exact mul_nonneg (le_of_lt (angR_pos R1)) (hsol.nonneg t ht yw)
    refine ⟨hFi, ?_⟩
    calc ∫ yw : Torus1 × Vec3, ang yw.2 * F t yw
        ≤ ∫ yw : Torus1 × Vec3, angR R1 * f t yw := by
          refine integral_mono hFi ((hf_int t ht).const_mul (angR R1)) fun yw => ?_
          dsimp only [F]
          split_ifs with h
          · have hang : ang yw.2 ≤ angR R1 := by
              unfold ang angR; refine Real.sqrt_le_sqrt ?_; nlinarith [norm_nonneg yw.2]
            exact mul_le_mul_of_nonneg_right hang (hsol.nonneg t ht yw)
          · rw [mul_zero]; exact mul_nonneg (le_of_lt (angR_pos R1)) (hsol.nonneg t ht yw)
      _ = angR R1 * m0 := by rw [integral_const_mul, hmass_t t ht]
  have hq_lintegral_le : ∀ a b : ℝ, 0 ≤ a → 1 ≤ b - a →
      (∫⁻ t in Icc a b, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q t yw|) ≤
        ENNReal.ofReal (CK * Real.sqrt (b - a) * Real.sqrt H0) := by
    intro a b ha hba
    have hab : a ≤ b := by linarith
    calc (∫⁻ t in Icc a b, ∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal |q t yw|)
        ≤ ∫⁻ t in Icc a b, ∫⁻ yw : Torus1 × Vec3,
            ENNReal.ofReal |Q (fun u => f t (yw.1, u)) yw.2| := by
          refine lintegral_mono fun t => lintegral_mono fun yw => ENNReal.ofReal_le_ofReal ?_
          dsimp only [q]; split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _
      _ ≤ collisionImbalance1D f a b := lintegral_abs_Q_le_collisionImbalance hp hsol ha hab
      _ ≤ ENNReal.ofReal (CK * Real.sqrt (b - a) * Real.sqrt H0) := hK_imbal a b ha hba
  have hq_int : ∀ T ≥ 0, IntegrableOn (Function.uncurry q) (Icc (0 : ℝ) T ×ˢ univ) volume := by
    intro T hT
    have hT1 : 1 ≤ max 1 T - 0 := by simp
    have hsub : Icc (0 : ℝ) T ×ˢ (univ : Set (Torus1 × Vec3)) ⊆ Icc (0 : ℝ) (max 1 T) ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right (le_max_right _ _)) Subset.rfl
    refine IntegrableOn.mono_set ?_ hsub
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine ⟨hq_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [MeasureTheory.lintegral_prod
      (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal ‖Function.uncurry q p‖)
      (ENNReal.measurable_ofReal.comp hq_meas.norm).aemeasurable]
    simp_rw [Function.uncurry, Real.norm_eq_abs]
    exact lt_of_le_of_lt (hq_lintegral_le 0 (max 1 T) le_rfl hT1) ENNReal.ofReal_lt_top
  have hmild_F : ∀ᵐ yw : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
      IntervalIntegrable (fun s => q s (shift1D s yw)) volume 0 t ∧
      F t (shift1D t yw) = F 0 yw + ∫ s in (0 : ℝ)..t, q s (shift1D s yw) := by
    filter_upwards [hsol.mild_eq] with yw hyw t ht
    by_cases h : ‖yw.2‖ ≤ R1
    · have hF_eq : ∀ s : ℝ, F s (shift1D s yw) = f s (shift1D s yw) := fun s => by
        dsimp only [F, shift1D]; split_ifs; rfl
      have hq_eq : ∀ s : ℝ, q s (shift1D s yw) = Q (fun u => f s ((shift1D s yw).1, u)) yw.2 :=
        fun s => by dsimp only [q, shift1D]; split_ifs; rfl
      have hF0 : F 0 yw = f 0 yw := by dsimp only [F]; split_ifs; rfl
      simp_rw [hF_eq, hq_eq, hF0]
      exact hyw t ht
    · have hF_eq : ∀ s : ℝ, F s (shift1D s yw) = 0 := fun s => by
        dsimp only [F, shift1D]; split_ifs; rfl
      have hq_eq : ∀ s : ℝ, q s (shift1D s yw) = 0 := fun s => by
        dsimp only [q, shift1D]; split_ifs; rfl
      simp_rw [hF_eq, hq_eq]
      exact ⟨intervalIntegrable_const, by simp [F, h]⟩
  -- Measurability of `Good`
  let Good : Set (Torus1 × Vec3) :=
    {xv : Torus1 × Vec3 |
      (∀ N : ℕ, (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
        ENNReal.ofReal (‖xv.2 - w‖ * f t ((shift1D t xv).1, w))) < ⊤) ∧
      (∀ q0 q1 : ℚ, (0 : ℚ) ≤ q0 → (1 : ℚ) ≤ q1 - q0 →
        c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
          (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
        ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
          ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w))}
  have hproj0 : Measurable (fun v : Vec3 => v 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable
  have hGood_meas : MeasurableSet Good := by
    have hm1 : MeasurableSet {xv : Torus1 × Vec3 | ∀ N : ℕ,
        (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
          ENNReal.ofReal (‖xv.2 - w‖ * f t ((shift1D t xv).1, w))) < ⊤} := by
      have hEq : {xv : Torus1 × Vec3 | ∀ N : ℕ,
          (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
            ENNReal.ofReal (‖xv.2 - w‖ * f t ((shift1D t xv).1, w))) < ⊤} =
          ⋂ N : ℕ, {xv : Torus1 × Vec3 |
            (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
              ENNReal.ofReal (‖xv.2 - w‖ * f t ((shift1D t xv).1, w))) < ⊤} := by
        ext xv; simp
      rw [hEq]
      refine MeasurableSet.iInter fun N => ?_
      have harg : Measurable (fun q : (ℝ × (Torus1 × Vec3)) × Vec3 =>
          (q.1.1, ((shift1D q.1.1 q.1.2).1, q.2))) :=
        (measurable_fst.comp measurable_fst).prodMk
          (((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
            (measurable_coe_torus1.comp
              ((measurable_fst.comp measurable_fst).mul
                (hproj0.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).prodMk
            measurable_snd)
      have hnorm : Measurable (fun q : (ℝ × (Torus1 × Vec3)) × Vec3 => ‖q.1.2.2 - q.2‖) :=
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).norm
      have hinner : Measurable (fun p : ℝ × (Torus1 × Vec3) =>
          ∫⁻ w : Vec3, ENNReal.ofReal (‖p.2.2 - w‖ * f p.1 ((shift1D p.1 p.2).1, w))) :=
        (ENNReal.measurable_ofReal.comp (hnorm.mul (hsol.meas.comp harg))).lintegral_prod_right'
      exact measurableSet_lt
        (hinner.lintegral_prod_left' (μ := volume.restrict (Icc (0 : ℝ) (N : ℝ)))) measurable_const
    have hm2 : MeasurableSet {xv : Torus1 × Vec3 | ∀ q0 q1 : ℚ, (0 : ℚ) ≤ q0 → (1 : ℚ) ≤ q1 - q0 →
        c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
          (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
        ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
          ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w)} := by
      have hEq : {xv : Torus1 × Vec3 | ∀ q0 q1 : ℚ, (0 : ℚ) ≤ q0 → (1 : ℚ) ≤ q1 - q0 →
          c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
            (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
          ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
            ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w)} =
          ⋂ q0 : ℚ, ⋂ q1 : ℚ, ⋂ (_ : (0 : ℚ) ≤ q0), ⋂ (_ : (1 : ℚ) ≤ q1 - q0),
            {xv : Torus1 × Vec3 |
              c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
                (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
              ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
                ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w)} := by
        ext xv; simp
      rw [hEq]
      refine MeasurableSet.iInter fun q0 => MeasurableSet.iInter fun q1 =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
      have hL_meas : Measurable (fun xv : Torus1 × Vec3 =>
          c1 * angR (xv.2 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
            (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0) :=
        (((measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.add ((hproj0.comp measurable_snd).pow_const 2)))).mul
          measurable_const).sub measurable_const).sub measurable_const
      have hF_arg : Measurable (fun q : ((Torus1 × Vec3) × ℝ) × Vec3 =>
          (q.1.2, (q.1.1.1 + ((q.1.1.2 0 * q.1.2 : ℝ) : Torus1), q.2))) :=
        (measurable_snd.comp measurable_fst).prodMk
          (((measurable_fst.comp (measurable_fst.comp measurable_fst)).add
            (measurable_coe_torus1.comp
              ((hproj0.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
                (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)
      have hdiff0 : Measurable (fun q : ((Torus1 × Vec3) × ℝ) × Vec3 => |q.2 0 - q.1.1.2 0|) :=
        continuous_abs.measurable.comp
          ((hproj0.comp measurable_snd).sub
            (hproj0.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
      have hinner : Measurable (fun p : (Torus1 × Vec3) × ℝ =>
          ∫ w : Vec3, |w 0 - p.1.2 0| * F p.2 (p.1.1 + ((p.1.2 0 * p.2 : ℝ) : Torus1), w)) :=
        ((hdiff0.mul (hF_meas.comp hF_arg)).stronglyMeasurable.integral_prod_right).measurable
      have hR_meas : Measurable (fun xv : Torus1 × Vec3 =>
          ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
            ∫ w : Vec3, |w 0 - xv.2 0| * F t (xv.1 + ((xv.2 0 * t : ℝ) : Torus1), w)) :=
        (hinner.stronglyMeasurable.integral_prod_right).measurable
      exact measurableSet_le hL_meas hR_meas
    exact hm1.inter hm2
  -- Show for EVERY `v : Vec3`, a.e. `x : Torus1` satisfies `(x, v) ∈ Good`!
  have hswap : ∀ᵐ vx : Vec3 × Torus1 ∂((volume : Measure Vec3).prod (volume : Measure Torus1)),
      vx.swap ∈ Good := by
    rw [Measure.ae_prod_iff_ae_ae (hGood_meas.preimage measurable_swap)]
    refine Eventually.of_forall fun v => ?_
    have hae_fin : ∀ᵐ x : Torus1 ∂volume, ∀ N : ℕ,
        (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
          ENNReal.ofReal (‖v - w‖ * f t ((shift1D t (x, v)).1, w))) < ⊤ := by
      rw [ae_all_iff]
      intro N
      have harg_xt : Measurable (fun q : (Torus1 × ℝ) × Vec3 =>
          (q.1.2, (q.1.1 + ((q.1.2 * v 0 : ℝ) : Torus1), q.2))) :=
        (measurable_snd.comp measurable_fst).prodMk
          (((measurable_fst.comp measurable_fst).add
            (measurable_coe_torus1.comp ((measurable_snd.comp measurable_fst).mul measurable_const))).prodMk
            measurable_snd)
      have hm_xt : Measurable (fun p : Torus1 × ℝ => ∫⁻ w : Vec3,
          ENNReal.ofReal (‖v - w‖ * f p.2 (p.1 + ((p.2 * v 0 : ℝ) : Torus1), w))) :=
        (ENNReal.measurable_ofReal.comp
          (((measurable_const.sub measurable_snd).norm).mul (hsol.meas.comp harg_xt))).lintegral_prod_right'
      have htot : (∫⁻ x : Torus1, ∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
          ENNReal.ofReal (‖v - w‖ * f t (x + ((t * v 0 : ℝ) : Torus1), w))) < ⊤ := by
        rw [lintegral_lintegral_swap hm_xt.aemeasurable]
        calc (∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ x : Torus1, ∫⁻ w : Vec3,
                ENNReal.ofReal (‖v - w‖ * f t (x + ((t * v 0 : ℝ) : Torus1), w)))
            ≤ ∫⁻ _ in Icc (0 : ℝ) (N : ℝ),
                ENNReal.ofReal ((1 + ‖v‖) * (m0 + 3 * m0 * temp)) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              have htr : (∫⁻ x : Torus1, ∫⁻ w : Vec3,
                  ENNReal.ofReal (‖v - w‖ * f t (x + ((t * v 0 : ℝ) : Torus1), w))) =
                ∫⁻ y : Torus1, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * f t (y, w)) :=
                (measurePreserving_add_right (volume : Measure Torus1) ((t * v 0 : ℝ) : Torus1)).lintegral_comp_emb
                  (MeasurableEquiv.addRight _).measurableEmbedding
                  (fun y : Torus1 => ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * f t (y, w)))
              rw [htr, ← MeasureTheory.lintegral_prod
                (fun yw : Torus1 × Vec3 => ENNReal.ofReal (‖v - yw.2‖ * f t yw))
                (ENNReal.measurable_ofReal.comp
                  (((measurable_const.sub measurable_snd).norm).mul (hf_meas_t t))).aemeasurable,
                ← Measure.volume_eq_prod]
              have hdom_t : Integrable (fun yw : Torus1 × Vec3 =>
                  (1 + ‖v‖) * (f t yw + ‖yw.2‖ ^ 2 * f t yw)) volume :=
                ((hf_int t ht.1).add (hf_int_en t ht.1)).const_mul (1 + ‖v‖)
              calc (∫⁻ yw : Torus1 × Vec3, ENNReal.ofReal (‖v - yw.2‖ * f t yw))
                  ≤ ∫⁻ yw : Torus1 × Vec3,
                      ENNReal.ofReal ((1 + ‖v‖) * (f t yw + ‖yw.2‖ ^ 2 * f t yw)) := by
                    refine lintegral_mono fun yw => ENNReal.ofReal_le_ofReal ?_
                    have hnw : ‖v - yw.2‖ ≤ (1 + ‖v‖) * (1 + ‖yw.2‖ ^ 2) := by
                      have h1 : ‖v - yw.2‖ ≤ ‖v‖ + ‖yw.2‖ := norm_sub_le v yw.2
                      have h2 : ‖yw.2‖ ≤ 1 + ‖yw.2‖ ^ 2 := by nlinarith [sq_nonneg (‖yw.2‖ - 1)]
                      nlinarith [norm_nonneg v, sq_nonneg ‖yw.2‖]
                    have := mul_le_mul_of_nonneg_right hnw (hsol.nonneg t ht.1 yw)
                    linarith
                _ = ENNReal.ofReal (∫ yw : Torus1 × Vec3,
                      (1 + ‖v‖) * (f t yw + ‖yw.2‖ ^ 2 * f t yw)) :=
                    (ofReal_integral_eq_lintegral_ofReal hdom_t
                      (Eventually.of_forall fun yw => by
                        have := hsol.nonneg t ht.1 yw; positivity)).symm
                _ = ENNReal.ofReal ((1 + ‖v‖) * (m0 + 3 * m0 * temp)) := by
                    rw [integral_const_mul, integral_add (hf_int t ht.1) (hf_int_en t ht.1),
                      hmass_t t ht.1, hen_t t ht.1]
          _ = ENNReal.ofReal ((1 + ‖v‖) * (m0 + 3 * m0 * temp)) *
                volume (Icc (0 : ℝ) (N : ℝ)) := setLIntegral_const _ _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
      exact ae_lt_top (hm_xt.lintegral_prod_right') (ne_of_lt htot)
    have hae_flux := lem_flux F q hF_meas hq_meas hF_nn hF_mom hq_int hmild_F (v 0)
    filter_upwards [hae_fin, hae_flux] with x hxfin hxflux
    refine ⟨hxfin, fun q0 q1 hq0 hq01 => ?_⟩
    have hq0R : (0 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0
    have hdiffR : (1 : ℝ) ≤ (q1 : ℝ) - (q0 : ℝ) := by exact_mod_cast hq01
    have hq01R : (q0 : ℝ) ≤ (q1 : ℝ) := by linarith
    have hfl := hxflux (q0 : ℝ) (q1 : ℝ) hq0R hq01R
    have hsup_le : sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc (q0 : ℝ) (q1 : ℝ)) ≤ m0 := by
      refine csSup_le ⟨∫ yw : Torus1 × Vec3, F (q0 : ℝ) yw, (q0 : ℝ),
        left_mem_Icc.mpr hq01R, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := le_trans hq0R ht.1
      have hF_t_int : Integrable (F t) volume :=
        (hf_int t ht0).mono' (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun yw => by
            rw [Real.norm_of_nonneg (hF_nn t ht0 yw)]
            dsimp only [F]; split_ifs; exact le_rfl; exact hsol.nonneg t ht0 yw)
      calc ∫ yw : Torus1 × Vec3, F t yw
          ≤ ∫ yw : Torus1 × Vec3, f t yw := integral_mono hF_t_int (hf_int t ht0) fun yw => by
            dsimp only [F]; split_ifs; exact le_rfl; exact hsol.nonneg t ht0 yw
        _ = m0 := hmass_t t ht0
    have hq_le : (∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw|) ≤
        CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 := by
      have hsub : Icc (q0 : ℝ) (q1 : ℝ) ×ˢ (univ : Set (Torus1 × Vec3)) ⊆ Icc (0 : ℝ) (q1 : ℝ) ×ˢ univ :=
        prod_mono (Icc_subset_Icc_left hq0R) Subset.rfl
      have hqI := (hq_int (q1 : ℝ) (le_trans hq0R hq01R)).mono_set hsub
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hqI
      have hofReal : ENNReal.ofReal (∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw|) ≤
          ENNReal.ofReal (CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0) := by
        have hqI_abs : Integrable (fun p : ℝ × Torus1 × Vec3 => |q p.1 p.2|)
            ((volume.restrict (Icc (q0 : ℝ) (q1 : ℝ))).prod volume) :=
          hqI.norm.congr (Eventually.of_forall fun p => by dsimp only [Function.uncurry]; exact Real.norm_eq_abs _)
        have h1 : (∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw|) =
            ∫ p : ℝ × Torus1 × Vec3, |q p.1 p.2| ∂((volume.restrict (Icc (q0 : ℝ) (q1 : ℝ))).prod volume) :=
          (MeasureTheory.integral_prod (fun p : ℝ × Torus1 × Vec3 => |q p.1 p.2|) hqI_abs).symm
        rw [h1, ofReal_integral_eq_lintegral_ofReal hqI_abs (Eventually.of_forall fun p => abs_nonneg _),
          MeasureTheory.lintegral_prod (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal |q p.1 p.2|)
            (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hq_meas)).aemeasurable]
        exact hq_lintegral_le (q0 : ℝ) (q1 : ℝ) hq0R hdiffR
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
    have havg_ge : c1 * angR (v 0) * ((q1 : ℝ) - (q0 : ℝ)) ≤
        ∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F t yw := by
      have hconst_int : IntegrableOn (fun _ : ℝ => c1 * angR (v 0)) (Icc (q0 : ℝ) (q1 : ℝ)) volume :=
        integrableOn_const (hs := by simp [Real.volume_Icc])
      have havg_int : IntegrableOn (fun t : ℝ => ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F t yw)
          (Icc (q0 : ℝ) (q1 : ℝ)) volume := by
        obtain ⟨MF, hMF⟩ := hF_mom
        let μI : Measure ℝ := volume.restrict (Icc (q0 : ℝ) (q1 : ℝ))
        have hm : Measurable (fun p : ℝ × Torus1 × Vec3 => |p.2.2 0 - v 0| * F p.1 p.2) :=
          (continuous_abs.measurable.comp
            ((hproj0.comp (measurable_snd.comp measurable_snd)).sub measurable_const)).mul hF_meas
        have hjoint : Integrable (fun p : ℝ × Torus1 × Vec3 => |p.2.2 0 - v 0| * F p.1 p.2)
            (μI.prod volume) := by
          refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
          rw [MeasureTheory.lintegral_prod
            (fun p : ℝ × Torus1 × Vec3 => ENNReal.ofReal ‖|p.2.2 0 - v 0| * F p.1 p.2‖)
            (ENNReal.measurable_ofReal.comp hm.norm).aemeasurable]
          calc (∫⁻ t : ℝ, ∫⁻ yw : Torus1 × Vec3,
                  ENNReal.ofReal ‖|yw.2 0 - v 0| * F t yw‖ ∂volume ∂μI)
              ≤ ∫⁻ _ : ℝ, ENNReal.ofReal ((1 + |v 0|) * MF) ∂μI := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                have ht' : 0 ≤ t := le_trans hq0R ht.1
                have hti : Integrable (fun yw : Torus1 × Vec3 => |yw.2 0 - v 0| * F t yw) volume := by
                  refine ((hMF t ht').1.const_mul (1 + |v 0|)).mono'
                    (((continuous_abs.measurable.comp ((hproj0.comp measurable_snd).sub measurable_const)).mul
                      (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
                    (Eventually.of_forall fun yw => ?_)
                  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nn t ht' yw))]
                  have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang (v 0) yw.2) (hF_nn t ht' yw)
                  linarith [mul_assoc (1 + |v 0|) (ang yw.2) (F t yw)]
                have hrew : (fun yw : Torus1 × Vec3 => ENNReal.ofReal ‖|yw.2 0 - v 0| * F t yw‖) =
                    fun yw => ENNReal.ofReal (|yw.2 0 - v 0| * F t yw) := by
                  ext yw; rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF_nn t ht' yw))]
                rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hti
                  (Eventually.of_forall fun yw => mul_nonneg (abs_nonneg _) (hF_nn t ht' yw))]
                refine ENNReal.ofReal_le_ofReal ?_
                calc ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F t yw
                    ≤ ∫ yw : Torus1 × Vec3, (1 + |v 0|) * (ang yw.2 * F t yw) := by
                      refine integral_mono hti ((hMF t ht').1.const_mul (1 + |v 0|)) fun yw => ?_
                      have := mul_le_mul_of_nonneg_right (vel_sub_le_mul_ang (v 0) yw.2) (hF_nn t ht' yw)
                      linarith [mul_assoc (1 + |v 0|) (ang yw.2) (F t yw)]
                  _ = (1 + |v 0|) * ∫ yw : Torus1 × Vec3, ang yw.2 * F t yw := integral_const_mul _ _
                  _ ≤ (1 + |v 0|) * MF := mul_le_mul_of_nonneg_left (hMF t ht').2 (by positivity)
            _ = ENNReal.ofReal ((1 + |v 0|) * MF) * μI univ := lintegral_const _
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [μI, Real.volume_Icc])
        exact hjoint.integral_prod_left
      calc c1 * angR (v 0) * ((q1 : ℝ) - (q0 : ℝ))
          = ∫ _ in Icc (q0 : ℝ) (q1 : ℝ), (c1 * angR (v 0)) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), mul_comm]
        _ ≤ ∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F t yw :=
            setIntegral_mono_on hconst_int havg_int measurableSet_Icc fun t ht =>
              havg_slice t (le_trans hq0R ht.1) (v 0)
    have habs_sub :
        -(sSup ((fun t => ∫ yw : Torus1 × Vec3, F t yw) '' Icc (q0 : ℝ) (q1 : ℝ)) +
          (1 / 2 : ℝ) * ∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw|) ≤
        (∫ t in Icc (q0 : ℝ) (q1 : ℝ),
          ∫ w : Vec3, |w 0 - v 0| * F t (x + ((v 0 * t : ℝ) : Torus1), w)) -
        (∫ t in Icc (q0 : ℝ) (q1 : ℝ),
          ∫ yw : Torus1 × Vec3, |yw.2 0 - v 0| * F t yw) := (abs_le.mp hfl).1
    have hq_half : (1 / 2 : ℝ) * (∫ t in Icc (q0 : ℝ) (q1 : ℝ), ∫ yw : Torus1 × Vec3, |q t yw|) ≤
        (1 / 2 : ℝ) * (CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0) := by linarith
    change c1 * angR (v 0) * ((q1 : ℝ) - (q0 : ℝ)) - m0 -
        (1 / 2 : ℝ) * CK * Real.sqrt ((q1 : ℝ) - (q0 : ℝ)) * Real.sqrt H0 ≤
      ∫ t in Icc (q0 : ℝ) (q1 : ℝ),
        ∫ w : Vec3, |w 0 - v 0| * F t (x + ((v 0 * t : ℝ) : Torus1), w)
    linarith
  have hmp := Measure.measurePreserving_swap (μ := (volume : Measure Torus1)) (ν := (volume : Measure Vec3))
  rw [Measure.volume_eq_prod]
  exact hmp.quasiMeasurePreserving.ae hswap

/-- Helper for Claim 2 of Lemma 3.4 (`lem_loss`): if `h ≥ 0` is integrable on bounded intervals
and `∫_s^{s+T} h ≥ c0 * T` for all `s ≥ 0, T ≥ T0`, then `∫_a^t exp(-∫_s^t h) ds ≤ T0 + 1/c0`. -/
private lemma lem_loss_exp_integral_le
    {T0 c0 : ℝ} (hT0 : 0 < T0) (hc0 : 0 < c0)
    {h : ℝ → ℝ}
    (hh_nn : ∀ τ ≥ 0, 0 ≤ h τ)
    (hh_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntegrableOn h (Icc a b) volume)
    (hh_low : ∀ a T : ℝ, 0 ≤ a → T0 ≤ T → c0 * T ≤ ∫ τ in Icc a (a + T), h τ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (∫ s in Icc a t, Real.exp (-(∫ τ in Icc s t, h τ))) ≤ T0 + 1 / c0 := by
  let g : ℝ → ℝ := fun s => Real.exp (-(∫ τ in Icc s t, h τ))
  have hg_le1 : ∀ s ∈ Icc a t, g s ≤ 1 := by
    intro s hs
    dsimp only [g]
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ ∫ τ in Icc s t, h τ :=
      setIntegral_nonneg measurableSet_Icc fun τ hτ => hh_nn τ (le_trans ha (le_trans hs.1 hτ.1))
    linarith
  have hg_cont : ContinuousOn g (Icc a t) := by
    have hprim : ContinuousOn (fun s : ℝ => ∫ τ in a..s, h τ) (Icc a t) := by
      have hi : IntegrableOn h (uIcc a t) volume := by
        rw [uIcc_of_le hat]; exact hh_int a t ha hat
      have hc := intervalIntegral.continuousOn_primitive_interval hi
      rwa [uIcc_of_le hat] at hc
    have heq : EqOn g (fun s => Real.exp (-((∫ τ in a..t, h τ) - ∫ τ in a..s, h τ))) (Icc a t) := by
      intro s hs
      dsimp only [g]
      congr 2
      have hi1 : IntervalIntegrable h volume a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hh_int a s ha hs.1)
      have hi2 : IntervalIntegrable h volume s t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr (hh_int s t (le_trans ha hs.1) hs.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
      linarith
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hprim).neg).congr heq
  have hg_int : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ t → IntegrableOn g (Icc c d) volume :=
    fun c d hac _ hdt => (hg_cont.mono (Icc_subset_Icc hac hdt)).integrableOn_Icc
  by_cases hshort : t - a ≤ T0
  · calc ∫ s in Icc a t, g s
        ≤ ∫ _ in Icc a t, (1 : ℝ) :=
          setIntegral_mono_on (hg_int a t le_rfl hat le_rfl)
            (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc hg_le1
      _ = t - a := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), mul_one]
      _ ≤ T0 := hshort
      _ ≤ T0 + 1 / c0 := by linarith [show 0 < 1 / c0 by positivity]
  · have hlong : T0 < t - a := lt_of_not_ge hshort
    let m : ℝ := t - T0
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmt : m ≤ t := by dsimp [m]; linarith
    have hunion : Icc a t = Icc a m ∪ Ioc m t := (Icc_union_Ioc_eq_Icc ham hmt).symm
    have hdisj : Disjoint (Icc a m) (Ioc m t) :=
      Set.disjoint_iff.mpr fun s ⟨h1, h2⟩ => not_lt_of_ge h1.2 h2.1
    have hsplit : (∫ s in Icc a t, g s) = (∫ s in Icc a m, g s) + ∫ s in Icc m t, g s := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hg_int a m le_rfl ham hmt) ((hg_int m t ham hmt le_rfl).mono_set Ioc_subset_Icc_self),
        MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume) (f := g) (x := m) (y := t)]
    have hpiece2 : ∫ s in Icc m t, g s ≤ T0 := by
      calc ∫ s in Icc m t, g s
          ≤ ∫ _ in Icc m t, (1 : ℝ) :=
            setIntegral_mono_on (hg_int m t ham hmt le_rfl)
              (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc (fun s hs => hg_le1 s ⟨le_trans ham hs.1, hs.2⟩)
        _ = t - m := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), mul_one]
        _ = T0 := by dsimp [m]; ring
    have hpiece1 : ∫ s in Icc a m, g s ≤ 1 / c0 := by
      have hexp_int : IntegrableOn (fun s : ℝ => Real.exp (-c0 * (t - s))) (Icc a m) volume :=
        (by fun_prop : Continuous fun s : ℝ => Real.exp (-c0 * (t - s))).integrableOn_Icc
      have hle : ∫ s in Icc a m, g s ≤ ∫ s in Icc a m, Real.exp (-c0 * (t - s)) := by
        refine setIntegral_mono_on (hg_int a m le_rfl ham hmt) hexp_int measurableSet_Icc fun s hs => ?_
        dsimp only [g]
        refine Real.exp_le_exp.mpr ?_
        have hts : T0 ≤ t - s := by dsimp [m] at hs; linarith [hs.2]
        have hc := hh_low s (t - s) (le_trans ha hs.1) hts
        rw [add_sub_cancel] at hc
        linarith
      have heval : ∫ s in Icc a m, Real.exp (-c0 * (t - s)) =
          (Real.exp (-c0 * (t - m)) - Real.exp (-c0 * (t - a))) / c0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ham]
        have hderiv : ∀ s ∈ uIcc a m,
            HasDerivAt (fun r : ℝ => Real.exp (-c0 * (t - r)) / c0) (Real.exp (-c0 * (t - s))) s := by
          intro s _
          have hlin : HasDerivAt (fun r : ℝ => -c0 * (t - r)) c0 s := by
            have h1 : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
              simpa using (hasDerivAt_id s).const_sub t
            convert h1.const_mul (-c0) using 1; ring
          convert hlin.exp.div_const c0 using 1
          field_simp [ne_of_gt hc0]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun s : ℝ => Real.exp (-c0 * (t - s))).intervalIntegrable a m)]
        ring
      rw [heval] at hle
      have hexp1 : Real.exp (-c0 * (t - m)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hc0, hmt])
      have hexp2 : 0 ≤ Real.exp (-c0 * (t - a)) := le_of_lt (Real.exp_pos _)
      exact le_trans hle (div_le_div_of_nonneg_right (by linarith) (le_of_lt hc0))
    linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 3.4 (`lem:loss`, Loss along characteristics):**
There are `T₀ ≥ 1`, `c₀ > 0`, and `C₄ > 0` depending only on `p, H₀, m₀, temp` such that for every
mild planar solution `f` with mean velocity `0`, moments `(m₀, 0, temp)`, and `H(f₀ | M) ≤ H₀`,
for a.e. `(x, v) ∈ 𝕋 × ℝ³`:
1. `∫_a^{a + T} ν_f(t, x + t v₁, v) dt ≥ c₀ ⟨v⟩ T` for all `a ≥ 0` and `T ≥ T₀`;
2. `∫_a^t exp(-∫_s^t ν_f(τ, x + τ v₁, v) dτ) ds ≤ C₄` for all `0 ≤ a ≤ t`. -/
theorem lem_loss
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (p m0 temp H0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0) :
    ∃ (T0 c0 C4 : ℝ), 1 ≤ T0 ∧ 0 < c0 ∧ 0 < C4 ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 0 temp →
        relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0 →
        ∀ᵐ xv : Torus1 × Vec3 ∂volume,
          (∀ a T : ℝ, 0 ≤ a → T0 ≤ T →
            c0 * ang xv.2 * T ≤
              ∫ t in Icc a (a + T), nu (fun w => f t ((shift1D t xv).1, w)) xv.2) ∧
          (∀ a t : ℝ, 0 ≤ a → a ≤ t →
            (∫ s in Icc a t,
              Real.exp (-(∫ τ in Icc s t,
                nu (fun w => f τ ((shift1D τ xv).1, w)) xv.2))) ≤ C4) := by
  obtain ⟨CK, hCK_pos, hK⟩ := lem_K hZ2 hZ4 p m0 temp H0 hp hm0 htemp hH0
  let R1 : ℝ := max 1 (Real.sqrt (12 * temp))
  have hR1_ge1 : 1 ≤ R1 := le_max_left _ _
  have hR1_pos : 0 < R1 := by linarith
  have hR1_sq : 12 * temp ≤ R1 ^ 2 := by
    have h1 : Real.sqrt (12 * temp) ≤ R1 := le_max_right _ _
    have h2 : Real.sqrt (12 * temp) ^ 2 ≤ R1 ^ 2 := by nlinarith [Real.sqrt_nonneg (12 * temp)]
    rwa [Real.sq_sqrt (by positivity)] at h2
  let Mmax : ℝ := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hMmax_pos : 0 < Mmax := by dsimp [Mmax]; positivity
  let A : ℝ := max (Real.exp 2) (Real.exp (16 * (H0 + 1) / m0))
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  have hlogA_ge2 : 2 ≤ Real.log A := by
    have h1 := Real.log_le_log (Real.exp_pos 2) (le_max_left (Real.exp 2) (Real.exp (16 * (H0 + 1) / m0)))
    rwa [Real.log_exp] at h1
  have hlogA_ge : 16 * (H0 + 1) / m0 ≤ Real.log A := by
    have h1 := Real.log_le_log (Real.exp_pos (16 * (H0 + 1) / m0))
      (le_max_right (Real.exp 2) (Real.exp (16 * (H0 + 1) / m0)))
    rwa [Real.log_exp] at h1
  have hH0_div_logA : (2 / Real.log A) * H0 ≤ m0 / 8 := by
    have hlogA_pos : 0 < Real.log A := by linarith
    have h1 : 16 * (H0 + 1) ≤ m0 * Real.log A := by
      have := (div_le_iff₀ hm0).mp hlogA_ge; linarith
    have h2 : 2 * H0 / Real.log A ≤ m0 / 8 := by
      rw [div_le_div_iff₀ hlogA_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    linarith [mul_div_right_comm (2 : ℝ) H0 (Real.log A)]
  let κ : ℝ := min (1 / 2) (m0 / (64 * A * Mmax * R1 ^ 2 + 1))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_slab : A * Mmax * (8 * R1 ^ 2 * κ) ≤ m0 / 8 := by
    have hκ_le : κ ≤ m0 / (64 * A * Mmax * R1 ^ 2 + 1) := min_le_right _ _
    have hden : 0 < 64 * A * Mmax * R1 ^ 2 + 1 := by positivity
    have h1 : κ * (64 * A * Mmax * R1 ^ 2 + 1) ≤ m0 := (le_div_iff₀ hden).mp hκ_le
    nlinarith [hκ_pos]
  let c1 : ℝ := min (κ * m0 / (2 * angR (2 * R1))) (m0 / (4 * Real.sqrt 2))
  have hc1_pos : 0 < c1 := lt_min (by have := angR_pos (2 * R1); positivity) (by positivity)
  let T0 : ℝ := max 2 (max (4 * m0 / c1) ((2 * CK * Real.sqrt H0 / c1) ^ 2))
  have hT0_ge2 : 2 ≤ T0 := le_max_left _ _
  have hT0_ge1 : 1 ≤ T0 := by linarith
  let c0 : ℝ := min (c1 / (2 * angR (2 * R1))) (c1 / (4 * Real.sqrt 2 * (1 + R1)))
  have hc0_pos : 0 < c0 :=
    lt_min (by have := angR_pos (2 * R1); positivity) (by positivity)
  let C4 : ℝ := T0 + 1 / c0
  have hC4_pos : 0 < C4 := by
    dsimp [C4]
    have hT0_pos : 0 < T0 := by linarith
    positivity
  refine ⟨T0, c0, C4, hT0_ge1, hc0_pos, hC4_pos, ?_⟩
  intro f hsol hdat hH0_le
  obtain ⟨hH_cons, hH_ent⟩ := lem_H hZ4 hsol hdat
  have hf_meas_t : ∀ t : ℝ, Measurable (f t) := fun t =>
    hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hf_int_ang2 : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 ^ 2 * f t yw) volume := by
    intro t ht
    obtain ⟨Mt, hMt_nn, hMt⟩ := hsol.bounded_on_Icc t ht
    have hbd := hMt t (right_mem_Icc.mpr ht)
    have hdom : Integrable (fun yw : Torus1 × Vec3 => Mt * ang yw.2 ^ (-(p - 2))) volume := by
      rw [Measure.volume_eq_prod]
      exact (integrable_const Mt).mul_prod (integrable_ang_rpow_neg (by linarith))
    refine hdom.mono'
      (((by unfold ang angR; fun_prop : Measurable fun yw : Torus1 × Vec3 => ang yw.2 ^ 2).mul
        (hf_meas_t t)).aestronglyMeasurable) ?_
    filter_upwards [ae_le_essSup (μ := volume)
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f t xv|))] with yw hyw
    have hreal : ang yw.2 ^ p * f t yw ≤ Mt := by
      have := (ENNReal.ofReal_le_ofReal_iff hMt_nn).mp (le_trans hyw hbd)
      rwa [abs_of_nonneg (hsol.nonneg t ht yw)] at this
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hsol.nonneg t ht yw))]
    have hang_pos : 0 < ang yw.2 := angR_pos ‖yw.2‖
    have hpow : ang yw.2 ^ (-(p - 2)) = ang yw.2 ^ 2 * (ang yw.2 ^ p)⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hang_pos), ← Real.rpow_two, ← Real.rpow_add hang_pos]
      congr 1; ring
    rw [hpow, ← mul_assoc, mul_comm Mt (ang yw.2 ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
    linarith [mul_comm (f t yw) (ang yw.2 ^ p)]
  have hf_int : ∀ t ≥ 0, Integrable (f t) volume := by
    intro t ht
    refine (hf_int_ang2 t ht).mono' (hf_meas_t t).aestronglyMeasurable (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (hsol.nonneg t ht yw)]
    have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
    have h2 : 1 ≤ ang yw.2 ^ 2 := by nlinarith
    nlinarith [hsol.nonneg t ht yw]
  have hf_int_ang : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ang yw.2 * f t yw) volume := by
    intro t ht
    refine (hf_int_ang2 t ht).mono'
      (((by unfold ang angR; fun_prop : Measurable fun yw : Torus1 × Vec3 => ang yw.2).mul
        (hf_meas_t t)).aestronglyMeasurable) (Eventually.of_forall fun yw => ?_)
    have hang_nn : 0 ≤ ang yw.2 := le_of_lt (angR_pos ‖yw.2‖)
    rw [Real.norm_of_nonneg (mul_nonneg hang_nn (hsol.nonneg t ht yw))]
    have h1 : 1 ≤ ang yw.2 := one_le_angR ‖yw.2‖
    have h2 : ang yw.2 ≤ ang yw.2 ^ 2 := by nlinarith
    nlinarith [hsol.nonneg t ht yw]
  have hf_int_en : ∀ t ≥ 0, Integrable (fun yw : Torus1 × Vec3 => ‖yw.2‖ ^ 2 * f t yw) volume := by
    intro t ht
    refine (hf_int_ang2 t ht).mono'
      (((measurable_norm.comp measurable_snd).pow_const 2 |>.mul (hf_meas_t t)).aestronglyMeasurable)
      (Eventually.of_forall fun yw => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hsol.nonneg t ht yw))]
    have hsq := ang_sq yw.2
    nlinarith [hsol.nonneg t ht yw]
  have hmass_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, f t yw = m0 := fun t ht => (hH_cons t ht).1
  have hen_t : ∀ t ≥ 0, ∫ yw : Torus1 × Vec3, ‖yw.2‖ ^ 2 * f t yw = 3 * m0 * temp := by
    intro t ht
    have h := (hH_cons t ht).2.2.1
    unfold energy1D at h
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
    linarith
  have hH_t_le : ∀ t ≥ 0, relEntropy1D (f t) (maxwellian m0 0 temp) ≤ H0 := by
    intro t ht
    have h2 : ENNReal.ofReal (relEntropy1D (f t) (maxwellian m0 0 temp)) ≤
        ENNReal.ofReal (relEntropy1D (f 0) (maxwellian m0 0 temp)) :=
      le_trans le_self_add (hH_ent 0 t le_rfl ht)
    have h0_nn : 0 ≤ relEntropy1D (f 0) (maxwellian m0 0 temp) := (hH_cons 0 le_rfl).2.2.2
    exact le_trans ((ENNReal.ofReal_le_ofReal_iff h0_nn).mp h2) hH0_le
  have hK_imbal : ∀ a b : ℝ, 0 ≤ a → 1 ≤ b - a →
      collisionImbalance1D f a b ≤ ENNReal.ofReal (CK * Real.sqrt (b - a) * Real.sqrt H0) := by
    intro a b ha hba
    have hD : (∫⁻ s in Icc a b, dissipation1D (f s)) ≤ ENNReal.ofReal H0 :=
      le_trans (le_trans le_add_self (hH_ent a b ha (by linarith)))
        (ENNReal.ofReal_le_ofReal (hH_t_le a ha))
    calc collisionImbalance1D f a b
        ≤ ENNReal.ofReal (CK * Real.sqrt (b - a)) *
            (∫⁻ t in Icc a b, dissipation1D (f t)) ^ (1 / 2 : ℝ) :=
          (hK f hsol hdat hH0_le a b ha hba).2
      _ ≤ ENNReal.ofReal (CK * Real.sqrt (b - a)) * (ENNReal.ofReal H0) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal (CK * Real.sqrt (b - a) * Real.sqrt H0) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hH0 (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow]
  have havg_slice : ∀ t ≥ 0, ∀ b : ℝ, c1 * angR b ≤
      ∫ yw : Torus1 × Vec3, |yw.2 0 - b| * (if ‖yw.2‖ ≤ R1 then f t yw else 0) :=
    fun t ht b => lem_loss_avg_lower hp hm0 htemp hR1_ge1 hR1_sq hA_pos hlogA_ge2 hH0_div_logA
      hκ_pos hκ_slab hc1_pos (min_le_left _ _) (min_le_right _ _)
      hsol hmass_t hen_t hH_t_le hf_int hf_int_ang hf_int_en hf_int_ang2 ht b
  have hGood_ae := lem_loss_good_ae hp hm0 htemp hH0 hCK_pos hR1_pos hc1_pos
    hsol hmass_t hen_t hK_imbal hf_int hf_int_en havg_slice
  let F : ℝ → Torus1 × Vec3 → ℝ := fun t yw => if ‖yw.2‖ ≤ R1 then f t yw else 0
  have hF_nn : ∀ t ≥ 0, ∀ yw, 0 ≤ F t yw := fun t ht yw => by
    dsimp only [F]; split_ifs; exact hsol.nonneg t ht yw; exact le_rfl
  filter_upwards [hGood_ae] with xv hxv
  rcases xv with ⟨x, v⟩
  have hnu_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntegrableOn (fun t : ℝ => nu (fun w => f t ((shift1D t (x, v)).1, w)) v)
        (Icc a b) volume := by
    intro a b ha hab
    obtain ⟨N, hN⟩ := exists_nat_gt b
    have hfinN := hxv.1 N
    have hm_nu : Measurable (fun t : ℝ => nu (fun w => f t ((shift1D t (x, v)).1, w)) v) := by
      unfold nu
      have harg : Measurable (fun q : ℝ × Vec3 => (q.1, ((shift1D q.1 (x, v)).1, q.2))) :=
        measurable_fst.prodMk
          ((measurable_const.add
            (measurable_coe_torus1.comp (measurable_fst.mul measurable_const))).prodMk measurable_snd)
      exact (((measurable_const.sub measurable_snd).norm).mul
        (hsol.meas.comp harg)).stronglyMeasurable.integral_prod_right.measurable
    refine ⟨hm_nu.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    have hle_N : (∫⁻ t in Icc a b, ENNReal.ofReal ‖nu (fun w => f t ((shift1D t (x, v)).1, w)) v‖) ≤
        ∫⁻ t in Icc (0 : ℝ) (N : ℝ), ∫⁻ w : Vec3,
          ENNReal.ofReal (‖v - w‖ * f t ((shift1D t (x, v)).1, w)) := by
      refine le_trans ?_ (lintegral_mono_set (Icc_subset_Icc ha (le_of_lt hN)))
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hnu_nn : 0 ≤ nu (fun w => f t ((shift1D t (x, v)).1, w)) v :=
        integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg t (le_trans ha ht.1) _)
      rw [Real.norm_of_nonneg hnu_nn]
      unfold nu
      by_cases hi : Integrable (fun w : Vec3 => ‖v - w‖ * f t ((shift1D t (x, v)).1, w)) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg t (le_trans ha ht.1) _))]
      · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
    exact lt_of_le_of_lt hle_N hfinN
  -- Claim 1
  have hclaim1 : ∀ a T : ℝ, 0 ≤ a → T0 ≤ T →
      c0 * ang v * T ≤
        ∫ t in Icc a (a + T), nu (fun w => f t ((shift1D t (x, v)).1, w)) v := by
    intro a T ha hT
    have hT2 : 2 ≤ T := le_trans hT0_ge2 hT
    have hT_pos : 0 < T := by linarith
    let ρ : ℝ := if ‖v‖ ≤ 2 * R1 then 1 else ‖v‖ / (2 * (1 + R1) * angR (v 0))
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]; split_ifs with hv
      · norm_num
      · have hv_pos : 0 < ‖v‖ := by linarith [lt_of_not_ge hv]
        have hang_pos : 0 < angR (v 0) := angR_pos (v 0)
        positivity
    have hρ_pw : ∀ (t : ℝ) (ht : 0 ≤ t) (w : Vec3),
        ρ * (|w 0 - v 0| * F t (x + ((v 0 * t : ℝ) : Torus1), w)) ≤
          ‖v - w‖ * f t ((shift1D t (x, v)).1, w) := by
      intro t ht w
      have hshift_eq : (shift1D t (x, v)).1 = x + ((v 0 * t : ℝ) : Torus1) := by
        dsimp only [shift1D]; rw [mul_comm t (v 0)]
      rw [hshift_eq]
      dsimp only [F]
      split_ifs with hw
      · dsimp only [ρ]; split_ifs with hv
        · rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hsol.nonneg t ht _)
          have hsq := norm_sq_vec3 (v - w)
          have h0 : (v - w) 0 = v 0 - w 0 := rfl
          have hle : |w 0 - v 0| ^ 2 ≤ ‖v - w‖ ^ 2 := by
            rw [abs_sub_comm, sq_abs, ← h0, hsq]
            nlinarith [sq_nonneg ((v - w) 1), sq_nonneg ((v - w) 2)]
          nlinarith [abs_nonneg (w 0 - v 0), norm_nonneg (v - w)]
        · have hv' : 2 * R1 < ‖v‖ := lt_of_not_ge hv
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hsol.nonneg t ht _)
          have hvw : ‖v‖ / 2 ≤ ‖v - w‖ := by linarith [norm_sub_norm_le v w]
          have hw0 : |w 0| ≤ R1 := by
            have hsq := norm_sq_vec3 w
            have : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by
              rw [sq_abs, hsq]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
            have : |w 0| ^ 2 ≤ R1 ^ 2 := le_trans this (by nlinarith [norm_nonneg w])
            nlinarith [abs_nonneg (w 0)]
          have hv0 : |v 0| ≤ angR (v 0) := by
            have hsq := angR_sq (v 0)
            rw [← sq_abs (v 0)] at hsq
            have : 0 ≤ angR (v 0) := le_of_lt (angR_pos (v 0))
            nlinarith [abs_nonneg (v 0)]
          have h1 : |w 0 - v 0| ≤ (1 + R1) * angR (v 0) := by
            have h2 : |w 0 - v 0| ≤ |w 0| + |v 0| := abs_sub _ _
            have h3 : 1 ≤ angR (v 0) := one_le_angR (v 0)
            nlinarith
          have hden : 0 < 2 * (1 + R1) * angR (v 0) := by
            have := angR_pos (v 0); positivity
          have hne1 : 1 + R1 ≠ 0 := by linarith
          have hne2 : angR (v 0) ≠ 0 := ne_of_gt (angR_pos (v 0))
          calc (‖v‖ / (2 * (1 + R1) * angR (v 0))) * |w 0 - v 0|
              ≤ (‖v‖ / (2 * (1 + R1) * angR (v 0))) * ((1 + R1) * angR (v 0)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ‖v‖ / 2 := by field_simp
            _ ≤ ‖v - w‖ := hvw
      · rw [mul_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) (hsol.nonneg t ht _)
    have hq0_ex : ∀ n : ℕ, ∃ r : ℚ,
        a < (r : ℝ) ∧ (r : ℝ) < a + 1 / (2 * (n + 1 : ℝ)) := fun n =>
      exists_rat_btwn (by
        have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
        linarith)
    have hq1_ex : ∀ n : ℕ, ∃ r : ℚ,
        a + T - 1 / (2 * (n + 1 : ℝ)) < (r : ℝ) ∧ (r : ℝ) < a + T := fun n =>
      exists_rat_btwn (by
        have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
        linarith)
    choose q0 hq0 using hq0_ex
    choose q1 hq1 using hq1_ex
    have hbound_n : ∀ n : ℕ,
        ρ * (c1 * angR (v 0) * ((q1 n : ℝ) - (q0 n : ℝ)) - m0 -
          (1 / 2 : ℝ) * CK * Real.sqrt ((q1 n : ℝ) - (q0 n : ℝ)) * Real.sqrt H0) ≤
        ∫ t in Icc a (a + T), nu (fun w => f t ((shift1D t (x, v)).1, w)) v := by
      intro n
      have hhalf : 1 / (2 * (n + 1 : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
      have hq0_nn : (0 : ℚ) ≤ q0 n := by exact_mod_cast le_of_lt (lt_of_le_of_lt ha (hq0 n).1)
      have hq_diff : (1 : ℚ) ≤ q1 n - q0 n := by
        have : (1 : ℝ) ≤ (q1 n : ℝ) - (q0 n : ℝ) := by linarith [(hq0 n).2, (hq1 n).1]
        exact_mod_cast this
      have hgood_n := hxv.2 (q0 n) (q1 n) hq0_nn hq_diff
      have hsub_n : Icc (q0 n : ℝ) (q1 n : ℝ) ⊆ Icc a (a + T) := fun t ht =>
        ⟨le_trans (le_of_lt (hq0 n).1) ht.1, le_trans ht.2 (le_of_lt (hq1 n).2)⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (a + T)
      have hfinN := hxv.1 N
      have hmeas_t : Measurable (fun t : ℝ => ∫⁻ w : Vec3,
          ENNReal.ofReal (‖v - w‖ * f t ((shift1D t (x, v)).1, w))) := by
        have harg : Measurable (fun q : ℝ × Vec3 => (q.1, ((shift1D q.1 (x, v)).1, q.2))) :=
          measurable_fst.prodMk
            ((measurable_const.add
              (measurable_coe_torus1.comp (measurable_fst.mul measurable_const))).prodMk measurable_snd)
        exact (ENNReal.measurable_ofReal.comp
          (((measurable_const.sub measurable_snd).norm).mul (hsol.meas.comp harg))).lintegral_prod_right'
      have hae_w_int : ∀ᵐ t ∂(volume.restrict (Icc (q0 n : ℝ) (q1 n : ℝ))),
          Integrable (fun w : Vec3 => ‖v - w‖ * f t ((shift1D t (x, v)).1, w)) volume := by
        have hfin_sub : (∫⁻ t in Icc (q0 n : ℝ) (q1 n : ℝ), ∫⁻ w : Vec3,
            ENNReal.ofReal (‖v - w‖ * f t ((shift1D t (x, v)).1, w))) < ⊤ :=
          lt_of_le_of_lt (lintegral_mono_set (Subset.trans hsub_n (Icc_subset_Icc ha (le_of_lt hN)))) hfinN
        filter_upwards [ae_lt_top hmeas_t (ne_of_lt hfin_sub),
          ae_restrict_mem measurableSet_Icc] with t ht_lt ht_mem
        have ht0 : 0 ≤ t := le_trans ha (hsub_n ht_mem).1
        have hm_w : Measurable (fun w : Vec3 => ‖v - w‖ * f t ((shift1D t (x, v)).1, w)) :=
          ((measurable_const.sub measurable_id).norm).mul
            ((hf_meas_t t).comp (measurable_const.prodMk measurable_id))
        refine ⟨hm_w.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
        have hrew : (fun w : Vec3 => ENNReal.ofReal ‖‖v - w‖ * f t ((shift1D t (x, v)).1, w)‖) =
            fun w => ENNReal.ofReal (‖v - w‖ * f t ((shift1D t (x, v)).1, w)) := by
          ext w; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hsol.nonneg t ht0 _))]
        rwa [hrew]
      have hflux_le_nu :
          ρ * ∫ t in Icc (q0 n : ℝ) (q1 n : ℝ),
              ∫ w : Vec3, |w 0 - v 0| * F t (x + ((v 0 * t : ℝ) : Torus1), w) ≤
          ∫ t in Icc (q0 n : ℝ) (q1 n : ℝ), nu (fun w => f t ((shift1D t (x, v)).1, w)) v := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
            mul_nonneg (le_of_lt hρ_pos)
              (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF_nn t (le_trans ha (hsub_n ht).1) _)))
          ((hnu_int a (a + T) ha (by linarith)).mono_set hsub_n) ?_
        filter_upwards [hae_w_int, ae_restrict_mem measurableSet_Icc] with t ht_int ht_mem
        rw [← integral_const_mul]
        unfold nu
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun w => mul_nonneg (le_of_lt hρ_pos)
            (mul_nonneg (abs_nonneg _) (hF_nn t (le_trans ha (hsub_n ht_mem).1) _)))
          ht_int (Eventually.of_forall fun w => hρ_pw t (le_trans ha (hsub_n ht_mem).1) w)
      have hmono_nu :
          ∫ t in Icc (q0 n : ℝ) (q1 n : ℝ), nu (fun w => f t ((shift1D t (x, v)).1, w)) v ≤
          ∫ t in Icc a (a + T), nu (fun w => f t ((shift1D t (x, v)).1, w)) v :=
        setIntegral_mono_set (hnu_int a (a + T) ha (by linarith))
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
            integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg t (le_trans ha ht.1) _))
          (Eventually.of_forall hsub_n)
      exact le_trans (mul_le_mul_of_nonneg_left hgood_n (le_of_lt hρ_pos))
        (le_trans hflux_le_nu hmono_nu)
    have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    have hq0_lim : Tendsto (fun n : ℕ => (q0 n : ℝ)) atTop (nhds a) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hinv_lim)
        (fun n => le_of_lt (hq0 n).1) (fun n => le_of_lt (hq0 n).2)
    have hq1_lim : Tendsto (fun n : ℕ => (q1 n : ℝ)) atTop (nhds (a + T)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hinv_lim) tendsto_const_nhds
        (fun n => le_of_lt (hq1 n).1) (fun n => le_of_lt (hq1 n).2)
    have hdiff_lim : Tendsto (fun n : ℕ => (q1 n : ℝ) - (q0 n : ℝ)) atTop (nhds T) := by
      simpa using hq1_lim.sub hq0_lim
    have hlim : Tendsto (fun n : ℕ =>
        ρ * (c1 * angR (v 0) * ((q1 n : ℝ) - (q0 n : ℝ)) - m0 -
          (1 / 2 : ℝ) * CK * Real.sqrt ((q1 n : ℝ) - (q0 n : ℝ)) * Real.sqrt H0)) atTop
        (nhds (ρ * (c1 * angR (v 0) * T - m0 - (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt H0))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul hdiff_lim).sub tendsto_const_nhds).sub
          ((tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiff_lim)).mul
            tendsto_const_nhds))
    have hle_lim := le_of_tendsto hlim (Eventually.of_forall hbound_n)
    have hm0_le : m0 ≤ (c1 / 4) * T := by
      have h1 : 4 * m0 / c1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      linarith [(div_le_iff₀ hc1_pos).mp h1]
    have hsqrt_le : (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt H0 ≤ (c1 / 4) * T := by
      have h1 : (2 * CK * Real.sqrt H0 / c1) ^ 2 ≤ T :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      have h2 : 2 * CK * Real.sqrt H0 / c1 ≤ Real.sqrt T := by
        have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
      have h3 : 2 * CK * Real.sqrt H0 ≤ c1 * Real.sqrt T := by
        linarith [(div_le_iff₀ hc1_pos).mp h2]
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg T)
      have hsqT : c1 * Real.sqrt T * Real.sqrt T = c1 * T := by
        rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hT_pos)]
      linarith
    have hmain_ge : (c1 / 2) * angR (v 0) * T ≤
        c1 * angR (v 0) * T - m0 - (1 / 2 : ℝ) * CK * Real.sqrt T * Real.sqrt H0 := by
      have h1 : 1 ≤ angR (v 0) := one_le_angR (v 0)
      nlinarith
    have hfinal : c0 * ang v * T ≤ ρ * ((c1 / 2) * angR (v 0) * T) := by
      dsimp only [ρ]
      split_ifs with hv
      · rw [one_mul]
        have hang_v : ang v ≤ angR (2 * R1) := by
          unfold ang angR; refine Real.sqrt_le_sqrt ?_; nlinarith [norm_nonneg v]
        have hc0_le : c0 ≤ c1 / (2 * angR (2 * R1)) := min_le_left _ _
        have h1 : c0 * ang v ≤ c1 / 2 := by
          have hpos : 0 < angR (2 * R1) := angR_pos (2 * R1)
          have := mul_le_mul hc0_le hang_v (le_of_lt (angR_pos _)) (by positivity)
          have heq : c1 / (2 * angR (2 * R1)) * angR (2 * R1) = c1 / 2 := by field_simp
          linarith
        have h2 : 1 ≤ angR (v 0) := one_le_angR (v 0)
        nlinarith
      · have hv' : 2 * R1 < ‖v‖ := lt_of_not_ge hv
        have hang_le : ang v ≤ Real.sqrt 2 * ‖v‖ := by
          have hsq : ang v ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
            rw [ang_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have : 1 ≤ ‖v‖ ^ 2 := by nlinarith
            linarith
          have hpos1 : 0 ≤ ang v := le_of_lt (angR_pos ‖v‖)
          have hpos2 : 0 ≤ Real.sqrt 2 * ‖v‖ := by positivity
          nlinarith
        have hc0_le : c0 ≤ c1 / (4 * Real.sqrt 2 * (1 + R1)) := min_le_right _ _
        have h1 : c0 * ang v ≤ (c1 / (4 * (1 + R1))) * ‖v‖ := by
          have h2 := mul_le_mul hc0_le hang_le (le_of_lt (angR_pos _)) (by positivity)
          have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          have heq : c1 / (4 * Real.sqrt 2 * (1 + R1)) * (Real.sqrt 2 * ‖v‖) =
              (c1 / (4 * (1 + R1))) * ‖v‖ := by field_simp
          linarith
        have heq2 : ‖v‖ / (2 * (1 + R1) * angR (v 0)) * (c1 / 2 * angR (v 0) * T) =
            (c1 / (4 * (1 + R1))) * ‖v‖ * T := by
          have hne : angR (v 0) ≠ 0 := ne_of_gt (angR_pos (v 0))
          field_simp; ring
        rw [heq2]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
    exact le_trans hfinal (le_trans (mul_le_mul_of_nonneg_left hmain_ge (le_of_lt hρ_pos)) hle_lim)
  -- Claim 2
  refine ⟨hclaim1, fun a t ha hat => ?_⟩
  dsimp only [C4]
  exact lem_loss_exp_integral_le (by linarith) hc0_pos
    (fun τ hτ => integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsol.nonneg τ hτ _))
    hnu_int
    (fun a' T' ha' hT' => by
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      have hc := hclaim1 a' T' ha' hT'
      have hT'_nn : 0 ≤ T' := by linarith
      have hle : c0 * T' ≤ c0 * ang v * T' :=
        mul_le_mul_of_nonneg_right (by nlinarith [hc0_pos]) hT'_nn
      exact le_trans hle hc)
    ha hat

end BoltzmannRelaxation
