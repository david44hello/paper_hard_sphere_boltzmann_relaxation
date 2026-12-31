-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SmoothSpatial
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma sp_spatial_gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : SpacePoint => Real.exp (-b * ‖x.2‖ ^ 2)) := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  have hi : Integrable (fun _ : Torus3 => (1 : ℝ)) := integrable_const _
  have h := hi.mul_prod (d_gauss_int hb)
  simp only [one_mul] at h
  change Integrable (fun x : Torus3 × Vec3 => Real.exp (-b * ‖x.2‖ ^ 2))
    ((volume : Measure Torus3).prod (volume : Measure Vec3))
  exact h

private lemma sp_weight_int {f : SpacePoint → ℝ} (hf : Measurable f)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (h : ∀ᵐ x ∂volume, |f x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Integrable (fun x : SpacePoint => ang x.2 ^ 2 * |f x|) := by
  obtain ⟨B, hB, hpoly⟩ := d_poly_gauss (show 0 < b / 2 by positivity)
  have hm : Measurable (fun x : SpacePoint => ang x.2 ^ 2 * |f x|) := by
    simp_rw [ang_sq]
    fun_prop
  apply ((sp_spatial_gauss_int (show 0 < b / 2 by positivity)).const_mul
    (A * B)).mono' hm.aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  have hp : ang x.2 ^ 2 ≤ ang x.2 ^ (12 : ℝ) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_right₀ (one_le_ang _) (by decide)
  calc
    _ ≤ ang x.2 ^ (12 : ℝ) * (A * Real.exp (-b * ‖x.2‖ ^ 2)) :=
      mul_le_mul hp hx (abs_nonneg _) (Real.rpow_nonneg (ang_pos _).le _)
    _ = A * (ang x.2 ^ (12 : ℝ) * Real.exp (-(b / 2) * ‖x.2‖ ^ 2)) *
        Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
      rw [show -b * ‖x.2‖ ^ 2 =
        -(b / 2) * ‖x.2‖ ^ 2 + -(b / 2) * ‖x.2‖ ^ 2 by ring,
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpoly _) hA) (Real.exp_pos _).le

private lemma sp_translate_mp (y : Torus3) (u : Vec3) :
    MeasurePreserving
      (fun x : SpacePoint => (x.1 + y, x.2 + u)) volume volume := by
  have hx : MeasurePreserving (fun x : Torus3 => x + y) volume volume :=
    measurePreserving_add_right volume y
  have hv : MeasurePreserving (fun v : Vec3 => v + u) volume volume :=
    measurePreserving_add_right volume u
  first
  | exact hx.prod hv
  | exact hx.prodMap hv

private lemma sp_gauss_translate {A b : ℝ}
    (hA : 0 ≤ A) (hb : 0 < b) (y : Torus3) (u : Vec3)
    {g : SpacePoint → ℝ}
    (hg : ∀ᵐ x ∂volume, g x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    ∀ᵐ x : SpacePoint ∂volume,
      g (x.1 + y, x.2 + u) ≤
        (A * Real.exp (b * ‖u‖ ^ 2)) * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
  filter_upwards [(sp_translate_mp y u).quasiMeasurePreserving.ae hg] with x hx
  have hn : ‖x.2‖ ≤ ‖x.2 + u‖ + ‖u‖ := by
    simpa using norm_sub_le (x.2 + u) u
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hs' : ‖x.2‖ ^ 2 ≤ 2 * ‖x.2 + u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x.2 + u‖ - ‖u‖)]
  refine hx.trans ?_
  rw [mul_assoc A (Real.exp _) (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  change -b * ‖x.2 + u‖ ^ 2 ≤ _
  linarith [mul_le_mul_of_nonneg_left hs' hb.le]


private lemma sp_momentum_integrable {p : SpacePoint → ℝ}
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hi : Integrable p)
    (he : Integrable (fun x : SpacePoint => ‖x.2‖ ^ 2 * p x)) :
    Integrable (fun x : SpacePoint => p x • x.2) := by
  apply (he.add hi).mono' (hm.smul measurable_snd).aestronglyMeasurable
  filter_upwards with x
  change ‖p x • x.2‖ ≤ ‖x.2‖ ^ 2 * p x + p x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn x)]
  have h : ‖x.2‖ ≤ ‖x.2‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖x.2‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_right h (hn x)]

private lemma sp_energy_integrable_gauss {p : SpacePoint → ℝ}
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hm : Measurable p)
    (hbd : ∀ᵐ x ∂volume, |p x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Integrable (fun x : SpacePoint => ‖x.2‖ ^ 2 * p x) := by
  have hw := sp_weight_int hm hA hb hbd
  have hmeas : Measurable (fun x : SpacePoint => ‖x.2‖ ^ 2 * p x) := by
    fun_prop
  apply hw.mono' hmeas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ang_sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _)

private lemma sp_add_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : SpacePoint) (g : SpacePoint → E) (hg : Integrable g) :
    (∫ x : SpacePoint, g (x + y)) = ∫ x, g x := by
  have hp : MeasurePreserving (fun x : SpacePoint => x + y) volume volume :=
    sp_translate_mp y.1 y.2
  have hm : AEStronglyMeasurable g
      (Measure.map (fun x : SpacePoint => x + y) volume) := by
    rw [hp.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

private structure SMom (p : SpacePoint → ℝ) (u : Vec3) (E : ℝ) : Prop where
  meas : Measurable p
  nn : ∀ x, 0 ≤ p x
  int : Integrable p
  eint : Integrable (fun x : SpacePoint => ‖x.2‖ ^ 2 * p x)
  mass : mass3D p = 1
  mom : momentum3D p = u
  energy : energy3D p = E

private lemma sp_mom_int {p : SpacePoint → ℝ} {u : Vec3} {E : ℝ}
    (hp : SMom p u E) :
    Integrable (fun x : SpacePoint => p x • x.2) :=
  sp_momentum_integrable hp.meas hp.nn hp.int hp.eint

set_option maxHeartbeats 1200000 in
private lemma sp_mom_translate {p : SpacePoint → ℝ} {u : Vec3} {E : ℝ}
    (hp : SMom p u E) (y : SpacePoint) :
    SMom (fun x => p (x + y)) (u - y.2)
      (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) := by
  let V (x : SpacePoint) := p x • x.2
  let U (x : SpacePoint) := p x • y.2
  let L := innerSL ℝ y.2
  let W (x : SpacePoint) := ‖x.2 - y.2‖ ^ 2 * p x
  have hV : Integrable V := sp_mom_int hp
  have hU : Integrable U := hp.int.smul_const _
  have hL : Integrable (fun x => L (V x)) := L.integrable_comp hV
  have hW (x : SpacePoint) :
      W x = (‖x.2‖ ^ 2 * p x + ‖y.2‖ ^ 2 * p x) - 2 * L (V x) := by
    change ‖x.2 - y.2‖ ^ 2 * p x =
      (‖x.2‖ ^ 2 * p x + ‖y.2‖ ^ 2 * p x) -
        2 * inner ℝ y.2 (p x • x.2)
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm y.2 x.2]
    ring
  have hWi : Integrable W := by
    rw [show W = _ from funext hW]
    exact (hp.eint.add (hp.int.const_mul _)).sub (hL.const_mul _)
  have hWt : (∫ x, W x) = E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u := by
    simp_rw [hW]
    have hsum : Integrable (fun x : SpacePoint =>
        ‖x.2‖ ^ 2 * p x + ‖y.2‖ ^ 2 * p x) :=
      hp.eint.add (hp.int.const_mul (‖y.2‖ ^ 2))
    rw [integral_sub hsum (hL.const_mul 2),
      integral_add hp.eint (hp.int.const_mul (‖y.2‖ ^ 2)),
      integral_const_mul, integral_const_mul, L.integral_comp_comm hV]
    change energy3D p + ‖y.2‖ ^ 2 * mass3D p - 2 * L (momentum3D p) = _
    rw [hp.energy, hp.mass, hp.mom, mul_one] <;> rfl
  have hmp : MeasurePreserving (fun x : SpacePoint => x + y) volume volume :=
    sp_translate_mp y.1 y.2
  have he (x : SpacePoint) : ‖x.2‖ ^ 2 * p (x + y) = W (x + y) := by
    simp [W]
  refine ⟨hp.meas.comp hmp.measurable, fun _ => hp.nn _,
    hmp.integrable_comp_of_integrable hp.int, ?_, ?_, ?_, ?_⟩
  · simp_rw [he]
    exact hmp.integrable_comp_of_integrable hWi
  · exact (sp_add_integral y p hp.int).trans hp.mass
  · unfold momentum3D
    have hv (x : SpacePoint) :
        p (x + y) • x.2 = V (x + y) - U (x + y) := by
      simp [V, U, ← smul_sub]
    simp_rw [hv]
    rw [sp_add_integral y (fun x => V x - U x) (hV.sub hU),
      integral_sub hV hU]
    change momentum3D p - (∫ x, p x • y.2) = _
    rw [integral_smul_const]
    change momentum3D p - mass3D p • y.2 = _
    rw [hp.mom, hp.mass, one_smul]
  · unfold energy3D
    simp_rw [he]
    rw [sp_add_integral y W hWi]
    exact hWt

private structure SKernel (K : SpacePoint → ℝ) (δ : ℝ) : Prop where
  cont : Continuous K
  nn : ∀ x, 0 ≤ K x
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ x, K x ≤ C
  small : ∀ x, K x ≠ 0 → ‖x.2‖ ≤ δ
  moments : SMom K 0 (energy3D K)
  energy_le : energy3D K ≤ δ ^ 2

set_option maxHeartbeats 1600000 in
private lemma sp_hat_kernel
    (ρ : SpacePoint → ℝ) (hρ : Continuous ρ)
    (hzero : ρ 0 = 0)
    (heven : ∀ x : Torus3, ∀ v : Vec3, ρ (x, -v) = ρ (x, v))
    (hle : ∀ x, ‖x.2‖ ≤ ρ x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : SpacePoint → ℝ, SKernel K δ ∧
      (∀ x, K x ≠ 0 → ρ x ≤ δ) ∧
      ∀ x y, ρ x = ρ y → K x = K y := by
  let H (x : SpacePoint) := max (δ - ρ x) 0
  have hHc : Continuous H := (continuous_const.sub hρ).max continuous_const
  have hHn (x : SpacePoint) : 0 ≤ H x := le_max_right _ _
  have hHu (x : SpacePoint) : H x ≤ δ :=
    max_le (sub_le_self _ ((norm_nonneg _).trans (hle x))) hδ.le
  have hHs (x : SpacePoint) (hx : H x ≠ 0) : ρ x ≤ δ := by
    by_contra! h
    exact hx (max_eq_right (sub_nonpos.mpr h.le))
  let A := δ * Real.exp (δ ^ 2)
  have hA : 0 < A := by unfold A; positivity
  have hHg (x : SpacePoint) :
      |H x| ≤ A * Real.exp (-(1 : ℝ) * ‖x.2‖ ^ 2) := by
    rw [abs_of_nonneg (hHn x)]
    by_cases hx : H x = 0
    · rw [hx]
      positivity
    have hs := pow_le_pow_left₀ (norm_nonneg _) ((hle x).trans (hHs x hx)) 2
    unfold A
    rw [mul_assoc, ← Real.exp_add]
    exact (hHu x).trans (le_mul_of_one_le_right hδ.le
      (Real.one_le_exp_iff.mpr (by linarith)))
  have hHi : Integrable H := by
    apply ((sp_spatial_gauss_int zero_lt_one).const_mul A).mono'
      hHc.measurable.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hHg x
  let Z := ∫ x, H x
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg hHn hHi).mpr
    have hop : IsOpen {x | 0 < H x} := isOpen_lt continuous_const hHc
    have hm := hop.measure_pos volume
      ⟨0, by simp [H, hzero, hδ]⟩
    exact hm.trans_le (measure_mono (fun x hx => ne_of_gt hx))
  let K (x : SpacePoint) := Z⁻¹ * H x
  have hKc : Continuous K := continuous_const.mul hHc
  have hKn (x : SpacePoint) : 0 ≤ K x :=
    mul_nonneg (inv_nonneg.mpr hZ.le) (hHn x)
  have hKi : Integrable K := hHi.const_mul _
  have hKm : mass3D K = 1 := by
    unfold mass3D K
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  have hKs (x : SpacePoint) (hx : K x ≠ 0) : ρ x ≤ δ := by
    apply hHs x
    intro he
    exact hx (by simp [K, he])
  have hKsv (x : SpacePoint) (hx : K x ≠ 0) : ‖x.2‖ ≤ δ :=
    (hle x).trans (hKs x hx)
  have hKeb (x : SpacePoint) :
      ‖x.2‖ ^ 2 * K x ≤ δ ^ 2 * K x := by
    by_cases hx : K x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hKsv x hx) 2) (hKn x)
  have hKei : Integrable (fun x : SpacePoint => ‖x.2‖ ^ 2 * K x) := by
    have hm : Measurable (fun x : SpacePoint => ‖x.2‖ ^ 2 * K x) := by
      have := hKc.measurable
      fun_prop
    apply (hKi.const_mul (δ ^ 2)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hKn x))]
    exact hKeb x
  have hKe : energy3D K ≤ δ ^ 2 := by
    have h := integral_mono hKei (hKi.const_mul (δ ^ 2)) hKeb
    rw [integral_const_mul] at h
    change energy3D K ≤ δ ^ 2 * mass3D K at h
    simpa only [hKm, mul_one] using h
  have hKmom : momentum3D K = 0 := by
    have hi := sp_momentum_integrable hKc.measurable hKn hKi hKei
    unfold momentum3D
    change (∫ x : Torus3 × Vec3, K x • x.2
      ∂(volume : Measure Torus3).prod (volume : Measure Vec3)) = 0
    rw [integral_prod _ hi]
    have hz (x : Torus3) : (∫ v : Vec3, K (x, v) • v) = 0 := by
      let J := ∫ v : Vec3, K (x, v) • v
      have hneg : -J = J := by
        calc
          -J = ∫ v : Vec3, -(K (x, v) • v) := by
            rw [integral_neg]
          _ = ∫ v : Vec3, K (x, -v) • (-v) := by
            simp only [K, H, heven, smul_neg]
          _ = J := by
            exact integral_neg_eq_self (fun v : Vec3 => K (x, v) • v) volume
      have hadd : J + J = 0 := by
        calc
          J + J = -J + J := by rw [hneg]
          _ = 0 := neg_add_cancel _
      have hsm : (2 : ℝ) • J = 0 := by rw [two_smul, hadd]
      exact (smul_eq_zero.mp hsm).resolve_left (by norm_num)
    simp_rw [hz]
    simp
  refine ⟨K, ⟨hKc, hKn, ⟨Z⁻¹ * δ, by positivity, ?_⟩, hKsv,
    ⟨hKc.measurable, hKn, hKi, hKei, hKm, hKmom, rfl⟩, hKe⟩,
    hKs, ?_⟩
  · exact fun x => mul_le_mul_of_nonneg_left (hHu x) (inv_nonneg.mpr hZ.le)
  · intro x y he
    simp only [K, H, he]

private lemma sp_small_kernel (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : SpacePoint → ℝ, SKernel K δ ∧
      ∀ x, K x ≠ 0 → dist x 0 ≤ δ := by
  obtain ⟨K, hK, hs, _⟩ := sp_hat_kernel
    (fun x : SpacePoint => dist x 0) (continuous_id.dist continuous_const)
    (dist_self _) (by
      intro x v
      simp [Prod.dist_eq]) (by
      intro x
      simp only [Prod.dist_eq, Prod.snd_zero, dist_zero_right]
      exact le_max_right _ _) δ hδ
  exact ⟨K, hK, hs⟩

private noncomputable def sp_smear (K p : SpacePoint → ℝ) (x : SpacePoint) : ℝ :=
  ∫ y, K y * p (x + y)

private lemma sp_smear_int {K p : SpacePoint → ℝ} {δ : ℝ}
    (hK : SKernel K δ) (hp : Integrable p) (x : SpacePoint) :
    Integrable (fun y => K y * p (x + y)) := by
  obtain ⟨C, hC, hCb⟩ := hK.bounded
  have hmp : MeasurePreserving (fun y : SpacePoint => x + y) volume volume := by
    simpa only [add_comm x] using
      (show MeasurePreserving (fun y : SpacePoint => y + x) volume volume from
        sp_translate_mp x.1 x.2)
  have hi : Integrable (fun y => p (x + y)) :=
    hmp.integrable_comp_of_integrable hp
  apply (hi.norm.const_mul C).mono'
    (hK.cont.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with y
  change ‖K y * p (x + y)‖ ≤ C * ‖p (x + y)‖
  rw [norm_mul, Real.norm_eq_abs (K y), abs_of_nonneg (hK.nn y)]
  exact mul_le_mul_of_nonneg_right (hCb y) (norm_nonneg _)

private lemma sp_smear_cont {K p : SpacePoint → ℝ} {δ : ℝ}
    (hK : SKernel K δ) (hp : Integrable p) :
    Continuous (sp_smear K p) := by
  obtain ⟨C, hC, hCb⟩ := hK.bounded
  let F (x y : SpacePoint) := K (y - x) * p y
  have hi (x : SpacePoint) : Integrable (F x) := by
    have hm : Continuous (fun y : SpacePoint => K (y - x)) :=
      hK.cont.comp (continuous_id.sub continuous_const)
    apply (hp.norm.const_mul C).mono'
      (hm.measurable.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    filter_upwards with y
    change ‖K (y - x) * p y‖ ≤ C * ‖p y‖
    rw [norm_mul, Real.norm_eq_abs (K _), abs_of_nonneg (hK.nn _)]
    exact mul_le_mul_of_nonneg_right (hCb _) (norm_nonneg _)
  have he : sp_smear K p = fun x => ∫ y, F x y := by
    funext x
    rw [← sp_add_integral x (F x) (hi x)]
    unfold sp_smear
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, add_sub_cancel_right, add_comm x y]
  rw [he, continuous_iff_continuousAt]
  intro x
  change Tendsto (fun z => ∫ y, F z y) (𝓝 x) (𝓝 (∫ y, F x y))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => C * ‖p y‖)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (Eventually.of_forall fun z => ae_of_all _ fun y => ?_)
    (hp.norm.const_mul C) (ae_of_all _ fun y => ?_)
  · unfold F
    rw [norm_mul, Real.norm_eq_abs (K _), abs_of_nonneg (hK.nn _)]
    exact mul_le_mul_of_nonneg_right (hCb _) (norm_nonneg _)
  · exact ((hK.cont.comp (continuous_const.sub continuous_id)).mul
      continuous_const).tendsto x

private lemma sp_smear_gauss {K p : SpacePoint → ℝ} {δ A b : ℝ}
    (hK : SKernel K δ) (hδ : δ ≤ 1)
    (hA : 0 < A) (hb : 0 < b) (hp : Integrable p)
    (hbd : ∀ᵐ x ∂volume, |p x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
    (x : SpacePoint) :
    |sp_smear K p x| ≤ A * Real.exp b * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
  let M := A * Real.exp b * Real.exp (-(b / 2) * ‖x.2‖ ^ 2)
  have hmp : MeasurePreserving (fun y : SpacePoint => x + y) volume volume := by
    simpa only [add_comm x] using
      (show MeasurePreserving (fun y : SpacePoint => y + x) volume volume from
        sp_translate_mp x.1 x.2)
  have he : (∫ y, M * K y) = M := by
    rw [integral_const_mul]
    change M * mass3D K = M
    rw [hK.moments.mass, mul_one]
  refine le_trans abs_integral_le_integral_abs ?_
  change (∫ y, |K y * p (x + y)|) ≤ M
  rw [← he]
  apply integral_mono_ae (sp_smear_int hK hp x).abs
    (hK.moments.int.const_mul M)
  filter_upwards [hmp.quasiMeasurePreserving.ae hbd] with y hy
  rw [abs_mul, abs_of_nonneg (hK.nn y), mul_comm M]
  by_cases hKy : K y = 0
  · simp [hKy]
  have hsmall := (hK.small y hKy).trans hδ
  have hn : ‖x.2‖ ≤ ‖x.2 + y.2‖ + ‖y.2‖ := by
    simpa using norm_sub_le (x.2 + y.2) y.2
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hs' : ‖x.2‖ ^ 2 ≤ 2 * ‖x.2 + y.2‖ ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖x.2 + y.2‖ - ‖y.2‖),
      pow_le_pow_left₀ (norm_nonneg _) hsmall 2]
  apply mul_le_mul_of_nonneg_left _ (hK.nn y)
  refine hy.trans ?_
  unfold M
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.exp_le_exp.mpr
  change -b * ‖x.2 + y.2‖ ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs' hb.le]

set_option maxHeartbeats 1600000 in
private lemma sp_smear_swap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {K p : SpacePoint → ℝ} {δ E : ℝ} {u : Vec3}
    (hK : SKernel K δ) (hp : SMom p u E)
    (U : SpacePoint → V) (hc : Continuous U)
    (hb : ∀ x, ‖U x‖ ≤ 1 + ‖x.2‖ ^ 2) :
    (∫ x, sp_smear K p x • U x) =
      ∫ y, K y • ∫ x, p (x + y) • U x := by
  let F (z : SpacePoint × SpacePoint) :=
    K z.1 • (p (z.2 + z.1) • U z.2)
  let L := innerSL ℝ u
  let B (y : SpacePoint) :=
    K y * (1 + (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u))
  have hB : Integrable B := by
    have hL : Integrable (fun y : SpacePoint => L (K y • y.2)) :=
      L.integrable_comp (sp_mom_int hK.moments)
    have he : B = fun y : SpacePoint =>
        ((1 + E) * K y + ‖y.2‖ ^ 2 * K y) -
          2 * L (K y • y.2) := by
      funext y
      change K y * (1 + (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u)) =
        _ - 2 * inner ℝ u (K y • y.2)
      rw [inner_smul_right, real_inner_comm u y.2]
      ring
    rw [he]
    exact ((hK.moments.int.const_mul _).add hK.moments.eint).sub (hL.const_mul _)
  have hFm : StronglyMeasurable F := by
    have hm : Measurable (fun z : SpacePoint × SpacePoint => p (z.2 + z.1)) :=
      hp.meas.comp (measurable_snd.add measurable_fst)
    exact (hK.cont.comp continuous_fst).stronglyMeasurable.smul
      (hm.stronglyMeasurable.smul (hc.comp continuous_snd).stronglyMeasurable)
  let A (y x : SpacePoint) := K y *
    (p (x + y) + ‖x.2‖ ^ 2 * p (x + y))
  have hAi (y : SpacePoint) : Integrable (A y) := by
    have h := sp_mom_translate hp y
    exact (h.int.add h.eint).const_mul _
  have hAb (y x : SpacePoint) : ‖F (y, x)‖ ≤ A y x := by
    simp only [F, A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nn _),
      abs_of_nonneg (hp.nn _)]
    apply mul_le_mul_of_nonneg_left _ (hK.nn y)
    calc
      _ ≤ p (x + y) * (1 + ‖x.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb x) (hp.nn _)
      _ = _ := by ring
  have hFi (y : SpacePoint) : Integrable (fun x => F (y, x)) := by
    apply (hAi y).mono'
      (hFm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (hAb y)
  have hAt (y : SpacePoint) : (∫ x, A y x) = B y := by
    have h := sp_mom_translate hp y
    unfold A
    rw [integral_const_mul, integral_add h.int h.eint]
    change K y * (mass3D (fun x => p (x + y)) +
      energy3D (fun x => p (x + y))) = _
    rw [h.mass, h.energy]
  have hFi' : Integrable F
      ((volume : Measure SpacePoint).prod (volume : Measure SpacePoint)) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hFi, ?_⟩
    have hm : AEStronglyMeasurable
        (fun y : SpacePoint => ∫ x : SpacePoint, ‖F (y, x)‖) volume :=
      (hFm.norm.integral_prod_right'
        (ν := (volume : Measure SpacePoint))).aestronglyMeasurable
    apply hB.mono' hm
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      ← hAt y]
    exact integral_mono (hFi y).norm (hAi y) (hAb y)
  have hswap := integral_integral_swap (f := fun y x => F (y, x)) hFi'
  calc
    _ = ∫ x, ∫ y, F (y, x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [sp_smear, F, ← mul_smul, integral_smul_const]
    _ = ∫ y, ∫ x, F (y, x) := hswap.symm
    _ = _ := by
      simp only [F, integral_smul]

private lemma sp_smear_moments {K p : SpacePoint → ℝ} {δ E : ℝ} {u : Vec3}
    (hK : SKernel K δ) (hp : SMom p u E)
    (hei : Integrable (fun x : SpacePoint => ‖x.2‖ ^ 2 * sp_smear K p x)) :
    SMom (sp_smear K p) u (E + energy3D K) := by
  have hn (x : SpacePoint) : 0 ≤ sp_smear K p x :=
    integral_nonneg fun y => mul_nonneg (hK.nn y) (hp.nn _)
  have hm : mass3D (sp_smear K p) = 1 := by
    have h := sp_smear_swap hK hp (fun _ => (1 : ℝ)) continuous_const
      (fun x => by simp [sq_nonneg])
    simp only [smul_eq_mul, mul_one] at h
    have he (y : SpacePoint) : (∫ x, p (x + y)) = 1 :=
      (sp_mom_translate hp y).mass
    simp_rw [he, mul_one] at h
    exact h.trans hK.moments.mass
  refine ⟨(sp_smear_cont hK hp.int).measurable, hn, d_int_of_mass hm, hei,
    hm, ?_, ?_⟩
  · have h := sp_smear_swap hK hp Prod.snd continuous_snd
      (fun x => by nlinarith [sq_nonneg (‖x.2‖ - 1)])
    have he (y : SpacePoint) :
        (∫ x : SpacePoint, p (x + y) • x.2) = u - y.2 :=
      (sp_mom_translate hp y).mom
    simp_rw [he, smul_sub] at h
    rw [integral_sub (hK.moments.int.smul_const u) (sp_mom_int hK.moments),
      integral_smul_const] at h
    change momentum3D (sp_smear K p) =
      mass3D K • u - momentum3D K at h
    simpa only [hK.moments.mass, hK.moments.mom, one_smul, sub_zero] using h
  · have h := sp_smear_swap hK hp (fun x => ‖x.2‖ ^ 2)
      (continuous_snd.norm.pow 2) (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_left zero_le_one)
    have he (y : SpacePoint) :
        (∫ x : SpacePoint, p (x + y) • (‖x.2‖ ^ 2 : ℝ)) =
          E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u := by
      simp only [smul_eq_mul, mul_comm (p _) (‖_‖ ^ 2)]
      exact (sp_mom_translate hp y).energy
    simp_rw [he] at h
    let L := innerSL ℝ u
    have hL : Integrable (fun y : SpacePoint => L (K y • y.2)) :=
      L.integrable_comp (sp_mom_int hK.moments)
    have hs (y : SpacePoint) :
        K y • (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) =
          (E * K y + ‖y.2‖ ^ 2 * K y) - 2 * L (K y • y.2) := by
      change K y * (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) =
        _ - 2 * inner ℝ u (K y • y.2)
      rw [inner_smul_right, real_inner_comm u y.2]
      ring
    simp_rw [hs] at h
    have hsum : Integrable (fun y : SpacePoint =>
        E * K y + ‖y.2‖ ^ 2 * K y) :=
      (hK.moments.int.const_mul E).add hK.moments.eint
    rw [integral_sub hsum (hL.const_mul 2),
      integral_add (hK.moments.int.const_mul E) hK.moments.eint,
      integral_const_mul, integral_const_mul,
      L.integral_comp_comm (sp_mom_int hK.moments)] at h
    have he' (x : SpacePoint) :
        sp_smear K p x • (‖x.2‖ ^ 2 : ℝ) = ‖x.2‖ ^ 2 * sp_smear K p x :=
      mul_comm _ _
    simp_rw [he'] at h
    change energy3D (sp_smear K p) =
      E * mass3D K + energy3D K - 2 * L (momentum3D K) at h
    simpa only [hK.moments.mass, hK.moments.mom, map_zero,
      mul_one, mul_zero, sub_zero] using h

private lemma sp_translation_L1_cont
    (g : SpacePoint → ℝ) (hc : Continuous g) (hi : Integrable g) :
    Tendsto (fun y : SpacePoint => ∫ x, |g (x + y) - g x|)
      (𝓝 0) (𝓝 0) := by
  let H (y x : SpacePoint) := |g (x + y) - g x| - |g (x + y)|
  have hmp (y : SpacePoint) :
      MeasurePreserving (fun x : SpacePoint => x + y) volume volume :=
    sp_translate_mp y.1 y.2
  have hgi (y : SpacePoint) : Integrable (fun x => g (x + y)) :=
    (hmp y).integrable_comp_of_integrable hi
  have hHi (y : SpacePoint) : Integrable (H y) :=
    ((hgi y).sub hi).abs.sub (hgi y).abs
  have hHb (y x : SpacePoint) : ‖H y x‖ ≤ |g x| := by
    unfold H
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := abs_sub_le (g (x + y)) 0 (g x)
    have h₂ := abs_sub_le (g (x + y)) (g x) 0
    simp only [sub_zero, zero_sub, abs_neg] at h₁ h₂
    constructor <;> linarith only [h₁, h₂]
  have hHt : Tendsto (fun y => ∫ x, H y x)
      (𝓝 0) (𝓝 (∫ x, H 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => |g x|)
      (Eventually.of_forall fun y => (hHi y).aestronglyMeasurable)
      (Eventually.of_forall fun y => ae_of_all _ (hHb y))
      hi.abs ?_
    filter_upwards with x
    have h : Continuous (fun y => H y x) := by
      unfold H
      fun_prop
    exact h.tendsto 0
  have he (y : SpacePoint) :
      (∫ x, H y x) =
        (∫ x, |g (x + y) - g x|) - ∫ x, |g x| := by
    have hd : Integrable (fun x => |g (x + y) - g x|) :=
      ((hgi y).sub hi).abs
    have ha : Integrable (fun x => |g (x + y)|) := (hgi y).abs
    unfold H
    rw [integral_sub hd ha, sp_add_integral y (fun x => |g x|) hi.abs]
  have h := hHt.add (tendsto_const_nhds (x := ∫ x, |g x|))
  simp_rw [he, sub_add_cancel] at h
  simpa using h

set_option maxHeartbeats 1600000 in
private lemma sp_translation_L1
    (g : SpacePoint → ℝ) (hi : Integrable g) :
    Tendsto (fun y : SpacePoint => ∫ x, |g (x + y) - g x|)
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  letI : Measure.Regular (volume : Measure SpacePoint) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨h, hs⟩ := hi.exists_hasCompactSupport_integral_sub_le hε'
  have hc : Continuous h := by
    first
    | exact h.continuous
    | tauto
  have hcs : HasCompactSupport h := by tauto
  have hh : Integrable h := hc.integrable_of_hasCompactSupport hcs
  have he : (∫ x, |g x - h x|) ≤ ε / 4 := by
    have he' : (∫ x, ‖g x - h x‖) ≤ ε / 4 := by
      first
      | tauto
      | have he'' : (∫ x, ‖h x - g x‖) ≤ ε / 4 := by tauto
        simpa only [norm_sub_rev] using he''
    simpa only [Real.norm_eq_abs] using he'
  have ht := sp_translation_L1_cont h hc hh
  filter_upwards [ht.eventually (gt_mem_nhds hε')] with y hy
  have hmp : MeasurePreserving (fun x : SpacePoint => x + y) volume volume :=
    sp_translate_mp y.1 y.2
  have hgi : Integrable (fun x => g (x + y)) :=
    hmp.integrable_comp_of_integrable hi
  have hhi : Integrable (fun x => h (x + y)) :=
    hmp.integrable_comp_of_integrable hh
  have h₁ := d_l1_triangle hgi hhi hi
  have h₂ := d_l1_triangle hhi hh hi
  have h₃ : (∫ x, |g (x + y) - h (x + y)|) ≤ ε / 4 := by
    have hi' : Integrable (fun x => |g x - h x|) := (hi.sub hh).abs
    exact (sp_add_integral y (fun x => |g x - h x|) hi').trans_le he
  have h₄ : (∫ x, |h x - g x|) ≤ ε / 4 := by
    simpa only [abs_sub_comm] using he
  have hy' : (∫ x, |h (x + y) - h x|) < ε / 4 := hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg (fun _ => abs_nonneg _))]
  linarith only [h₁, h₂, h₃, h₄, hy', hε]

set_option maxHeartbeats 1600000 in
private lemma sp_translation_weighted
    (p : SpacePoint → ℝ) (hm : Measurable p)
    (hi : Integrable (fun x : SpacePoint => ang x.2 ^ 2 * |p x|)) :
    Tendsto (fun y : SpacePoint =>
      ∫ x : SpacePoint, ang x.2 ^ 2 * |p (x + y) - p x|) (𝓝 0) (𝓝 0) := by
  let W (x : SpacePoint) := ang x.2 ^ 2
  have hWc : Continuous W := by
    simp only [W, ang_sq]
    fun_prop
  have hW (x : SpacePoint) : 0 ≤ W x := sq_nonneg _
  have hW1 (x : SpacePoint) : 1 ≤ W x := one_le_pow₀ (one_le_ang _)
  let g (x : SpacePoint) := W x * p x
  have hgi : Integrable g := by
    apply hi.mono' (hWc.measurable.mul hm).aestronglyMeasurable
    filter_upwards with x
    change ‖W x * p x‖ ≤ W x * |p x|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW x)]
  have ht := sp_translation_L1 g hgi
  have hnear : ∀ᶠ y : SpacePoint in 𝓝 0, ‖y.2‖ ≤ 1 := by
    have h : Continuous (fun y : SpacePoint => ‖y.2‖) := continuous_snd.norm
    exact (h.tendsto 0).eventually
      (ge_mem_nhds (show ‖(0 : SpacePoint).2‖ < (1 : ℝ) by simp))
  have hcmp (x y : SpacePoint) (hy : ‖y.2‖ ≤ 1) :
      W (x + y) ≤ 3 * W x ∧ W x ≤ 3 * W (x + y) := by
    have h₁ := norm_add_le x.2 y.2
    have h₂ : ‖x.2‖ ≤ ‖x.2 + y.2‖ + ‖y.2‖ := by
      simpa using norm_sub_le (x.2 + y.2) y.2
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) hy 2
    simp only [W, ang_sq, Prod.snd_add]
    constructor
    · nlinarith [sq_nonneg (‖x.2‖ - ‖y.2‖)]
    · nlinarith [sq_nonneg (‖x.2 + y.2‖ - ‖y.2‖)]
  let R (y x : SpacePoint) := |W (x + y) - W x| * |p x|
  have hRm (y : SpacePoint) : Measurable (R y) := by
    have ha : Measurable (fun x => |p x|) := by
      simpa only [Real.norm_eq_abs] using hm.norm
    exact (((hWc.comp (continuous_id.add continuous_const)).sub
      hWc).abs.measurable).mul ha
  have hRb (y : SpacePoint) (hy : ‖y.2‖ ≤ 1) (x : SpacePoint) :
      ‖R y x‖ ≤ 4 * (W x * |p x|) := by
    have h := hcmp x y hy
    have ha : |W (x + y) - W x| ≤ 4 * W x := by
      rw [abs_le]
      constructor <;> linarith [hW x, hW (x + y)]
    unfold R
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hRi (y : SpacePoint) (hy : ‖y.2‖ ≤ 1) : Integrable (R y) :=
    (hi.const_mul 4).mono' (hRm y).aestronglyMeasurable (ae_of_all _ (hRb y hy))
  have hRt : Tendsto (fun y => ∫ x, R y x) (𝓝 0) (𝓝 0) := by
    have hzero : (∫ _x : SpacePoint, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 4 * (W x * |p x|))
      (Eventually.of_forall fun y => (hRm y).aestronglyMeasurable)
      ?_ (hi.const_mul 4) ?_
    · filter_upwards [hnear] with y hy
      exact ae_of_all _ (hRb y hy)
    · filter_upwards with x
      have hc : Continuous (fun y : SpacePoint => R y x) :=
        (((hWc.comp (continuous_const.add continuous_id)).sub
          continuous_const).abs).mul continuous_const
      simpa [R] using hc.tendsto 0
  have hlim := (tendsto_const_nhds (x := (3 : ℝ))).mul (ht.add hRt)
  rw [zero_add, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) _ hlim
  filter_upwards [hnear] with y hy
  have hmp : MeasurePreserving (fun x : SpacePoint => x + y) volume volume :=
    sp_translate_mp y.1 y.2
  have hsub : Integrable (fun x => |g (x + y) - g x|) :=
    ((hmp.integrable_comp_of_integrable hgi).sub hgi).abs
  rw [← integral_add hsub (hRi y hy), ← integral_const_mul]
  apply d_integral_mono_nonneg
    (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    ((hsub.add (hRi y hy)).const_mul 3)
  intro x
  change W x * |p (x + y) - p x| ≤
    3 * (|g (x + y) - g x| + R y x)
  have he : W (x + y) * (p (x + y) - p x) =
      (g (x + y) - g x) - (W (x + y) - W x) * p x := by
    unfold g
    ring
  calc
    _ ≤ 3 * W (x + y) * |p (x + y) - p x| :=
      mul_le_mul_of_nonneg_right (hcmp x y hy).2 (abs_nonneg _)
    _ = 3 * |W (x + y) * (p (x + y) - p x)| := by
      rw [abs_mul, abs_of_nonneg (hW _), mul_assoc]
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h := abs_sub_le (g (x + y) - g x) 0 ((W (x + y) - W x) * p x)
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, R] using h

set_option maxHeartbeats 1600000 in
private lemma sp_smear_error
    {K p : SpacePoint → ℝ} {δ ε A b : ℝ}
    (hK : SKernel K δ) (hKs : ∀ y, K y ≠ 0 → dist y 0 ≤ δ)
    (hpm : Measurable p) (hpn : ∀ x, 0 ≤ p x)
    (hpi : Integrable p)
    (hA : 0 < A) (hb : 0 < b) (hε : 0 < ε)
    (hpb : ∀ᵐ x ∂volume, p x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
    (hs : ∀ y : SpacePoint, dist y 0 ≤ δ →
      (∫ x : SpacePoint, ang x.2 ^ 2 * |p (x + y) - p x|) ≤ ε) :
    (∫ x : SpacePoint, ang x.2 ^ 2 * |sp_smear K p x - p x|) ≤ ε := by
  let F (z : SpacePoint × SpacePoint) :=
    K z.1 * (ang z.2.2 ^ 2 * |p (z.2 + z.1) - p z.2|)
  have hFm : Measurable F := by
    have hkc := hK.cont.measurable
    unfold F
    simp_rw [ang_sq]
    fun_prop
  have hFn (z : SpacePoint × SpacePoint) : 0 ≤ F z :=
    mul_nonneg (hK.nn _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hpi' : Integrable (fun x : SpacePoint => ang x.2 ^ 2 * |p x|) := by
    apply sp_weight_int hpm hA.le hb
    filter_upwards [hpb] with x hx
    rwa [abs_of_nonneg (hpn x)]
  have hsec (y : SpacePoint) : Integrable (fun x => F (y, x)) := by
    have hm : Measurable (fun x : SpacePoint => p (x + y)) :=
      hpm.comp (measurable_id.add measurable_const)
    have hg := sp_gauss_translate hA.le hb y.1 y.2 hpb
    have hi : Integrable (fun x : SpacePoint => ang x.2 ^ 2 * |p (x + y)|) := by
      apply sp_weight_int hm
        (show 0 ≤ A * Real.exp (b * ‖y.2‖ ^ 2) by positivity)
        (show 0 < b / 2 by positivity)
      filter_upwards [hg] with x hx
      rw [abs_of_nonneg (hpn _)]
      exact hx
    have hh : Integrable (fun x : SpacePoint =>
        ang x.2 ^ 2 * |p (x + y) - p x|) := by
      have hh' : Measurable (fun x : SpacePoint =>
          ang x.2 ^ 2 * |p (x + y) - p x|) := by
        simp_rw [ang_sq]
        fun_prop
      apply (hi.add hpi').mono' hh'.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      change _ ≤ ang x.2 ^ 2 * |p (x + y)| + ang x.2 ^ 2 * |p x|
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa using abs_sub_le (p (x + y)) 0 (p x)
    change Integrable (fun x : SpacePoint =>
      K y * (ang x.2 ^ 2 * |p (x + y) - p x|))
    exact hh.const_mul (K y)
  have hbound (y : SpacePoint) :
      (∫ x, F (y, x)) ≤ ε * K y := by
    change (∫ x : SpacePoint, K y * (ang x.2 ^ 2 * |p (x + y) - p x|)) ≤ ε * K y
    rw [integral_const_mul, mul_comm ε]
    by_cases hy : K y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (hs y (hKs y hy)) (hK.nn y)
  have houter : Integrable (fun y => ∫ x, F (y, x)) := by
    apply (hK.moments.int.const_mul ε).mono'
      (d_param_integral (μ := volume) F hFm).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => hFn (y, x))]
    exact hbound y
  have hFi : Integrable F
      ((volume : Measure SpacePoint).prod (volume : Measure SpacePoint)) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hsec, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFn _)] using houter
  have hswap := integral_integral_swap (f := fun y x => F (y, x)) hFi
  calc
    _ ≤ ∫ x, ∫ y, F (y, x) := by
      apply d_integral_mono_nonneg
        (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
        hFi.integral_prod_right
      intro x
      have he : sp_smear K p x - p x = ∫ y, K y * (p (x + y) - p x) := by
        simp_rw [mul_sub]
        rw [integral_sub (sp_smear_int hK hpi x)
          (hK.moments.int.mul_const (p x)), integral_mul_const]
        change sp_smear K p x - p x = sp_smear K p x - mass3D K * p x
        rw [hK.moments.mass, one_mul]
      rw [he]
      calc
        _ ≤ ang x.2 ^ 2 * ∫ y, |K y * (p (x + y) - p x)| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
        _ = _ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          simp only [F, abs_mul, abs_of_nonneg (hK.nn _)]
          ring
    _ = ∫ y, ∫ x, F (y, x) := hswap.symm
    _ ≤ ∫ y, ε * K y :=
      integral_mono houter (hK.moments.int.const_mul ε) hbound
    _ = ε := by
      rw [integral_const_mul]
      change ε * mass3D K = ε
      rw [hK.moments.mass, mul_one]


end BoltzmannRelaxation.PartII
