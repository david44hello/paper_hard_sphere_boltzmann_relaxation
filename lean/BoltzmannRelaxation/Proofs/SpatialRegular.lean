-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialBarrier
public import BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology



@[simp] lemma axis_zero (j : Fin 3) : axis j 0 = 0 := by ext i; simp [axis]
lemma axis_add (j : Fin 3) (a b : ℝ) : axis j (a + b) = axis j a + axis j b := by
  funext i
  by_cases hij : i = j <;> simp [axis, hij]

@[fun_prop] lemma axis_cont (j : Fin 3) : Continuous (axis j) := by
  apply continuous_pi
  intro i
  by_cases hij : i = j
  · simp only [axis, if_pos hij]
    fun_prop
  · simp [axis, hij, continuous_const]



abbrev SpacePath := ℝ → SpacePoint → ℝ

private lemma d_continuous_eq {g h : SpacePoint → ℝ}
    (hg : Continuous g) (hh : Continuous h) (he : g =ᵐ[volume] h) :
    g = h := by
  funext x
  by_contra hx
  let U := {y : SpacePoint | g y = h y}ᶜ
  have hu : IsOpen U := (isClosed_eq hg hh).isOpen_compl
  have hz : volume U = 0 := ae_iff.mp he
  exact (hu.measure_pos volume ⟨x, hx⟩).ne' hz

private lemma d_window_continuous
    (G : ℕ → SpacePath) (g : SpacePath)
    (hc : ∀ k, Continuous (Function.uncurry (G k)))
    (he : ∀ (t : ℝ) (k : ℕ), max t 0 ≤ (k : ℝ) → g t = G k (max t 0)) :
    Continuous (Function.uncurry g) := by
  let q : ℝ × SpacePoint → ℝ × SpacePoint := fun x => (max x.1 0, x.2)
  have hq : Continuous q := by
    unfold q
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt (max x.1 0)
  have hev : ∀ᶠ y in 𝓝 x, max y.1 0 < (k : ℝ) :=
    (hq.fst.tendsto x).eventually (gt_mem_nhds hk)
  change Tendsto (Function.uncurry g) (𝓝 x) (𝓝 (g x.1 x.2))
  rw [he x.1 k hk.le]
  refine (((hc k).comp hq).tendsto x).congr' ?_
  filter_upwards [hev] with y hy
  exact congrFun (he y.1 k hy.le).symm y.2

private abbrev DGrid := ℝ × ℝ × SpacePoint

private abbrev DField := DGrid → ℝ

private def DControlled (W : ℝ → Vec3 → ℝ) (F : DField) : Prop :=
  Continuous F ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : DGrid, |F z| ≤ C * W z.2.1 z.2.2.2

private structure DPicard (W : ℝ → Vec3 → ℝ) (M : DField → DField) : Prop where
  maps : ∀ F, DControlled W F → DControlled W (M F)
  contracts : ∀ F G, DControlled W F → DControlled W G →
    ∀ r D : ℝ, 0 ≤ D →
      (∀ t x, |F (r, t, x) - G (r, t, x)| ≤ D * W t x.2) →
      ∀ t x, |M F (r, t, x) - M G (r, t, x)| ≤ D / 2 * W t x.2

private lemma d_control_zero
    (W : ℝ → Vec3 → ℝ) :
    DControlled W (fun _ => 0) := by
  refine ⟨continuous_const, 0, le_rfl, ?_⟩
  intro z
  simp

private lemma d_control_difference
    {W : ℝ → Vec3 → ℝ} {F G : DField}
    (hF : DControlled W F) (hG : DControlled W G) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ z : DGrid, |F z - G z| ≤ D * W z.2.1 z.2.2.2 := by
  obtain ⟨A, hA, ha⟩ := hF.2
  obtain ⟨B, hB, hb⟩ := hG.2
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro z
  have h := abs_sub_le (F z) 0 (G z)
  simp only [sub_zero, zero_sub, abs_neg] at h
  rw [add_mul]
  exact h.trans (add_le_add (ha z) (hb z))

private lemma d_half_limit (C : ℝ) :
    Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := C)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))
  simpa only [mul_zero] using h

set_option maxHeartbeats 2400000 in
private lemma d_picard_fixed
    (W : ℝ → Vec3 → ℝ) (M : DField → DField)
    (hw : ∀ t v, 0 < W t v)
    (hwb : ∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J)
    (hM : DPicard W M) :
    ∃ F : DField, DControlled W F ∧ F = M F := by
  classical
  obtain ⟨J, hJ, hu⟩ := hwb
  let Z : DField := fun _ => 0
  let P (n : ℕ) := M^[n] Z
  have hzero : DControlled W Z := d_control_zero W
  have hsucc (n : ℕ) : P (n + 1) = M (P n) := by
    exact Function.iterate_succ_apply' M n Z
  have hP (n : ℕ) : DControlled W (P n) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      rw [hsucc]
      exact hM.maps _ ih
  obtain ⟨A, hA, hAb⟩ := (hM.maps Z hzero).2
  have hbound (n : ℕ) (z : DGrid) :
      |P n z| ≤ 2 * A * W z.2.1 z.2.2.2 := by
    induction n generalizing z with
    | zero =>
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact mul_nonneg (by positivity) (hw _ _).le
    | succ n ih =>
      rw [hsucc]
      have h := hM.contracts (P n) Z (hP n) hzero z.1 (2 * A)
        (by positivity) (by
          intro t x
          simpa only [Z, sub_zero] using ih (z.1, t, x))
        z.2.1 z.2.2
      have ht := abs_sub_le (M (P n) z) (M Z z) 0
      simp only [sub_zero] at ht
      change |M (P n) z - M Z z| ≤
        2 * A / 2 * W z.2.1 z.2.2.2 at h
      linarith only [h, ht, hAb z]
  let D (n : ℕ) := 2 * A * (1 / 2 : ℝ) ^ n
  have hD (n : ℕ) : 0 ≤ D n := by unfold D; positivity
  have hDs (n : ℕ) : D (n + 1) = D n / 2 := by
    unfold D
    rw [pow_succ]
    ring
  have hDl : Tendsto D atTop (𝓝 0) := d_half_limit (2 * A)
  have htail (n m : ℕ) (z : DGrid) :
      |P (n + m) z - P n z| ≤ D n * W z.2.1 z.2.2.2 := by
    induction n generalizing z with
    | zero =>
      simpa only [Nat.zero_add, P, Function.iterate_zero, id_eq, Z,
        sub_zero, D, pow_zero, mul_one] using hbound m z
    | succ n ih =>
      rw [Nat.succ_add, hsucc, hsucc, hDs]
      exact hM.contracts (P (n + m)) (P n) (hP _) (hP _)
        z.1 (D n) (hD n) (fun t x => ih (z.1, t, x)) z.2.1 z.2.2
  have hpair (n m : ℕ) (hnm : n ≤ m) (z : DGrid) :
      dist (P m z) (P n z) ≤ D n * W z.2.1 z.2.2.2 := by
    rw [Real.dist_eq]
    simpa only [Nat.add_sub_of_le hnm] using htail n (m - n) z
  have hDJ : Tendsto (fun n => D n * J) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDl.mul (tendsto_const_nhds (x := J))
  have hCauchy (z : DGrid) : CauchySeq (fun n => P n z) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hDJ.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
    refine ⟨N, ?_⟩
    intro m hm n hn
    have he : D N * J < ε / 2 := hN N le_rfl
    have hm' := (hpair N m hm z).trans
      (mul_le_mul_of_nonneg_left (hu _ _) (hD N))
    have hn' := (hpair N n hn z).trans
      (mul_le_mul_of_nonneg_left (hu _ _) (hD N))
    have ht := dist_triangle (P m z) (P N z) (P n z)
    rw [dist_comm (P N z) (P n z)] at ht
    change dist (P m z) (P n z) < ε
    linarith only [he, hm', hn', ht]
  choose F hF using fun z => cauchySeq_tendsto_of_complete (hCauchy z)
  have hclose (n : ℕ) (z : DGrid) :
      |F z - P n z| ≤ D n * W z.2.1 z.2.2.2 := by
    apply le_of_tendsto ((hF z).sub
      (tendsto_const_nhds (x := P n z))).abs
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa only [Real.dist_eq] using hpair n m hm z
  have hFu : TendstoUniformly P F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hDJ.eventually (gt_mem_nhds hε)] with n hn
    intro z
    have h := (hclose n z).trans
      (mul_le_mul_of_nonneg_left (hu _ _) (hD n))
    rw [Real.dist_eq]
    first
    | exact h.trans_lt hn
    | rw [abs_sub_comm]; exact h.trans_lt hn
  have hFc : Continuous F :=
    hFu.continuous (Eventually.of_forall fun n => (hP n).1).frequently
  have hFb : DControlled W F := by
    refine ⟨hFc, 2 * A, by positivity, ?_⟩
    intro z
    exact le_of_tendsto (hF z).abs
      (Eventually.of_forall fun n => hbound n z)
  refine ⟨F, hFb, ?_⟩
  funext z
  have h₁ (n : ℕ) :
      |M F z - P (n + 1) z| ≤ D (n + 1) * W z.2.1 z.2.2.2 := by
    rw [hsucc, hDs]
    exact hM.contracts F (P n) hFb (hP n) z.1 (D n) (hD n)
      (fun t x => hclose n (z.1, t, x)) z.2.1 z.2.2
  have h₂ (n : ℕ) :
      |F z - M F z| ≤ D n * W z.2.1 z.2.2.2 := by
    have ht := abs_sub_le (F z) (P (n + 1) z) (M F z)
    rw [abs_sub_comm (P (n + 1) z) (M F z)] at ht
    have ha := hclose (n + 1) z
    have hb := h₁ n
    rw [hDs] at ha hb
    linarith only [ht, ha, hb]
  have hlim := hDl.mul
    (tendsto_const_nhds (x := W z.2.1 z.2.2.2))
  rw [zero_mul] at hlim
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall h₂))
      (abs_nonneg _)))

private lemma d_picard_slice_unique
    {W : ℝ → Vec3 → ℝ} {M : DField → DField}
    (hM : DPicard W M) {F G : DField}
    (hF : DControlled W F) (hG : DControlled W G)
    (r : ℝ)
    (heF : ∀ t x, F (r, t, x) = M F (r, t, x))
    (heG : ∀ t x, G (r, t, x) = M G (r, t, x)) :
    ∀ t x, F (r, t, x) = G (r, t, x) := by
  obtain ⟨D, hD, hb⟩ := d_control_difference hF hG
  have hiter (n : ℕ) :
      ∀ t x, |F (r, t, x) - G (r, t, x)| ≤
        D * (1 / 2 : ℝ) ^ n * W t x.2 := by
    induction n with
    | zero =>
      intro t x
      simpa only [pow_zero, mul_one] using hb (r, t, x)
    | succ n ih =>
      intro t x
      rw [heF t x, heG t x, pow_succ,
        show D * ((1 / 2 : ℝ) ^ n * (1 / 2)) =
          D * (1 / 2 : ℝ) ^ n / 2 by ring]
      exact hM.contracts F G hF hG r _ (by positivity) ih t x
  intro t x
  have hlim := (d_half_limit D).mul (tendsto_const_nhds (x := W t x.2))
  rw [zero_mul] at hlim
  have h := ge_of_tendsto hlim
    (Eventually.of_forall fun n => hiter n t x)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

private noncomputable def d_evol_weight (d a l t : ℝ) (v : Vec3) : ℝ :=
  Real.exp (l * t) * Real.exp (-(d - a * t) * ‖v‖ ^ 2)

private lemma d_evol_weight_deriv (d a l : ℝ) (v : Vec3) (s : ℝ) :
    HasDerivAt (fun t => d_evol_weight d a l t v)
      ((l + a * ‖v‖ ^ 2) * d_evol_weight d a l s v) s := by
  have h₁ : HasDerivAt (fun t : ℝ => l * t) l s := by
    simpa using (hasDerivAt_id' s).const_mul l
  have h₂ : HasDerivAt (fun t : ℝ => -(d - a * t) * ‖v‖ ^ 2)
      (a * ‖v‖ ^ 2) s := by
    simpa using
      (((hasDerivAt_const s d).sub ((hasDerivAt_id' s).const_mul a)).neg.mul_const
        (‖v‖ ^ 2))
  unfold d_evol_weight
  convert h₁.exp.mul h₂.exp using 1 <;> ring

set_option maxHeartbeats 1200000 in
private lemma d_evol_rates
    (T d U : ℝ) (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 < U) :
    ∃ a l : ℝ, 0 < a ∧ 0 < l ∧
      (∀ t ∈ Icc (0 : ℝ) T, d / 2 ≤ d - a * t ∧ d - a * t ≤ d) ∧
      (∀ v : Vec3, U * ang v ≤ l + a * ‖v‖ ^ 2) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ v : Vec3,
        (∫ s in (0 : ℝ)..t, U * ang v * d_evol_weight d a l s v) ≤
          d_evol_weight d a l t v := by
  let a := d / (2 * (1 + T))
  have ha : 0 < a := by unfold a; positivity
  let l := U + U ^ 2 / (4 * a)
  have hl : 0 < l := by unfold l; positivity
  have hbal (v : Vec3) : U * ang v ≤ l + a * ‖v‖ ^ 2 := by
    have hv : ang v ≤ 1 + ‖v‖ := by
      nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
    have hy : U * ‖v‖ - a * ‖v‖ ^ 2 ≤ U ^ 2 / (4 * a) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * a)).mpr
      nlinarith [sq_nonneg (2 * a * ‖v‖ - U)]
    unfold l
    linarith [mul_le_mul_of_nonneg_left hv hU.le]
  refine ⟨a, l, ha, hl, ?_, hbal, ?_⟩
  · intro t ht
    have he : a * (1 + T) = d / 2 := by
      unfold a
      field_simp
    exact ⟨by linarith [mul_le_mul_of_nonneg_left ht.2 ha.le],
      sub_le_self _ (mul_nonneg ha.le ht.1)⟩
  · intro t ht v
    let W (s : ℝ) := d_evol_weight d a l s v
    have hw : Continuous W := by
      unfold W d_evol_weight
      fun_prop
    have hp (s : ℝ) : 0 < W s := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hi (c : ℝ) :
        IntervalIntegrable (fun s => c * W s) volume 0 t :=
      (continuous_const.mul hw).intervalIntegrable _ _
    have hft : (∫ s in (0 : ℝ)..t, (l + a * ‖v‖ ^ 2) * W s) =
        W t - W 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := W) (fun s _ => d_evol_weight_deriv d a l v s)
        (hi _)
    have hm : (∫ s in (0 : ℝ)..t, U * ang v * W s) ≤
        ∫ s in (0 : ℝ)..t, (l + a * ‖v‖ ^ 2) * W s := by
      rw [intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1]
      exact integral_mono (hi _).1 (hi _).1
        (fun s => mul_le_mul_of_nonneg_right (hbal v) (hp s).le)
    rw [hft] at hm
    exact hm.trans (sub_le_self _ (hp 0).le)

private noncomputable def d_evol_time (T t : ℝ) : ℝ :=
  max 0 (min t T)

private noncomputable def d_evol_clip (B b : ℝ) (F : DField)
    (z : DGrid) : ℝ :=
  max 0 (min (F z) (B * Real.exp (-b * ‖z.2.2.2‖ ^ 2)))

private noncomputable def d_evol_main (T B b : ℝ)
    (p : SpacePoint → ℝ) (F : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  let x := z.2.2
  p (shift3D (-t) x) +
    ∫ s in (0 : ℝ)..t,
      Q (fun w => d_evol_clip B b F
        (z.1, s, (shift3D (s - t) x).1, w)) x.2

private noncomputable def d_evol_slope (j : Fin 3)
    (g : SpacePath) (r : ℝ) (t : ℝ) (x : SpacePoint) : ℝ :=
  (g t (x.1 + axis j r, x.2) - g t x) / r

private noncomputable def d_evol_initial (j : Fin 3)
    (p D : SpacePoint → ℝ) (r : ℝ) (x : SpacePoint) : ℝ :=
  if r = 0 then D x else
    (p (x.1 + axis j r, x.2) - p x) / r

private noncomputable def d_evol_cross
    (p q : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus p q v - p v * nu q v

private noncomputable def d_evol_linear (j : Fin 3)
    (T : ℝ) (p D : SpacePoint → ℝ) (g : SpacePath)
    (F : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  let x := z.2.2
  let r := z.1
  d_evol_initial j p D r (shift3D (-t) x) +
    ∫ s in (0 : ℝ)..t,
      let y := (shift3D (s - t) x).1
      d_evol_cross (fun w => F (r, s, y, w))
        (fun w => g s (y + axis j r, w)) x.2 +
      d_evol_cross (fun w => g s (y, w))
        (fun w => F (r, s, y, w)) x.2

private lemma d_evol_shift_cancel (t : ℝ) (x : SpacePoint) :
    shift3D (-t) (shift3D t x) = x := by
  rw [shift3D_add, add_neg_cancel, shift3D_zero]

private lemma d_evol_shift_sub (s t : ℝ) (x : SpacePoint) :
    shift3D (s - t) (shift3D t x) = shift3D s x := by
  rw [shift3D_add, add_sub_cancel]

private lemma d_evol_time_mem (T t : ℝ) (hT : 0 ≤ T) :
    d_evol_time T t ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma d_evol_time_eq {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    d_evol_time T t = t := by
  simp only [d_evol_time, min_eq_left ht.2, max_eq_right ht.1]

private lemma d_evol_slope_cont (j : Fin 3)
    (g : SpacePath) (hg : Continuous (Function.uncurry g)) (r : ℝ) :
    Continuous (fun z : DGrid => d_evol_slope j g r z.2.1 z.2.2) := by
  have h₁ : Continuous (fun z : DGrid =>
      (z.2.1, z.2.2.1 + axis j r, z.2.2.2)) := by fun_prop
  have h₂ : Continuous (fun z : DGrid => z.2) := continuous_snd
  exact ((hg.comp h₁).sub (hg.comp h₂)).div_const r

private lemma d_evol_slope_control (j : Fin 3)
    {W : ℝ → Vec3 → ℝ} {B b : ℝ}
    (hB : 0 < B)
    (hw : ∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v)
    (g : SpacePath) (hg : Continuous (Function.uncurry g))
    (hb : ∀ t x, 0 ≤ g t x ∧
      g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (r : ℝ) :
    DControlled W (fun z => d_evol_slope j g r z.2.1 z.2.2) := by
  refine ⟨d_evol_slope_cont j g hg r, (2 * B) / |r|, by positivity, ?_⟩
  intro z
  let t := z.2.1
  let x := z.2.2
  let y : SpacePoint := (x.1 + axis j r, x.2)
  have hx : |g t x| ≤ B * W t x.2 := by
    rw [abs_of_nonneg (hb t x).1]
    exact (hb t x).2.trans (mul_le_mul_of_nonneg_left (hw _ _) hB.le)
  have hy : |g t y| ≤ B * W t x.2 := by
    rw [abs_of_nonneg (hb t y).1]
    exact (hb t y).2.trans (mul_le_mul_of_nonneg_left (hw t x.2) hB.le)
  have h := abs_sub_le (g t y) 0 (g t x)
  simp only [sub_zero, zero_sub, abs_neg] at h
  change |(g t y - g t x) / r| ≤ 2 * B / |r| * W t x.2
  rw [abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [h, hx, hy]) (abs_nonneg _)

set_option maxHeartbeats 1200000 in
private lemma d_evol_ae_limit
    (W : ℝ → Vec3 → ℝ) (M : DField → DField)
    (T B b : ℝ) (hB : 0 < B)
    (hw : ∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v)
    (f : SpacePath) (hf : IsMild3DSol 12 f)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : SpacePoint ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (hstep : ∀ F, DControlled W F →
      ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
        |F (0, t, x) - f t x| ≤ C * W t x.2) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
        |M F (0, t, x) - f t x| ≤ C / 2 * W t x.2)
    (F : DField) (hF : DControlled W F) (he : F = M F) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (fun x => F (0, t, x)) =ᵐ[volume] f t := by
  obtain ⟨A, hA, hAb⟩ := hF.2
  let C (n : ℕ) := (A + B) * (1 / 2 : ℝ) ^ n
  have hC (n : ℕ) : 0 ≤ C n := by unfold C; positivity
  have hiter (n : ℕ) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
        |F (0, t, x) - f t x| ≤ C n * W t x.2 := by
    induction n with
    | zero =>
      intro t ht
      filter_upwards [hgauss t ht.1] with x hx
      have h := abs_sub_le (F (0, t, x)) 0 (f t x)
      simp only [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (hf.nonneg t ht.1 x)] at h
      have hfb := hx.trans (mul_le_mul_of_nonneg_left (hw t x.2) hB.le)
      simp only [C, pow_zero, mul_one, add_mul]
      exact h.trans (add_le_add (hAb (0, t, x)) hfb)
    | succ n ih =>
      have hs := hstep F hF (C n) (hC n) ih
      have hsc : C (n + 1) = C n / 2 := by
        unfold C
        rw [pow_succ]
        ring
      intro t ht
      filter_upwards [hs t ht] with x hx
      rw [hsc, congrFun he (0, t, x)]
      exact hx
  intro t ht
  have hall : ∀ᵐ x : SpacePoint ∂volume, ∀ n : ℕ,
      |F (0, t, x) - f t x| ≤ C n * W t x.2 :=
    ae_all_iff.mpr fun n => hiter n t ht
  filter_upwards [hall] with x hx
  have hlim : Tendsto C atTop (𝓝 0) := d_half_limit (A + B)
  have h := hlim.mul (tendsto_const_nhds (x := W t x.2))
  rw [zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto h (Eventually.of_forall hx)) (abs_nonneg _)))

private lemma d_evol_derivative (j : Fin 3)
    {W : ℝ → Vec3 → ℝ} {N : DField → DField}
    (hN : DPicard W N)
    (hw : ∀ t v, 0 < W t v)
    (hwb : ∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J)
    (g : SpacePath)
    (hs : ∀ r : ℝ, r ≠ 0 →
      DControlled W (fun z => d_evol_slope j g r z.2.1 z.2.2))
    (he : ∀ r : ℝ, r ≠ 0 → ∀ t x,
      d_evol_slope j g r t x =
        N (fun z => d_evol_slope j g r z.2.1 z.2.2) (r, t, x)) :
    ∃ dg : SpacePath, Continuous (Function.uncurry dg) ∧
      ∀ t, ∀ x : Torus3, ∀ v : Vec3,
        HasDerivAt (fun r : ℝ => g t (x + axis j r, v)) (dg t (x, v)) 0 := by
  obtain ⟨H, hH, hfix⟩ := d_picard_fixed W N hw hwb hN
  let dg : SpacePath := fun t x => H (0, t, x)
  have hdc : Continuous (Function.uncurry dg) :=
    hH.1.comp (continuous_const.prodMk continuous_id)
  have hquot (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : SpacePoint) :
      H (r, t, x) = d_evol_slope j g r t x := by
    exact d_picard_slice_unique hN hH (hs r hr) r
      (fun s y => congrFun hfix (r, s, y)) (he r hr) t x
  refine ⟨dg, hdc, ?_⟩
  intro t x v
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous (fun r : ℝ => H (r, t, x, v)) :=
    hH.1.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun r : ℝ => H (r, t, x, v))
      (𝓝[≠] 0) (𝓝 (dg t (x, v))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  rw [hquot r hr']
  simp [slope_def_field, d_evol_slope]

private noncomputable def d_evol_major (m : ℝ) (w : Vec3) : ℝ :=
  (1 + ‖w‖) * Real.exp (-m * ‖w‖ ^ 2)

private noncomputable def d_evol_J (m : ℝ) : ℝ :=
  (∫ w, d_evol_major m w) + 1

private lemma d_evol_major_nn (m : ℝ) (w : Vec3) :
    0 ≤ d_evol_major m w := by
  unfold d_evol_major
  positivity

private lemma d_evol_J_pos (m : ℝ) : 0 < d_evol_J m := by
  unfold d_evol_J
  exact add_pos_of_nonneg_of_pos
    (integral_nonneg (d_evol_major_nn m)) zero_lt_one

set_option maxHeartbeats 1600000 in
private lemma d_evol_major_int {m : ℝ} (hm : 0 < m) :
    Integrable (d_evol_major m) := by
  let H : Vec3 → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (‖w‖ * d_evol_major m w)
  have hH : Measurable H := by
    unfold H d_evol_major
    fun_prop
  have h₂ : Integrable (fun r : ℝ =>
      r ^ 2 * Real.exp (-m * r ^ 2)) := by
    simpa [Real.rpow_two, sq_abs, Real.norm_eq_abs] using
      (integrable_rpow_mul_exp_neg_mul_sq hm (s := (2 : ℝ)) (by norm_num))
  have h₃ : Integrable (fun r : ℝ =>
      |r| ^ (3 : ℕ) * Real.exp (-m * r ^ 2)) := by
    have h : Integrable (fun r : ℝ => r ^ (3 : ℕ) * Real.exp (-m * r ^ 2)) := by
      simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        integrable_rpow_mul_exp_neg_mul_sq hm (s := (3 : ℝ)) (by norm_num)
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)] using h.norm
  let R (r : ℝ) := r ^ 2 * Real.exp (-m * r ^ 2) +
    |r| ^ (3 : ℕ) * Real.exp (-m * r ^ 2)
  have hRi : Integrable R := h₂.add h₃
  have hRn (r : ℝ) : 0 ≤ R r := by unfold R; positivity
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (R r)) < ⊤ := by
    have h := (hRi.integrableOn (s := Ioi 0)).2
    rw [hasFiniteIntegral_iff_norm] at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hRn _)] using h
  have he : (∫⁻ w : Vec3, ENNReal.ofReal (d_evol_major m w)) =
      ∫⁻ w : Vec3, H w / ENNReal.ofReal ‖0 - w‖ := by
    apply lintegral_congr_ae
    have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : Vec3))
    filter_upwards [hn] with w hw
    have hp := norm_pos_iff.mpr hw
    simp only [H, zero_sub, norm_neg, ENNReal.ofReal_mul hp.le]
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hr (ω : Sphere2) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * H (0 + r • ω.1)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (R r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
    have hn : ‖(0 : Vec3) + r • ω.1‖ = r := by
      rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hr', hω, mul_one]
    simp only [H, d_evol_major, hn, R, abs_of_pos hr',
      ← ENNReal.ofReal_mul hr'.le]
    congr 1
    ring
  have hmc : Continuous (d_evol_major m) := by
    unfold d_evol_major
    fun_prop
  refine ⟨hmc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (d_evol_major_nn m _)]
  rw [he, lintegral_div_norm_eq_sphere_radial 0 H hH]
  simp_rw [hr]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hfin (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)

private def DEBound (c A : ℝ) (p : Vec3 → ℝ) : Prop :=
  ∀ w, |p w| ≤ A * Real.exp (-c * ‖w‖ ^ 2)

private structure DEVel (m : ℝ) (p : Vec3 → ℝ) : Prop where
  meas : Measurable p
  bound : ∃ A : ℝ, 0 ≤ A ∧ DEBound m A p

private lemma d_evol_bound_weaken {m c A : ℝ} {p : Vec3 → ℝ}
    (hA : 0 ≤ A) (hmc : m ≤ c) (hp : DEBound c A p) :
    DEBound m A p := by
  intro w
  exact (hp w).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hmc) (sq_nonneg _))) hA)

private lemma d_evol_vel_sub {m : ℝ} {p q : Vec3 → ℝ}
    (hp : DEVel m p) (hq : DEVel m q) :
    DEVel m (fun w => p w - q w) := by
  obtain ⟨A, hA, ha⟩ := hp.bound
  obtain ⟨B, hB, hb⟩ := hq.bound
  refine ⟨hp.meas.sub hq.meas, A + B, add_nonneg hA hB, ?_⟩
  intro w
  have h := abs_sub_le (p w) 0 (q w)
  simp only [sub_zero, zero_sub, abs_neg] at h
  rw [add_mul]
  exact h.trans (add_le_add (ha w) (hb w))

private lemma d_evol_vel_scale {m : ℝ} {p : Vec3 → ℝ}
    (hp : DEVel m p) (a : ℝ) :
    DEVel m (fun w => a * p w) := by
  obtain ⟨A, hA, ha⟩ := hp.bound
  refine ⟨measurable_const.mul hp.meas, |a| * A, by positivity, ?_⟩
  intro w
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)

private noncomputable abbrev d_evol_μ : Measure (Vec3 × Sphere2) :=
  (volume : Measure Vec3).prod sphereProb

private noncomputable def d_evol_gain (p q : Vec3 → ℝ) (v : Vec3)
    (z : Vec3 × Sphere2) : ℝ :=
  ‖v - z.1‖ * (p (vPost v z.1 z.2.1) * q (wPost v z.1 z.2.1))

private noncomputable def d_evol_loss (p q : Vec3 → ℝ) (v : Vec3)
    (z : Vec3 × Sphere2) : ℝ :=
  ‖v - z.1‖ * (p v * q z.1)

private noncomputable def d_evol_kernel (p q : Vec3 → ℝ) (v : Vec3)
    (z : Vec3 × Sphere2) : ℝ :=
  d_evol_gain p q v z - d_evol_loss p q v z

private lemma d_evol_major_prod {m : ℝ} (hm : 0 < m) :
    Integrable (fun z : Vec3 × Sphere2 => d_evol_major m z.1) d_evol_μ := by
  have hi : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
    integrable_const _
  simpa only [mul_one] using (d_evol_major_int hm).mul_prod hi

private lemma d_evol_major_integral {m : ℝ} (hm : 0 < m) :
    (∫ z : Vec3 × Sphere2, d_evol_major m z.1 ∂d_evol_μ) =
      ∫ w, d_evol_major m w := by
  rw [integral_prod _ (d_evol_major_prod hm)]
  simp

set_option maxHeartbeats 1200000 in
private lemma d_evol_product_bound
    {m c A B : ℝ} (hmc : m ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p q : Vec3 → ℝ} (hp : DEBound c A p) (hq : DEBound c B q)
    (v w x y : Vec3)
    (he : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    |‖v - w‖ * (p x * q y)| ≤
      (A * B * ang v * Real.exp (-c * ‖v‖ ^ 2)) * d_evol_major m w := by
  have ha := ang_pos v
  have hdist : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
    have h := mul_le_mul_of_nonneg_right (one_le_ang v) (norm_nonneg w)
    linarith [norm_sub_le v w, norm_le_ang v]
  have hxy : Real.exp (-c * ‖x‖ ^ 2) * Real.exp (-c * ‖y‖ ^ 2) =
      Real.exp (-c * ‖v‖ ^ 2) * Real.exp (-c * ‖w‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, he]
  have hw : Real.exp (-c * ‖w‖ ^ 2) ≤ Real.exp (-m * ‖w‖ ^ 2) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hmc) (sq_nonneg _))
  rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul]
  calc
    _ ≤ (ang v * (1 + ‖w‖)) *
        ((A * Real.exp (-c * ‖x‖ ^ 2)) *
          (B * Real.exp (-c * ‖y‖ ^ 2))) :=
      mul_le_mul hdist
        (mul_le_mul (hp x) (hq y) (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = (A * B * ang v * Real.exp (-c * ‖v‖ ^ 2)) *
        ((1 + ‖w‖) * Real.exp (-c * ‖w‖ ^ 2)) := by
      rw [mul_mul_mul_comm A _ B _, hxy]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)

private lemma d_evol_kernel_bounds
    {m c A B : ℝ} (hmc : m ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p q : Vec3 → ℝ} (hp : DEBound c A p) (hq : DEBound c B q)
    (v : Vec3) (z : Vec3 × Sphere2) :
    let R := (A * B * ang v * Real.exp (-c * ‖v‖ ^ 2)) * d_evol_major m z.1
    |d_evol_gain p q v z| ≤ R ∧
      |d_evol_loss p q v z| ≤ R ∧
      |d_evol_kernel p q v z| ≤ 2 * R := by
  have hg := d_evol_product_bound hmc hA hB hp hq v z.1
    _ _ (norm_sq_vPost_add_wPost v z.1 z.2)
  have hl := d_evol_product_bound hmc hA hB hp hq v z.1 v z.1 rfl
  refine ⟨hg, hl, ?_⟩
  have ht := abs_sub_le (d_evol_gain p q v z) 0 (d_evol_loss p q v z)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  unfold d_evol_kernel
  rw [two_mul]
  exact ht.trans (add_le_add hg hl)

set_option maxHeartbeats 1600000 in
private lemma d_evol_cross_rep {m : ℝ} (hm : 0 < m)
    {p q : Vec3 → ℝ} (hp : DEVel m p) (hq : DEVel m q) (v : Vec3) :
    Integrable (d_evol_kernel p q v) d_evol_μ ∧
      d_evol_cross p q v = ∫ z, d_evol_kernel p q v z ∂d_evol_μ := by
  obtain ⟨A, hA, ha⟩ := hp.bound
  obtain ⟨B, hB, hb⟩ := hq.bound
  let R := A * B * ang v * Real.exp (-m * ‖v‖ ^ 2)
  have hi := (d_evol_major_prod hm).const_mul R
  have hpm := hp.meas
  have hqm := hq.meas
  have hgm : Measurable (d_evol_gain p q v) := by
    unfold d_evol_gain vPost wPost
    fun_prop
  have hlm : Measurable (d_evol_loss p q v) := by
    unfold d_evol_loss
    fun_prop
  have hg : Integrable (d_evol_gain p q v) d_evol_μ := by
    apply hi.mono' hgm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (d_evol_kernel_bounds le_rfl hA hB ha hb v z).1
  have hl : Integrable (d_evol_loss p q v) d_evol_μ := by
    apply hi.mono' hlm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (d_evol_kernel_bounds le_rfl hA hB ha hb v z).2.1
  refine ⟨hg.sub hl, ?_⟩
  have he : (∫ z, d_evol_loss p q v z ∂d_evol_μ) = p v * nu q v := by
    rw [integral_prod _ hl]
    have hh (w : Vec3) :
        (∫ σ : Sphere2, d_evol_loss p q v (w, σ) ∂sphereProb) =
          p v * (‖v - w‖ * q w) := by
      simp only [d_evol_loss, integral_const, probReal_univ, one_smul]
      ring
    simp_rw [hh]
    rw [integral_const_mul]
    rfl
  unfold d_evol_kernel d_evol_cross
  rw [integral_sub hg hl, he, integral_prod _ hg]
  rfl

set_option maxHeartbeats 1200000 in
private lemma d_evol_cross_bound
    {m c A B : ℝ} (hm : 0 < m) (hmc : m ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p q : Vec3 → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp : DEBound c A p) (hq : DEBound c B q) (v : Vec3) :
    |d_evol_cross p q v| ≤
      2 * A * B * d_evol_J m * ang v * Real.exp (-c * ‖v‖ ^ 2) := by
  have hp' : DEVel m p :=
    ⟨hpm, A, hA, d_evol_bound_weaken hA hmc hp⟩
  have hq' : DEVel m q :=
    ⟨hqm, B, hB, d_evol_bound_weaken hB hmc hq⟩
  obtain ⟨hi, he⟩ := d_evol_cross_rep hm hp' hq' v
  let R := A * B * ang v * Real.exp (-c * ‖v‖ ^ 2)
  have hR : 0 ≤ R := by
    have := ang_pos v
    unfold R
    positivity
  rw [he]
  calc
    _ ≤ ∫ z, |d_evol_kernel p q v z| ∂d_evol_μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : Vec3 × Sphere2, 2 * R * d_evol_major m z.1 ∂d_evol_μ := by
      apply integral_mono hi.abs ((d_evol_major_prod hm).const_mul (2 * R))
      intro z
      dsimp only
      rw [mul_assoc]
      exact (d_evol_kernel_bounds hmc hA hB hp hq v z).2.2
    _ = 2 * R * ∫ w, d_evol_major m w := by
      rw [integral_const_mul, d_evol_major_integral hm]
    _ ≤ 2 * R * d_evol_J m :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (by positivity)
    _ = _ := by unfold R; ring

set_option maxHeartbeats 1600000 in
private lemma d_evol_cross_delta {m : ℝ} (hm : 0 < m)
    {p q f g : Vec3 → ℝ}
    (hp : DEVel m p) (hq : DEVel m q)
    (hf : DEVel m f) (hg : DEVel m g)
    (a : ℝ) (v : Vec3) :
    a * (d_evol_cross p q v - d_evol_cross f g v) =
      d_evol_cross (fun w => a * (p w - f w)) q v +
        d_evol_cross f (fun w => a * (q w - g w)) v := by
  obtain ⟨hi, he⟩ := d_evol_cross_rep hm hp hq v
  obtain ⟨hi', he'⟩ := d_evol_cross_rep hm hf hg v
  obtain ⟨hj, hj'⟩ := d_evol_cross_rep hm
    (d_evol_vel_scale (d_evol_vel_sub hp hf) a) hq v
  obtain ⟨hk, hk'⟩ := d_evol_cross_rep hm hf
    (d_evol_vel_scale (d_evol_vel_sub hq hg) a) v
  rw [he, he', hj', hk', ← integral_sub hi hi',
    ← integral_const_mul, ← integral_add hj hk]
  apply integral_congr_ae
  filter_upwards with z
  unfold d_evol_kernel d_evol_gain d_evol_loss
  ring

private lemma d_evol_cross_sub_left {m : ℝ} (hm : 0 < m)
    {p q f : Vec3 → ℝ}
    (hp : DEVel m p) (hq : DEVel m q) (hf : DEVel m f) (v : Vec3) :
    d_evol_cross p q v - d_evol_cross f q v =
      d_evol_cross (fun w => p w - f w) q v := by
  have h := d_evol_cross_delta hm hp hq hf hq 1 v
  simpa [d_evol_cross, Qplus, nu] using h

private lemma d_evol_cross_sub_right {m : ℝ} (hm : 0 < m)
    {p q g : Vec3 → ℝ}
    (hp : DEVel m p) (hq : DEVel m q) (hg : DEVel m g) (v : Vec3) :
    d_evol_cross p q v - d_evol_cross p g v =
      d_evol_cross p (fun w => q w - g w) v := by
  have h := d_evol_cross_delta hm hp hq hp hg 1 v
  simpa [d_evol_cross, Qplus, nu] using h

private def DEField (m : ℝ) (P : DField) : Prop :=
  Continuous P ∧ ∃ A : ℝ, 0 ≤ A ∧
    ∀ z : DGrid, |P z| ≤ A * Real.exp (-m * ‖z.2.2.2‖ ^ 2)

private noncomputable def d_evol_at (P : DField) (z : DGrid)
    (w : Vec3) : ℝ :=
  P (z.1, z.2.1, z.2.2.1, w)

private lemma d_evol_at_vel {m : ℝ} {P : DField}
    (hP : DEField m P) (z : DGrid) :
    DEVel m (d_evol_at P z) := by
  obtain ⟨A, hA, hb⟩ := hP.2
  have hc : Continuous (d_evol_at P z) :=
    hP.1.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  exact ⟨hc.measurable, A, hA, fun w => hb (z.1, z.2.1, z.2.2.1, w)⟩

private noncomputable def d_evol_pair (P R : DField) (z : DGrid) : ℝ :=
  d_evol_cross (d_evol_at P z) (d_evol_at R z) z.2.2.2

set_option maxHeartbeats 2400000 in
private lemma d_evol_pair_cont {m : ℝ} (hm : 0 < m)
    {P R : DField} (hP : DEField m P) (hR : DEField m R) :
    Continuous (d_evol_pair P R) := by
  obtain ⟨A, hA, ha⟩ := hP.2
  obtain ⟨B, hB, hb⟩ := hR.2
  let K (z : DGrid) :=
    d_evol_kernel (d_evol_at P z) (d_evol_at R z) z.2.2.2
  have hrep (z : DGrid) :
      Integrable (K z) d_evol_μ ∧
        d_evol_pair P R z = ∫ y, K z y ∂d_evol_μ :=
    d_evol_cross_rep hm (d_evol_at_vel hP z) (d_evol_at_vel hR z) _
  have hPc := hP.1
  have hRc := hR.1
  have hKc (y : Vec3 × Sphere2) : Continuous (fun z => K z y) := by
    have hv1 : Continuous (fun z : DGrid => vPost z.2.2.2 y.1 y.2.1) := by
      unfold vPost; fun_prop
    have hw1 : Continuous (fun z : DGrid => wPost z.2.2.2 y.1 y.2.1) := by
      unfold wPost; fun_prop
    have hnorm : Continuous (fun z : DGrid => ‖z.2.2.2 - y.1‖) := by fun_prop
    have hP1 : Continuous (fun z : DGrid =>
        P (z.1, z.2.1, z.2.2.1, vPost z.2.2.2 y.1 y.2.1)) :=
      hPc.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk hv1)))
    have hR1 : Continuous (fun z : DGrid =>
        R (z.1, z.2.1, z.2.2.1, wPost z.2.2.2 y.1 y.2.1)) :=
      hRc.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk hw1)))
    have hR2 : Continuous (fun z : DGrid => R (z.1, z.2.1, z.2.2.1, y.1)) :=
      hRc.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_const)))
    have hP2 : Continuous (fun z : DGrid => P (z.1, z.2.1, z.2.2.1, z.2.2.2)) :=
      hPc.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)))
    exact (hnorm.mul (hP1.mul hR1)).sub (hnorm.mul (hP2.mul hR2))
  have he : d_evol_pair P R = fun z => ∫ y, K z y ∂d_evol_μ :=
    funext fun z => (hrep z).2
  rw [he, continuous_iff_continuousAt]
  intro z
  let C := ang z.2.2.2 + 1
  have hC : 0 < C := add_pos (ang_pos _) zero_lt_one
  have hc : Continuous (fun x : DGrid => ang x.2.2.2) := by
    unfold ang angR
    fun_prop
  have hnear : ∀ᶠ x in 𝓝 z, ang x.2.2.2 < C :=
    (hc.tendsto z).eventually (gt_mem_nhds
      (show ang z.2.2.2 < C by unfold C; linarith))
  change Tendsto (fun x => ∫ y, K x y ∂d_evol_μ) (𝓝 z)
    (𝓝 (∫ y, K z y ∂d_evol_μ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : Vec3 × Sphere2 => (2 * (A * B * C)) * d_evol_major m y.1)
    (Eventually.of_forall fun x => (hrep x).1.aestronglyMeasurable)
    ?_ ((d_evol_major_prod hm).const_mul _) (ae_of_all _ fun y => (hKc y).tendsto z)
  filter_upwards [hnear] with x hx
  filter_upwards with y
  have hp : DEBound m A (d_evol_at P x) :=
    fun w => ha (x.1, x.2.1, x.2.2.1, w)
  have hq : DEBound m B (d_evol_at R x) :=
    fun w => hb (x.1, x.2.1, x.2.2.1, w)
  have h := (d_evol_kernel_bounds le_rfl hA hB hp hq x.2.2.2 y).2.2
  have hexp : Real.exp (-m * ‖x.2.2.2‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sq_nonneg _))
  have hc' : A * B * ang x.2.2.2 * Real.exp (-m * ‖x.2.2.2‖ ^ 2) ≤
      A * B * C :=
    (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hA hB) (ang_pos _).le) hexp).trans
      (mul_le_mul_of_nonneg_left hx.le (mul_nonneg hA hB))
  rw [Real.norm_eq_abs, mul_assoc 2]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc' (d_evol_major_nn _ _)) (by norm_num))

private lemma d_evol_shift_cont :
    Continuous (fun z : ℝ × SpacePoint => shift3D z.1 z.2) := by
  unfold shift3D
  fun_prop

private lemma d_evol_time_cont (T : ℝ) :
    Continuous (d_evol_time T) :=
  continuous_const.max (continuous_id.min continuous_const)

set_option maxHeartbeats 1600000 in
private lemma d_evol_integral_cont
    (T : ℝ) (hT : 0 ≤ T) (H : DField) (hH : Continuous H) :
    Continuous (fun z : DGrid =>
      ∫ s in (0 : ℝ)..d_evol_time T z.2.1,
        H (z.1, s, shift3D (s - d_evol_time T z.2.1) z.2.2)) := by
  classical
  let τ (z : DGrid) := d_evol_time T z.2.1
  have hτ : Continuous τ := (d_evol_time_cont T).comp continuous_snd.fst
  let F (p : DGrid × ℝ) :=
    H (p.1.1, p.2, shift3D (p.2 - τ p.1) p.1.2.2)
  have hF : Continuous F :=
    hH.comp (continuous_fst.fst.prodMk
      (continuous_snd.prodMk (d_evol_shift_cont.comp
        ((continuous_snd.sub (hτ.comp continuous_fst)).prodMk
          continuous_fst.snd.snd))))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let G (z : DGrid) := (Iic (τ z)).indicator (fun s => F (z, s))
  have hG (z : DGrid) : Integrable (G z) μ := by
    have hc : Continuous (fun s => F (z, s)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have hi : Integrable (fun s => F (z, s)) μ :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hi.indicator measurableSet_Iic
  have he (z : DGrid) :
      (∫ s, G z s ∂μ) = ∫ s in (0 : ℝ)..τ z, F (z, s) := by
    have ht : τ z ∈ Icc (0 : ℝ) T := d_evol_time_mem _ _ hT
    have hs : Iic (τ z) ∩ Ioc (0 : ℝ) T = Ioc 0 (τ z) := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    unfold G μ
    rw [integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hs,
      intervalIntegral.integral_of_le ht.1]
  change Continuous (fun z => ∫ s in (0 : ℝ)..τ z, F (z, s))
  simp_rw [← he]
  rw [continuous_iff_continuousAt]
  intro z
  let S := Metric.closedBall z 1 ×ˢ Icc (0 : ℝ) T
  have hS : IsCompact S := (isCompact_closedBall z 1).prod isCompact_Icc
  obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn
    ⟨(z, 0), Metric.mem_closedBall.mpr (by simp), le_rfl, hT⟩
    hF.norm.continuousOn
  have hi : Integrable (fun _ : ℝ => ‖F a‖) μ :=
    integrableOn_const (by simp)
  have hne : ∀ᵐ s ∂μ, s ≠ τ z :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  change Tendsto (fun x => ∫ s, G x s ∂μ) (𝓝 z) (𝓝 (∫ s, G z s ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖F a‖)
    (Eventually.of_forall fun x => (hG x).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases h : s ∈ Iic (τ x)
    · rw [show G x s = F (x, s) from Set.indicator_of_mem h _]
      exact hmax ⟨Metric.ball_subset_closedBall hx, hs.1.le, hs.2⟩
    · rw [show G x s = 0 from Set.indicator_of_notMem h _, norm_zero]
      exact norm_nonneg _
  · filter_upwards [hne] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · have hc : Continuous (fun x => F (x, s)) :=
        hF.comp (continuous_id.prodMk continuous_const)
      have hz : G z s = F (z, s) := Set.indicator_of_mem h.le _
      rw [hz]
      refine (hc.tendsto z).congr' ?_
      filter_upwards [(hτ.tendsto z).eventually (lt_mem_nhds h)] with x hx
      exact (Set.indicator_of_mem (show s ∈ Iic (τ x) from le_of_lt hx)
        (fun t => F (x, t))).symm
    · have hz : G z s = 0 := Set.indicator_of_notMem (not_le.mpr h) _
      rw [hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [(hτ.tendsto z).eventually (gt_mem_nhds h)] with x hx
      exact (Set.indicator_of_notMem (show s ∉ Iic (τ x) from not_le.mpr hx)
        (fun t => F (x, t))).symm

private lemma d_evol_initial_deriv (j : Fin 3)
    (p D : SpacePoint → ℝ)
    (hd : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + axis j r, v)) (D (x, v)) 0)
    (x : SpacePoint) (r s : ℝ) :
    HasDerivAt (fun t : ℝ => p (x.1 + axis j (t * r), x.2))
      (D (x.1 + axis j (s * r), x.2) * r) s := by
  let y := x.1 + axis j (s * r)
  have h₁ : HasDerivAt (fun t : ℝ => p (y + axis j t, x.2))
      (D (y, x.2)) (s * r - s * r) := by
    rw [sub_self]
    exact hd _ _
  have h₂ : HasDerivAt (fun t : ℝ => t * r - s * r) r s := by
    simpa using ((hasDerivAt_id' s).mul_const r).sub_const (s * r)
  have h := HasDerivAt.comp (h := fun t : ℝ => t * r - s * r) s h₁ h₂
  have he (t : ℝ) :
      y + axis j (t * r - s * r) =
        x.1 + axis j (t * r) := by
    unfold y
    rw [add_assoc, ← axis_add, add_sub_cancel]
  simpa only [Function.comp_def, he, y] using h

set_option maxHeartbeats 1600000 in
private lemma d_evol_initial_data (j : Fin 3)
    {p D : SpacePoint → ℝ} {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hDc : Continuous D)
    (hder : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + axis j r, v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2)) :
    Continuous (fun z : ℝ × SpacePoint => d_evol_initial j p D z.1 z.2) ∧
      ∀ r x, |d_evol_initial j p D r x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2) := by
  let F (z : ℝ × SpacePoint) (s : ℝ) :=
    D (z.2.1 + axis j (s * z.1), z.2.2)
  have hc (z : ℝ × SpacePoint) : Continuous (F z) :=
    hDc.comp ((continuous_const.add
      ((axis_cont j).comp (continuous_id.mul continuous_const))).prodMk
        continuous_const)
  have hi (z : ℝ × SpacePoint) : IntegrableOn (F z) (Ioc (0 : ℝ) 1) :=
    (hc z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (r : ℝ) (x : SpacePoint) :
      d_evol_initial j p D r x = ∫ s in Ioc (0 : ℝ) 1, F (r, x) s := by
    by_cases hr : r = 0
    · subst r
      simp [d_evol_initial, F, setIntegral_const, Measure.real,
        Real.volume_Ioc, smul_eq_mul]
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => p (x.1 + axis j (t * r), x.2))
      (a := (0 : ℝ)) (b := 1)
      (fun s _ => d_evol_initial_deriv j p D hder x r s)
      (((hc (r, x)).mul continuous_const).intervalIntegrable 0 1)
    change (∫ s in (0 : ℝ)..1, F (r, x) s * r) = _ at hft
    rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const] at hft
    simp only [one_mul, zero_mul, axis_zero, add_zero] at hft
    rw [d_evol_initial, if_neg hr, div_eq_iff hr]
    exact hft.symm
  constructor
  · simp_rw [he]
    rw [continuous_iff_continuousAt]
    intro z
    change Tendsto (fun y => ∫ s in Ioc (0 : ℝ) 1, F y s)
      (𝓝 z) (𝓝 (∫ s in Ioc (0 : ℝ) 1, F z s))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => L)
      (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
      (Eventually.of_forall fun y => ae_of_all _ fun s => ?_)
      (integrableOn_const (by simp)) ?_
    · rw [Real.norm_eq_abs]
      exact (hDb _).trans (mul_le_of_le_one_right hL.le
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _))))
    · filter_upwards with s
      have h : Continuous (fun y : ℝ × SpacePoint => F y s) :=
        hDc.comp ((continuous_snd.fst.add
          ((axis_cont j).comp (continuous_const.mul continuous_fst))).prodMk
            continuous_snd.snd)
      exact h.tendsto z
  · intro r x
    rw [he]
    let A := L * Real.exp (-d * ‖x.2‖ ^ 2)
    have hA : IntegrableOn (fun _ : ℝ => A) (Ioc 0 1) :=
      integrableOn_const (by simp)
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) 1, |F (r, x) s| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _s in Ioc (0 : ℝ) 1, A :=
        integral_mono (hi _).abs hA (fun s => hDb _)
      _ = _ := by
        rw [setIntegral_const]
        simp [A, Measure.real, Real.volume_Ioc, smul_eq_mul]

private structure DEWindow (T B b d m : ℝ) (W : ℝ → Vec3 → ℝ) : Prop where
  pos : 0 < m
  base : m ≤ b
  cont : Continuous (Function.uncurry W)
  clamp : ∀ t v, W (d_evol_time T t) v = W t v
  upper : ∃ J : ℝ, 0 < J ∧
    ∀ t v, W t v ≤ J * Real.exp (-m * ‖v‖ ^ 2)
  lower : ∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v
  lowerD : ∀ t v, Real.exp (-d * ‖v‖ ^ 2) ≤ W t v
  shape : ∀ t, ∃ c k : ℝ, m ≤ c ∧ c ≤ b ∧ 0 < k ∧
    ∀ v, W t v = k * Real.exp (-c * ‖v‖ ^ 2)
  integral : ∀ t ∈ Icc (0 : ℝ) T, ∀ v,
    (∫ s in (0 : ℝ)..t, 4 * B * d_evol_J m * ang v * W s v) ≤
      W t v / 2

set_option maxHeartbeats 2400000 in
private lemma d_evol_window
    (T B b d : ℝ) (hT : 0 ≤ T) (hB : 0 < B)
    (hb : 0 < b) (hd : 0 < d) :
    ∃ m W, DEWindow T B b d m W := by
  let e := min b d
  let m := e / 2
  have he : 0 < e := lt_min hb hd
  have hm : 0 < m := by unfold m; positivity
  have heb : e ≤ b := min_le_left _ _
  have hed : e ≤ d := min_le_right _ _
  have hmb : m ≤ b := by unfold m; linarith
  let U := 8 * B * d_evol_J m
  have hU : 0 < U := by
    have := d_evol_J_pos m
    unfold U
    positivity
  obtain ⟨a, l, ha, hl, hr, _, hi⟩ := d_evol_rates T e U hT he hU
  let W (t : ℝ) (v : Vec3) := d_evol_weight e a l (d_evol_time T t) v
  have hc : Continuous (Function.uncurry W) := by
    have ht : Continuous (fun z : ℝ × Vec3 => d_evol_time T z.1) :=
      (d_evol_time_cont T).comp continuous_fst
    change Continuous (fun z : ℝ × Vec3 =>
      Real.exp (l * d_evol_time T z.1) *
        Real.exp (-(e - a * d_evol_time T z.1) * ‖z.2‖ ^ 2))
    fun_prop
  have hcl (t : ℝ) (v : Vec3) : W (d_evol_time T t) v = W t v := by
    simp only [W, d_evol_time_eq (d_evol_time_mem T t hT)]
  have hlow (c : ℝ) (hc' : e ≤ c) (t : ℝ) (v : Vec3) :
      Real.exp (-c * ‖v‖ ^ 2) ≤ W t v := by
    have ht := d_evol_time_mem T t hT
    have h := (hr _ ht).2.trans hc'
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_exp_iff.mpr (mul_nonneg hl.le ht.1)))
  refine ⟨m, W, hm, hmb, hc, hcl, ?_, hlow b heb, hlow d hed, ?_, ?_⟩
  · refine ⟨Real.exp (l * T), Real.exp_pos _, ?_⟩
    intro t v
    have ht := d_evol_time_mem T t hT
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hl.le))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (hr _ ht).1) (sq_nonneg _)))
      (Real.exp_pos _).le (Real.exp_pos _).le
  · intro t
    have h := hr _ (d_evol_time_mem T t hT)
    exact ⟨e - a * d_evol_time T t, Real.exp (l * d_evol_time T t),
      h.1, h.2.trans heb, Real.exp_pos _, fun _ => rfl⟩
  · intro t ht v
    have heq :
        (∫ s in (0 : ℝ)..t, 4 * B * d_evol_J m * ang v * W s v) =
          (1 / 2 : ℝ) *
            ∫ s in (0 : ℝ)..t, U * ang v * d_evol_weight e a l s v := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s
      intro hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
      unfold W U
      rw [d_evol_time_eq hs']
      ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_left (hi t ht v)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    unfold W
    rw [d_evol_time_eq ht]
    linarith only [h]

private lemma d_evol_control_field
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W)
    {P : DField} (hP : DControlled W P) :
    DEField m P := by
  obtain ⟨A, hA, ha⟩ := hP.2
  obtain ⟨J, hJ, hj⟩ := hw.upper
  refine ⟨hP.1, A * J, by positivity, ?_⟩
  intro z
  rw [mul_assoc]
  exact (ha z).trans (mul_le_mul_of_nonneg_left (hj _ _) hA)

private lemma d_evol_clip_abs {B b : ℝ} (hB : 0 < B)
    (P : DField) (z : DGrid) :
    |d_evol_clip B b P z| ≤ B * Real.exp (-b * ‖z.2.2.2‖ ^ 2) := by
  unfold d_evol_clip
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by positivity) (min_le_right _ _)

private lemma d_evol_clip_lip (A x y : ℝ) :
    |max 0 (min x A) - max 0 (min y A)| ≤ |x - y| := by
  have h₁ := le_abs_self (x - y)
  have h₂ := neg_le_abs (x - y)
  have h₃ := abs_nonneg (x - y)
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

private lemma d_evol_clip_field {m B b : ℝ}
    (hB : 0 < B) (hmb : m ≤ b)
    {P : DField} (hP : Continuous P) :
    DEField m (d_evol_clip B b P) := by
  refine ⟨?_, B, hB.le, ?_⟩
  · have hbound : Continuous (fun z : DGrid => B * Real.exp (-b * ‖z.2.2.2‖ ^ 2)) := by
      fun_prop
    exact continuous_const.max (hP.min hbound)
  · intro z
    exact (d_evol_clip_abs hB P z).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hmb) (sq_nonneg _))) hB.le)

private noncomputable def d_evol_force
    (P R F : DField) (z : DGrid) : ℝ :=
  d_evol_pair F P z + d_evol_pair R F z

set_option maxHeartbeats 1600000 in
private lemma d_evol_force_bound
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hB : 0 < B)
    (s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {p q h : Vec3 → ℝ}
    (hpm : Measurable p) (hqm : Measurable q) (hhm : Measurable h)
    (hp : DEBound b B p) (hq : DEBound b B q)
    (hh : ∀ w, |h w| ≤ C * W s w) (v : Vec3) :
    |d_evol_cross h p v + d_evol_cross q h v| ≤
      C * (4 * B * d_evol_J m * ang v * W s v) := by
  obtain ⟨c, k, hmc, hcb, hk, he⟩ := hw.shape s
  have hh' : DEBound c (C * k) h := by
    intro w
    rw [mul_assoc, ← he]
    exact hh w
  have hp' := d_evol_bound_weaken hB.le hcb hp
  have hq' := d_evol_bound_weaken hB.le hcb hq
  have h₁ := d_evol_cross_bound hw.pos hmc (mul_nonneg hC hk.le)
    hB.le hhm hpm hh' hp' v
  have h₂ := d_evol_cross_bound hw.pos hmc hB.le (mul_nonneg hC hk.le)
    hqm hhm hq' hh' v
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private lemma d_evol_Q_difference
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hB : 0 < B)
    (s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {p q : Vec3 → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp : DEBound b B p) (hq : DEBound b B q)
    (hh : ∀ w, |p w - q w| ≤ C * W s w) (v : Vec3) :
    |Q p v - Q q v| ≤ C * (4 * B * d_evol_J m * ang v * W s v) := by
  have hp' : DEVel m p :=
    ⟨hpm, B, hB.le, d_evol_bound_weaken hB.le hw.base hp⟩
  have hq' : DEVel m q :=
    ⟨hqm, B, hB.le, d_evol_bound_weaken hB.le hw.base hq⟩
  have he := d_evol_cross_delta hw.pos hp' hp' hq' hq' 1 v
  simp only [one_mul] at he
  change |d_evol_cross p p v - d_evol_cross q q v| ≤ _
  rw [he]
  exact d_evol_force_bound hw hB s hC hpm hqm (hpm.sub hqm) hp hq hh v

private noncomputable def d_evol_flow
    (T : ℝ) (I : ℝ → SpacePoint → ℝ) (H : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  I z.1 (shift3D (-t) z.2.2) +
    ∫ s in (0 : ℝ)..t, H (z.1, s, shift3D (s - t) z.2.2)

private lemma d_evol_path_cont
    (H : DField) (hH : Continuous H) (r t : ℝ) (x : SpacePoint) :
    Continuous (fun s : ℝ => H (r, s, shift3D (s - t) x)) :=
  hH.comp (continuous_const.prodMk (continuous_id.prodMk
    (d_evol_shift_cont.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const))))

set_option maxHeartbeats 1200000 in
private lemma d_evol_integral_bound
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W)
    {C t : ℝ} (hC : 0 ≤ C) (ht : t ∈ Icc (0 : ℝ) T)
    (v : Vec3) (P R : ℝ → ℝ)
    (hP : IntervalIntegrable P volume 0 t)
    (hR : IntervalIntegrable R volume 0 t)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      |P s - R s| ≤ C * (4 * B * d_evol_J m * ang v * W s v)) :
    |(∫ s in (0 : ℝ)..t, P s) - ∫ s in (0 : ℝ)..t, R s| ≤
      C / 2 * W t v := by
  let A (s : ℝ) := 4 * B * d_evol_J m * ang v * W s v
  have hAc : Continuous A :=
    continuous_const.mul (hw.cont.comp (continuous_id.prodMk continuous_const))
  have hAi : IntervalIntegrable A volume 0 t := hAc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hP hR,
    intervalIntegral.integral_of_le ht.1]
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) t, |P s - R s| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ s in Ioc (0 : ℝ) t, C * A s :=
      integral_mono_ae (hP.1.sub hR.1).abs (hAi.1.const_mul C) h
    _ = C * ∫ s in (0 : ℝ)..t, A s := by
      rw [integral_const_mul, intervalIntegral.integral_of_le ht.1]
    _ ≤ C * (W t v / 2) :=
      mul_le_mul_of_nonneg_left (hw.integral t ht v) hC
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma d_evol_flow_picard
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hT : 0 ≤ T)
    (I : ℝ → SpacePoint → ℝ) (hI : Continuous (Function.uncurry I))
    (hIb : ∃ A : ℝ, 0 ≤ A ∧ ∀ r x t, |I r x| ≤ A * W t x.2)
    (S : DField → DField)
    (hc : ∀ F, DControlled W F → Continuous (S F))
    (hz : ∀ z, S (fun _ => 0) z = 0)
    (hlip : ∀ F G, DControlled W F → DControlled W G →
      ∀ r C : ℝ, 0 ≤ C →
      (∀ t x, |F (r, t, x) - G (r, t, x)| ≤ C * W t x.2) →
      ∀ s x, |S F (r, s, x) - S G (r, s, x)| ≤
        C * (4 * B * d_evol_J m * ang x.2 * W s x.2)) :
    DPicard W (fun F => d_evol_flow T I (S F)) := by
  have hcontract (F G : DField) (hF : DControlled W F) (hG : DControlled W G)
      (r C : ℝ) (hC : 0 ≤ C)
      (hb' : ∀ t x, |F (r, t, x) - G (r, t, x)| ≤ C * W t x.2)
      (t : ℝ) (x : SpacePoint) :
      |d_evol_flow T I (S F) (r, t, x) -
        d_evol_flow T I (S G) (r, t, x)| ≤ C / 2 * W t x.2 := by
    let τ := d_evol_time T t
    have hτ : τ ∈ Icc (0 : ℝ) T := d_evol_time_mem T t hT
    have hp := d_evol_path_cont _ (hc F hF) r τ x
    have hq := d_evol_path_cont _ (hc G hG) r τ x
    have h := d_evol_integral_bound hw hC hτ x.2
      (fun s => S F (r, s, shift3D (s - τ) x))
      (fun s => S G (r, s, shift3D (s - τ) x))
      (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
      (ae_of_all _ fun s => hlip F G hF hG r C hC hb' s
        (shift3D (s - τ) x))
    unfold d_evol_flow
    dsimp only
    rw [add_sub_add_left_eq_sub]
    simpa only [τ, hw.clamp] using h
  refine ⟨?_, hcontract⟩
  intro F hF
  obtain ⟨A, hA, hAb⟩ := hIb
  obtain ⟨C, hC, hCb⟩ := hF.2
  refine ⟨?_, A + C / 2, by positivity, ?_⟩
  · have ht : Continuous (fun z : DGrid => d_evol_time T z.2.1) :=
      (d_evol_time_cont T).comp continuous_snd.fst
    have hinit : Continuous (fun z : DGrid =>
        I z.1 (shift3D (-(d_evol_time T z.2.1)) z.2.2)) :=
      hI.comp (continuous_fst.prodMk
        (d_evol_shift_cont.comp (ht.neg.prodMk continuous_snd.snd)))
    exact hinit.add (d_evol_integral_cont T hT _ (hc F hF))
  · intro z
    have h := hcontract F (fun _ => 0) hF (d_control_zero W)
      z.1 C hC (fun t x => by simpa using hCb (z.1, t, x)) z.2.1 z.2.2
    have he : d_evol_flow T I (S (fun _ => 0)) z =
        I z.1 (shift3D (-(d_evol_time T z.2.1)) z.2.2) := by
      simp [d_evol_flow, hz]
    change |d_evol_flow T I (S F) z -
      d_evol_flow T I (S (fun _ => 0)) z| ≤ C / 2 * W z.2.1 z.2.2.2 at h
    rw [he] at h
    have h₁ := hAb z.1 (shift3D (-(d_evol_time T z.2.1)) z.2.2) z.2.1
    have h₂ := abs_sub_le (d_evol_flow T I (S F) z)
      (I z.1 (shift3D (-(d_evol_time T z.2.1)) z.2.2)) 0
    simp only [sub_zero] at h₂
    rw [add_mul]
    exact h₂.trans ((add_le_add h h₁).trans_eq (add_comm _ _))

private lemma d_evol_main_picard
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hT : 0 ≤ T) (hB : 0 < B)
    (p : SpacePoint → ℝ) (hp : Continuous p)
    (hb : ∀ x, |p x| ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    DPicard W (d_evol_main T B b p) := by
  let S (F : DField) := d_evol_pair (d_evol_clip B b F) (d_evol_clip B b F)
  have hc (F : DField) (hF : DControlled W F) : Continuous (S F) :=
    d_evol_pair_cont hw.pos (d_evol_clip_field hB hw.base hF.1)
      (d_evol_clip_field hB hw.base hF.1)
  have hz (z : DGrid) : S (fun _ => 0) z = 0 := by
    have he : d_evol_clip B b (fun _ => 0) = fun _ => 0 := by
      funext y
      unfold d_evol_clip
      rw [min_eq_left (by positivity), max_self]
    simp [S, he, d_evol_pair, d_evol_at, d_evol_cross, Qplus, nu]
  refine d_evol_flow_picard hw hT (fun _ => p)
    (hp.comp continuous_snd) ⟨B, hB.le, ?_⟩ S hc hz ?_
  · intro r x t
    exact (hb x).trans (mul_le_mul_of_nonneg_left (hw.lower t x.2) hB.le)
  · intro F G hF hG r C hC hdiff s x
    let z : DGrid := (r, s, x)
    let P := d_evol_clip B b F
    let R := d_evol_clip B b G
    have hP := d_evol_at_vel (d_evol_clip_field hB hw.base hF.1) z
    have hR := d_evol_at_vel (d_evol_clip_field hB hw.base hG.1) z
    have hp' : DEBound b B (d_evol_at P z) :=
      fun w => d_evol_clip_abs hB F (r, s, x.1, w)
    have hr' : DEBound b B (d_evol_at R z) :=
      fun w => d_evol_clip_abs hB G (r, s, x.1, w)
    refine d_evol_Q_difference hw hB s hC hP.meas hR.meas hp' hr' ?_ x.2
    intro w
    exact (d_evol_clip_lip (B * Real.exp (-b * ‖w‖ ^ 2))
      (F (r, s, x.1, w)) (G (r, s, x.1, w))).trans
      (hdiff s (x.1, w))

private noncomputable def d_evol_base (g : SpacePath) (z : DGrid) : ℝ :=
  g z.2.1 z.2.2

private noncomputable def d_evol_translated (j : Fin 3) (g : SpacePath) (z : DGrid) : ℝ :=
  g z.2.1 (z.2.2.1 + axis j z.1, z.2.2.2)

private lemma d_evol_base_fields (j : Fin 3)
    {m B b : ℝ} (hB : 0 < B) (hmb : m ≤ b)
    (g : SpacePath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    DEField m (d_evol_base g) ∧ DEField m (d_evol_translated j g) := by
  have hb' (t : ℝ) (x : SpacePoint) :
      |g t x| ≤ B * Real.exp (-m * ‖x.2‖ ^ 2) := by
    rw [abs_of_nonneg (hgb t x).1]
    exact (hgb t x).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hmb) (sq_nonneg _))) hB.le)
  refine ⟨⟨hg.comp continuous_snd, B, hB.le,
    fun z => hb' z.2.1 z.2.2⟩, ?_, B, hB.le, ?_⟩
  · exact hg.comp (continuous_snd.fst.prodMk
      ((continuous_snd.snd.fst.add ((axis_cont j).comp continuous_fst)).prodMk
        continuous_snd.snd.snd))
  · exact fun z => hb' z.2.1 (z.2.2.1 + axis j z.1, z.2.2.2)

set_option maxHeartbeats 2400000 in
private lemma d_evol_linear_picard (j : Fin 3)
    {T B b L d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hT : 0 ≤ T)
    (hB : 0 < B) (hL : 0 < L) (hd : 0 < d)
    (p D : SpacePoint → ℝ) (hDc : Continuous D)
    (hD : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + axis j r, v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (g : SpacePath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    DPicard W (d_evol_linear j T p D g) := by
  let P := d_evol_translated j g
  let R := d_evol_base g
  let S := d_evol_force P R
  obtain ⟨hR, hP⟩ := d_evol_base_fields j hB hw.base g hg hgb
  obtain ⟨hi, hib⟩ := d_evol_initial_data j hL hd hDc hD hDb
  have hc (F : DField) (hF : DControlled W F) : Continuous (S F) :=
    (d_evol_pair_cont hw.pos (d_evol_control_field hw hF) hP).add
      (d_evol_pair_cont hw.pos hR (d_evol_control_field hw hF))
  have hz (z : DGrid) : S (fun _ => 0) z = 0 := by
    simp [S, d_evol_force, d_evol_pair, d_evol_at, d_evol_cross, Qplus, nu]
  refine d_evol_flow_picard hw hT (d_evol_initial j p D) hi
    ⟨L, hL.le, ?_⟩ S hc hz ?_
  · intro r x t
    exact (hib r x).trans (mul_le_mul_of_nonneg_left (hw.lowerD t x.2) hL.le)
  · intro F G hF hG r C hC hdiff s x
    let z : DGrid := (r, s, x)
    have hf := d_evol_at_vel (d_evol_control_field hw hF) z
    have hq := d_evol_at_vel (d_evol_control_field hw hG) z
    have hp' := d_evol_at_vel hP z
    have hr' := d_evol_at_vel hR z
    have hbP : DEBound b B (d_evol_at P z) := by
      intro w
      let y : SpacePoint := (x.1 + axis j r, w)
      change |g s y| ≤ _
      rw [abs_of_nonneg (hgb s y).1]
      exact (hgb s y).2
    have hbR : DEBound b B (d_evol_at R z) := by
      intro w
      change |g s (x.1, w)| ≤ _
      rw [abs_of_nonneg (hgb s _).1]
      exact (hgb s _).2
    have h₁ := d_evol_cross_sub_left hw.pos hf hp' hq x.2
    have h₂ := d_evol_cross_sub_right hw.pos hr' hf hq x.2
    have he :
        S F z - S G z =
          d_evol_cross (fun w => d_evol_at F z w - d_evol_at G z w)
            (d_evol_at P z) x.2 +
          d_evol_cross (d_evol_at R z)
            (fun w => d_evol_at F z w - d_evol_at G z w) x.2 := by
      change (d_evol_cross (d_evol_at F z) (d_evol_at P z) x.2 +
          d_evol_cross (d_evol_at R z) (d_evol_at F z) x.2) -
        (d_evol_cross (d_evol_at G z) (d_evol_at P z) x.2 +
          d_evol_cross (d_evol_at R z) (d_evol_at G z) x.2) = _
      rw [← h₁, ← h₂]
      ring
    change |S F z - S G z| ≤ _
    rw [he]
    exact d_evol_force_bound hw hB s hC hp'.meas hr'.meas
      (hf.meas.sub hq.meas) hbP hbR (fun w => hdiff s (x.1, w)) x.2

private lemma d_evol_collision_cont (j : Fin 3)
    {m B b : ℝ} (hm : 0 < m) (hB : 0 < B) (hmb : m ≤ b)
    (g : SpacePath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Continuous (fun z : ℝ × SpacePoint =>
      Q (fun w => g z.1 (z.2.1, w)) z.2.2) := by
  have h := (d_evol_base_fields j hB hmb g hg hgb).1
  have heq : (fun z : ℝ × SpacePoint => Q (fun w => g z.1 (z.2.1, w)) z.2.2) =
      fun z => d_evol_pair (d_evol_base g) (d_evol_base g) (0, z) := by
    funext z
    have hat : d_evol_at (d_evol_base g) (0, z) = fun w => g z.1 (z.2.1, w) := rfl
    simp only [d_evol_pair, hat]
    rfl
  rw [heq]
  exact (d_evol_pair_cont hm h h).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 2400000 in
private lemma d_evol_quotient_identity (j : Fin 3)
    {T B b m : ℝ} (hm : 0 < m) (hB : 0 < B) (hmb : m ≤ b)
    (p D : SpacePoint → ℝ)
    (g : SpacePath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : SpacePoint) :
    d_evol_slope j
      (fun s y => d_evol_main T B b p
        (fun z => g z.2.1 z.2.2) (0, s, y)) r t x =
    d_evol_linear j T p D g
      (fun z => d_evol_slope j g r z.2.1 z.2.2) (r, t, x) := by
  let τ := d_evol_time T t
  let y : SpacePoint := (x.1 + axis j r, x.2)
  let H (z : ℝ × SpacePoint) :=
    Q (fun w => g z.1 (z.2.1, w)) z.2.2
  let A (z : SpacePoint) (s : ℝ) := H (s, shift3D (s - τ) z)
  have hH : Continuous H := d_evol_collision_cont j hm hB hmb g hg hgb
  have hA (z : SpacePoint) : Continuous (A z) :=
    hH.comp (continuous_id.prodMk
      (d_evol_shift_cont.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)))
  have hclip (s : ℝ) (z : SpacePoint) :
      d_evol_clip B b (fun a => g a.2.1 a.2.2) (0, s, z) = g s z := by
    change max 0 (min (g s z) (B * Real.exp (-b * ‖z.2‖ ^ 2))) = _
    rw [min_eq_left (hgb s z).2, max_eq_right (hgb s z).1]
  have hmain (z : SpacePoint) :
      d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, z) =
        p (shift3D (-τ) z) + ∫ s in (0 : ℝ)..τ, A z s := by
    simp only [d_evol_main, hclip]
    rfl
  have hshift (s : ℝ) :
      (shift3D s y).1 = (shift3D s x).1 + axis j r := by
    change x.1 + axis j r + (fun i => ((s * x.2 i : ℝ) : Torus1)) =
      x.1 + (fun i => ((s * x.2 i : ℝ) : Torus1)) + axis j r
    exact add_right_comm _ _ _
  let V (s : ℝ) (w : Vec3) := g s ((shift3D (s - τ) x).1, w)
  let U (s : ℝ) (w : Vec3) := g s ((shift3D (s - τ) x).1 + axis j r, w)
  let Z (s : ℝ) (w : Vec3) := (U s w - V s w) / r
  have hv (s : ℝ) (a : Torus3) :
      DEVel m (fun w => g s (a, w)) := by
    have hc : Continuous (fun w : Vec3 => g s (a, w)) :=
      hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    refine ⟨hc.measurable, B, hB.le,
      d_evol_bound_weaken hB.le hmb ?_⟩
    intro w
    rw [abs_of_nonneg (hgb s _).1]
    exact (hgb s _).2
  have he (s : ℝ) :
      r⁻¹ * (A y s - A x s) =
        d_evol_cross (Z s) (U s) x.2 + d_evol_cross (V s) (Z s) x.2 := by
    have hU : DEVel m (U s) := hv s _
    have hV : DEVel m (V s) := hv s _
    have h := d_evol_cross_delta hm hU hU hV hV r⁻¹ x.2
    have hZ : Z s = fun w => r⁻¹ * (U s w - V s w) := by
      funext w
      unfold Z
      rw [div_eq_mul_inv, mul_comm]
    have hy : A y s = d_evol_cross (U s) (U s) x.2 := by
      unfold A H
      rw [hshift]
      rfl
    rw [hy, hZ]
    exact h
  have hinit :
      (p (shift3D (-τ) y) - p (shift3D (-τ) x)) / r =
        d_evol_initial j p D r (shift3D (-τ) x) := by
    rw [d_evol_initial, if_neg hr]
    have hy : shift3D (-τ) y =
        ((shift3D (-τ) x).1 + axis j r, (shift3D (-τ) x).2) :=
      Prod.ext (hshift _) rfl
    rw [hy]
  change (d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, y) -
      d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, x)) / r =
    d_evol_initial j p D r (shift3D (-τ) x) +
      ∫ s in (0 : ℝ)..τ,
        d_evol_cross (Z s) (U s) x.2 + d_evol_cross (V s) (Z s) x.2
  rw [hmain y, hmain x, ← hinit]
  simp_rw [← he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hA y).intervalIntegrable _ _)
      ((hA x).intervalIntegrable _ _)]
  ring

private lemma d_shift_meas :
    Measurable (fun z : ℝ × SpacePoint => shift3D z.1 z.2) := measurable_shift3D
private lemma d_shift_mp (t : ℝ) :
    MeasurePreserving (shift3D t) volume volume := shift3D_measurePreserving t

private lemma d_ae_flip
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    (p : X × Y → Prop) (hm : MeasurableSet {z | p z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y)) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have hp : ∀ᵐ z ∂μ.prod ν, p z :=
    (Measure.ae_prod_iff_ae_ae hm).mpr h
  have hs : MeasurePreserving (Prod.swap : Y × X → X × Y)
      (ν.prod μ) (μ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have he : ∀ᵐ z ∂ν.prod μ, p z.swap := hs.quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod he

private lemma d_param_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ]
    (F : X × Y → ℝ) (hF : Measurable F) :
    Measurable (fun x => ∫ y, F (x, y) ∂μ) := by
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

set_option maxHeartbeats 1600000 in
private lemma d_collision_meas
    {X : Type*} [MeasurableSpace X]
    (g : X → Vec3 → ℝ) (v : X → Vec3)
    (hg : Measurable (Function.uncurry g)) (hv : Measurable v) :
    Measurable (fun x => nu (g x) (v x)) ∧
      Measurable (fun x => Qplus (g x) (g x) (v x)) := by
  let A (p : X × Vec3) := ‖v p.1 - p.2‖ * g p.1 p.2
  have hA : Measurable A :=
    ((hv.comp measurable_fst).sub measurable_snd).norm.mul hg
  let V (p : (X × Vec3) × Sphere2) := vPost (v p.1.1) p.1.2 p.2.1
  let U (p : (X × Vec3) × Sphere2) := wPost (v p.1.1) p.1.2 p.2.1
  have hV : Measurable V := by
    unfold V vPost
    fun_prop
  have hU : Measurable U := by
    unfold U wPost
    fun_prop
  let H (p : (X × Vec3) × Sphere2) :=
    ‖v p.1.1 - p.1.2‖ * (g p.1.1 (V p) * g p.1.1 (U p))
  have hH : Measurable H :=
    ((hv.comp measurable_fst.fst).sub measurable_fst.snd).norm.mul
      ((hg.comp (measurable_fst.fst.prodMk hV)).mul
        (hg.comp (measurable_fst.fst.prodMk hU)))
  have hI := d_param_integral (μ := sphereProb) H hH
  exact ⟨d_param_integral (μ := volume) A hA,
    d_param_integral (μ := volume) _ hI⟩

set_option maxHeartbeats 2400000 in
private lemma d_collision_congr
    (g f : Vec3 → ℝ) (hg : Measurable g) (hf : Measurable f)
    (he : g =ᵐ[volume] f) :
    ∀ᵐ v ∂volume, nu g v = nu f v ∧ Qplus g g v = Qplus f f v := by
  classical
  let N (v w : Vec3) : ℝ≥0∞ :=
    if g v * g w = f v * f w then 0 else 1
  have hN : Measurable (Function.uncurry N) := by
    have h₁ : Measurable (fun p : Vec3 × Vec3 => g p.1 * g p.2) :=
      (hg.comp measurable_fst).mul (hg.comp measurable_snd)
    have h₂ : Measurable (fun p : Vec3 × Vec3 => f p.1 * f p.2) :=
      (hf.comp measurable_fst).mul (hf.comp measurable_snd)
    exact Measurable.ite (measurableSet_eq_fun h₁ h₂) measurable_const measurable_const
  let H (p : (Vec3 × Vec3) × Sphere2) :=
    ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
      N (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)
  have hH : Measurable H := by
    have hpost : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1)) := by
      unfold vPost wPost
      fun_prop
    exact ((measurable_fst.fst.sub measurable_fst.snd).norm.ennreal_ofReal).mul
      (hN.comp hpost)
  let I (p : Vec3 × Vec3) := ∫⁻ σ, H (p, σ) ∂sphereProb
  let J (v : Vec3) := ∫⁻ w : Vec3, I (v, w)
  have hI : Measurable I := by
    first
    | exact hH.lintegral_prod_right
    | exact hH.lintegral_prod_left
  have hJ : Measurable J := by
    first
    | exact hI.lintegral_prod_right
    | exact hI.lintegral_prod_left
  have hzero : (∫⁻ v, J v) = 0 := by
    have hex := collision_exchange_lintegral (fun _ _ a b => N a b)
      (hN.comp measurable_snd)
    change (∫⁻ v, J v) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ _σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * N v w ∂sphereProb at hex
    rw [hex]
    have hinner : ∀ᵐ v : Vec3 ∂volume,
        (∫⁻ w : Vec3, ∫⁻ _σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * N v w ∂sphereProb) = 0 := by
      filter_upwards [he] with v hv
      calc
        _ = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [he] with w hw
          simp [N, hv, hw]
        _ = 0 := by simp
    calc
      _ = ∫⁻ _v : Vec3, (0 : ℝ≥0∞) := lintegral_congr_ae hinner
      _ = 0 := by simp
  have hJzero := (lintegral_eq_zero_iff hJ).mp hzero
  filter_upwards [hJzero] with v hv
  constructor
  · unfold nu
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  · have hIm : Measurable (fun w => I (v, w)) :=
      hI.comp (measurable_const.prodMk measurable_id)
    have hi : (∫⁻ w : Vec3, I (v, w)) = 0 := hv
    have hIz := (lintegral_eq_zero_iff hIm).mp hi
    unfold Qplus
    apply integral_congr_ae
    filter_upwards [hIz] with w hw
    have hHm : Measurable (fun σ => H ((v, w), σ)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hz : (∫⁻ σ, H ((v, w), σ) ∂sphereProb) = 0 := hw
    have hHz := (lintegral_eq_zero_iff hHm).mp hz
    apply integral_congr_ae
    filter_upwards [hHz] with σ hσ
    by_cases hd : v = w
    · simp [hd]
    · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
      have hprod :
          g (vPost v w σ.1) * g (wPost v w σ.1) =
          f (vPost v w σ.1) * f (wPost v w σ.1) := by
        by_contra h
        have hz' : H ((v, w), σ) = 0 := hσ
        simp only [H, N, if_neg h, mul_one] at hz'
        exact (ENNReal.ofReal_pos.mpr hp).ne' hz'
      rw [hprod]

private def d_collision_slice (f : SpacePath) (p : ℝ × SpacePoint) (w : Vec3) : ℝ :=
  f p.1 ((shift3D p.1 p.2).1, w)

private lemma d_collision_slice_meas
    (f : SpacePath) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × SpacePoint =>
      nu (d_collision_slice f p) p.2.2) ∧
    Measurable (fun p : ℝ × SpacePoint =>
      Qplus (d_collision_slice f p) (d_collision_slice f p) p.2.2) := by
  apply d_collision_meas (d_collision_slice f) (fun p => p.2.2) _ measurable_snd.snd
  exact hf.comp (measurable_fst.fst.prodMk
    ((d_shift_meas.fst.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 2400000 in
private lemma d_collision_along
    (T : ℝ) (f g : SpacePath)
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (he : ∀ s ∈ Icc (0 : ℝ) T, g s =ᵐ[volume] f s) :
    ∀ᵐ x : SpacePoint ∂volume, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      nu (d_collision_slice g (s, x)) x.2 =
        nu (d_collision_slice f (s, x)) x.2 ∧
      Qplus (d_collision_slice g (s, x)) (d_collision_slice g (s, x)) x.2 =
        Qplus (d_collision_slice f (s, x)) (d_collision_slice f (s, x)) x.2 := by
  let P (p : ℝ × SpacePoint) :=
    nu (d_collision_slice g p) p.2.2 = nu (d_collision_slice f p) p.2.2 ∧
      Qplus (d_collision_slice g p) (d_collision_slice g p) p.2.2 =
        Qplus (d_collision_slice f p) (d_collision_slice f p) p.2.2
  have hfm := d_collision_slice_meas f hf
  have hgm := d_collision_slice_meas g hg
  have hPm : MeasurableSet {p | P p} :=
    (measurableSet_eq_fun hgm.1 hfm.1).inter
      (measurableSet_eq_fun hgm.2 hfm.2)
  apply d_ae_flip (μ := volume.restrict (Ioc 0 T)) (ν := volume) P hPm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let F (y : Torus3) (v : Vec3) := f s (y, v)
  let G (y : Torus3) (v : Vec3) := g s (y, v)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (Function.uncurry G) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hsec : ∀ᵐ y : Torus3 ∂volume, G y =ᵐ[volume] F y := by
    have hh : ∀ᵐ p ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
        g s p = f s p := he s ⟨hs.1.le, hs.2⟩
    exact Measure.ae_ae_of_ae_prod hh
  let R (p : SpacePoint) := nu (G p.1) p.2 = nu (F p.1) p.2 ∧
    Qplus (G p.1) (G p.1) p.2 = Qplus (F p.1) (F p.1) p.2
  have hmc (L : Torus3 → Vec3 → ℝ)
      (hL : Measurable (Function.uncurry L)) :
      Measurable (fun p : SpacePoint => nu (L p.1) p.2) ∧
      Measurable (fun p : SpacePoint => Qplus (L p.1) (L p.1) p.2) :=
    d_collision_meas (fun p : SpacePoint => L p.1) Prod.snd
      (hL.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  have hmG := hmc G hG
  have hmF := hmc F hF
  have hRm : MeasurableSet {p | R p} :=
    (measurableSet_eq_fun hmG.1 hmF.1).inter
      (measurableSet_eq_fun hmG.2 hmF.2)
  have hr : ∀ᵐ p ∂(volume : Measure Torus3).prod (volume : Measure Vec3), R p := by
    apply (Measure.ae_prod_iff_ae_ae hRm).mpr
    filter_upwards [hsec] with y hy
    exact d_collision_congr (G y) (F y)
      (hG.comp (measurable_const.prodMk measurable_id))
      (hF.comp (measurable_const.prodMk measurable_id)) hy
  exact (d_shift_mp s).quasiMeasurePreserving.ae hr

set_option maxHeartbeats 2400000 in
private lemma d_evol_ae_estimate
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hB : 0 < B)
    (f : SpacePath) (hf : IsMild3DSol 12 f)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : SpacePoint ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (F : DField) (hF : DControlled W F)
    (C : ℝ) (hC : 0 ≤ C)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
      |F (0, t, x) - f t x| ≤ C * W t x.2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
      |d_evol_main T B b (f 0) F (0, t, x) - f t x| ≤
        C / 2 * W t x.2 := by
  intro t ht
  let P : SpacePath := fun s x => d_evol_clip B b F (0, s, x)
  let g0 : SpacePath := fun s x =>
    max 0 (min (f s x) (B * Real.exp (-b * ‖x.2‖ ^ 2)))
  let g : SpacePath := fun s x =>
    max (P s x - C * W s x.2) (min (g0 s x) (P s x + C * W s x.2))
  have hPclip : DEField m (d_evol_clip B b F) :=
    d_evol_clip_field hB hw.base hF.1
  have hPc : Continuous (Function.uncurry P) :=
    hPclip.1.comp (continuous_const.prodMk continuous_id)
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hWm : Measurable (Function.uncurry W) := hw.cont.measurable
  have hg0m : Measurable (Function.uncurry g0) := by
    have hE : Measurable (fun z : ℝ × SpacePoint =>
        B * Real.exp (-b * ‖z.2.2‖ ^ 2)) := by fun_prop
    exact measurable_const.max (hf.meas.min hE)
  have hgm : Measurable (Function.uncurry g) := by
    have hCW : Measurable (fun z : ℝ × SpacePoint => C * W z.1 z.2.2) :=
      measurable_const.mul (hWm.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (hPm.sub hCW).max (hg0m.min (hPm.add hCW))
  have hWnn (s : ℝ) (v : Vec3) : 0 ≤ W s v :=
    (Real.exp_pos _).le.trans (hw.lower s v)
  have hP0 (s : ℝ) (x : SpacePoint) : 0 ≤ P s x := le_max_left _ _
  have hPE (s : ℝ) (x : SpacePoint) :
      P s x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) :=
    max_le (by positivity) (min_le_right _ _)
  have hg0_0 (s : ℝ) (x : SpacePoint) : 0 ≤ g0 s x := le_max_left _ _
  have hg0_E (s : ℝ) (x : SpacePoint) :
      g0 s x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) :=
    max_le (by positivity) (min_le_right _ _)
  have hgb (s : ℝ) (x : SpacePoint) :
      |g s x| ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
    have hr : 0 ≤ C * W s x.2 := mul_nonneg hC (hWnn s x.2)
    have hge0 : 0 ≤ g s x := by
      unfold g
      exact le_max_of_le_right (le_min (hg0_0 s x) (by linarith [hP0 s x]))
    have hleE : g s x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
      unfold g
      exact max_le (by linarith [hPE s x]) ((min_le_left _ _).trans (hg0_E s x))
    rw [abs_of_nonneg hge0]
    exact hleE
  have hPg (s : ℝ) (x : SpacePoint) : |P s x - g s x| ≤ C * W s x.2 := by
    have hr : 0 ≤ C * W s x.2 := mul_nonneg hC (hWnn s x.2)
    have h1 : P s x - C * W s x.2 ≤ g s x := le_max_left _ _
    have h2 : g s x ≤ P s x + C * W s x.2 :=
      max_le (by linarith) (min_le_right _ _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hge : ∀ s ∈ Icc (0 : ℝ) t, g s =ᵐ[volume] f s := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    filter_upwards [hgauss s hs.1, hdiff s hsT] with x hgx hdx
    have hnn : 0 ≤ f s x := hf.nonneg s hs.1 x
    have hg0x : g0 s x = f s x := by
      unfold g0
      rw [min_eq_left hgx, max_eq_right hnn]
    have hlip : |P s x - g0 s x| ≤ C * W s x.2 := by
      have h1 := d_evol_clip_lip (B * Real.exp (-b * ‖x.2‖ ^ 2))
        (F (0, s, x)) (f s x)
      exact h1.trans hdx
    rw [hg0x] at hlip
    rw [abs_le] at hlip
    unfold g
    rw [hg0x, min_eq_left (by linarith), max_eq_right (by linarith)]
  have halong := d_collision_along t f g hf.meas hgm hge
  have hval : ∀ᵐ x : SpacePoint ∂volume, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      g s (shift3D s x) = f s (shift3D s x) := by
    let E (p : ℝ × SpacePoint) := g p.1 (shift3D p.1 p.2) = f p.1 (shift3D p.1 p.2)
    have hEm : MeasurableSet {p | E p} :=
      measurableSet_eq_fun (hgm.comp (measurable_fst.prodMk d_shift_meas))
        (hf.meas.comp (measurable_fst.prodMk d_shift_meas))
    apply d_ae_flip (μ := volume.restrict (Ioc 0 t)) (ν := volume) E hEm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (d_shift_mp s).quasiMeasurePreserving.ae (hge s ⟨hs.1.le, hs.2⟩)
  have hQclip_cont : Continuous (fun z : ℝ × SpacePoint =>
      Q (fun w => P z.1 (z.2.1, w)) z.2.2) := by
    have heq : (fun z : ℝ × SpacePoint => Q (fun w => P z.1 (z.2.1, w)) z.2.2) =
        fun z => d_evol_pair (d_evol_clip B b F) (d_evol_clip B b F) (0, z) := by
      funext z
      have hat : d_evol_at (d_evol_clip B b F) (0, z) = fun w => P z.1 (z.2.1, w) := rfl
      simp only [d_evol_pair, hat]
      rfl
    rw [heq]
    exact (d_evol_pair_cont hw.pos hPclip hPclip).comp
      (continuous_const.prodMk continuous_id)
  have hchar : ∀ᵐ x : SpacePoint ∂volume,
      |d_evol_main T B b (f 0) F (0, t, shift3D t x) - f t (shift3D t x)| ≤
        C / 2 * W t x.2 := by
    filter_upwards [hf.mild_eq, halong, hval] with x hx hxcol hxval
    have hPint : IntervalIntegrable
        (fun s => Q (fun w => P s ((shift3D s x).1, w)) x.2) volume 0 t := by
      have hpath : Continuous (fun s : ℝ => (s, shift3D s x)) :=
        continuous_id.prodMk
          (d_evol_shift_cont.comp (continuous_id.prodMk continuous_const))
      exact (hQclip_cont.comp hpath).intervalIntegrable _ _
    have hRint : IntervalIntegrable
        (fun s => Q (fun w => f s ((shift3D s x).1, w)) x.2) volume 0 t :=
      (hx t ht.1).1
    have hmain_eq : d_evol_main T B b (f 0) F (0, t, shift3D t x) =
        f 0 x + ∫ s in (0 : ℝ)..t, Q (fun w => P s ((shift3D s x).1, w)) x.2 := by
      simp only [d_evol_main, d_evol_time_eq ht, d_evol_shift_cancel, d_evol_shift_sub]
      rfl
    rw [hmain_eq, (hx t ht.1).2, add_sub_add_left_eq_sub]
    refine d_evol_integral_bound hw hC ht x.2 _ _ hPint hRint ?_
    filter_upwards [hxcol, hxval] with s hcol hv
    have hQeq : Q (fun w => f s ((shift3D s x).1, w)) x.2 =
        Q (fun w => g s ((shift3D s x).1, w)) x.2 := by
      unfold Q
      have hnu : nu (fun w => g s ((shift3D s x).1, w)) x.2 =
          nu (fun w => f s ((shift3D s x).1, w)) x.2 := hcol.1
      have hqp : Qplus (fun w => g s ((shift3D s x).1, w))
            (fun w => g s ((shift3D s x).1, w)) x.2 =
          Qplus (fun w => f s ((shift3D s x).1, w))
            (fun w => f s ((shift3D s x).1, w)) x.2 := hcol.2
      have hpt : g s ((shift3D s x).1, x.2) = f s ((shift3D s x).1, x.2) := hv
      dsimp only
      rw [hnu, hqp, hpt]
    rw [hQeq]
    refine d_evol_Q_difference hw hB s hC
      (hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun w => d_evol_clip_abs hB F (0, s, (shift3D s x).1, w))
      (fun w => hgb s ((shift3D s x).1, w))
      (fun w => hPg s ((shift3D s x).1, w)) x.2
  filter_upwards [(d_shift_mp (-t)).quasiMeasurePreserving.ae hchar] with x hx
  have heq : shift3D t (shift3D (-t) x) = x := by
    rw [shift3D_add, neg_add_cancel, shift3D_zero]
  have hv2 : (shift3D (-t) x).2 = x.2 := rfl
  simpa only [heq, hv2] using hx

set_option maxHeartbeats 2400000 in
private lemma d_evol_duhamel_estimates (j : Fin 3)
    (T B b L d : ℝ) (hT : 0 ≤ T) (hB : 0 < B) (hb : 0 < b)
    (hL : 0 < L) (hd : 0 < d)
    (f : SpacePath) (hf : IsMild3DSol 12 f)
    (D : SpacePoint → ℝ) (hc : Continuous (f 0)) (hDc : Continuous D)
    (hD : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => f 0 (x + axis j r, v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : SpacePoint ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    ∃ W : ℝ → Vec3 → ℝ,
      (∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v) ∧
      (∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J) ∧
      DPicard W (d_evol_main T B b (f 0)) ∧
      (∀ F, DControlled W F →
        ∀ C : ℝ, 0 ≤ C →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
          |F (0, t, x) - f t x| ≤ C * W t x.2) →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : SpacePoint ∂volume,
          |d_evol_main T B b (f 0) F (0, t, x) - f t x| ≤
            C / 2 * W t x.2) ∧
      ∀ g : SpacePath, Continuous (Function.uncurry g) →
        (∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) →
        DPicard W (d_evol_linear j T (f 0) D g) ∧
        (∀ x : SpacePoint, ∀ t ∈ Icc (0 : ℝ) T,
          IntervalIntegrable
            (fun s => Q (fun w => g s ((shift3D s x).1, w)) x.2) volume 0 t) ∧
        (∀ r : ℝ, r ≠ 0 → ∀ t x,
          d_evol_slope j
            (fun s y => d_evol_main T B b (f 0)
              (fun z => g z.2.1 z.2.2) (0, s, y)) r t x =
          d_evol_linear j T (f 0) D g
            (fun z => d_evol_slope j g r z.2.1 z.2.2) (r, t, x)) := by
  obtain ⟨m, W, hw⟩ := d_evol_window T B b d hT hB hb hd
  have h0 (x : SpacePoint) :
      |f 0 x| ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
    have hc' : Continuous (fun y : SpacePoint =>
        B * Real.exp (-b * ‖y.2‖ ^ 2)) := by fun_prop
    have he : (fun y : SpacePoint =>
        min (f 0 y) (B * Real.exp (-b * ‖y.2‖ ^ 2))) = f 0 := by
      apply d_continuous_eq (hc.min hc') hc
      filter_upwards [hgauss 0 le_rfl] with y hy
      exact min_eq_left hy
    rw [abs_of_nonneg (hf.nonneg 0 le_rfl x)]
    exact min_eq_left_iff.mp (congrFun he x)
  have hu : ∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J := by
    obtain ⟨J, hJ, hj⟩ := hw.upper
    refine ⟨J, hJ, ?_⟩
    intro t v
    exact (hj t v).trans (mul_le_of_le_one_right hJ.le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.pos.le)
          (sq_nonneg _))))
  refine ⟨W, hw.lower, hu, d_evol_main_picard hw hT hB (f 0) hc h0,
    d_evol_ae_estimate hw hB f hf hgauss, ?_⟩
  intro g hg hgb
  refine ⟨d_evol_linear_picard j hw hT hB hL hd (f 0) D hDc hD hDb g hg hgb,
    ?_, d_evol_quotient_identity j hw.pos hB hw.base (f 0) D g hg hgb⟩
  intro x t ht
  have hQ := d_evol_collision_cont j hw.pos hB hw.base g hg hgb
  have hpath : Continuous (fun s : ℝ => (s, shift3D s x)) :=
    continuous_id.prodMk
      (d_evol_shift_cont.comp (continuous_id.prodMk continuous_const))
  exact (hQ.comp hpath).intervalIntegrable _ _

set_option maxHeartbeats 2400000 in
private lemma d_classical_evolution (j : Fin 3)
    (hZ4 : ZhuGainLossZ4)
    (B b L d : ℝ) (hB : 0 < B) (hb : 0 < b)
    (hL : 0 < L) (hd : 0 < d)
    (f : SpacePath) (hf : IsMild3DSol 12 f)
    (D : SpacePoint → ℝ) (hc : Continuous (f 0)) (hDc : Continuous D)
    (hD : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => f 0 (x + axis j r, v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : SpacePoint ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (T : ℕ) :
    ∃ g dg : SpacePath,
      Continuous (Function.uncurry g) ∧
      Continuous (Function.uncurry dg) ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        g t =ᵐ[volume] f t ∧
        (∀ x : Torus3, ∀ v : Vec3,
          HasDerivAt (fun r : ℝ => g t (x + axis j r, v)) (dg t (x, v)) 0) ∧
        ∀ xv : SpacePoint,
          IntervalIntegrable
            (fun s => Q (fun w => g s ((shift3D s xv).1, w)) xv.2) volume 0 t ∧
          g t (shift3D t xv) = g 0 xv +
            ∫ s in (0 : ℝ)..t, Q (fun w => g s ((shift3D s xv).1, w)) xv.2 := by
  have hT : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  let M := d_evol_main (T : ℝ) B b (f 0)
  obtain ⟨W, hw, hwb, hM, hstep, hlin⟩ :=
    d_evol_duhamel_estimates j (T : ℝ) B b L d hT hB hb hL hd
      f hf D hc hDc hD hDb hgauss
  have hwp (t : ℝ) (v : Vec3) : 0 < W t v :=
    (Real.exp_pos _).trans_le (hw t v)
  obtain ⟨F, hF, hfix⟩ := d_picard_fixed W M hwp hwb hM
  let g : SpacePath := fun t x => F (0, t, x)
  have hgc : Continuous (Function.uncurry g) :=
    hF.1.comp (continuous_const.prodMk continuous_id)
  have hae (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
      g t =ᵐ[volume] f t :=
    d_evol_ae_limit W M (T : ℝ) B b hB hw f hf hgauss hstep F hF hfix t ht
  have hslice (t : ℝ) : Continuous (g t) :=
    hgc.comp (continuous_const.prodMk continuous_id)
  have hzero : g 0 = f 0 :=
    d_continuous_eq (hslice 0) hc (hae 0 ⟨le_rfl, hT⟩)
  have hclamp (t : ℝ) : g t = g (d_evol_time T t) := by
    funext x
    change F (0, t, x) = F (0, d_evol_time T t, x)
    rw [congrFun hfix (0, t, x),
      congrFun hfix (0, d_evol_time T t, x)]
    simp only [M, d_evol_main,
      d_evol_time_eq (d_evol_time_mem (T : ℝ) t hT)]
  have hgb (t : ℝ) (x : SpacePoint) :
      0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
    let s := d_evol_time T t
    have hs : s ∈ Icc (0 : ℝ) (T : ℝ) :=
      d_evol_time_mem _ _ hT
    have h₁ : (fun y => max (g s y) 0) = g s := by
      apply d_continuous_eq ((hslice s).max continuous_const) (hslice s)
      filter_upwards [hae s hs] with y hy
      rw [hy, max_eq_left (hf.nonneg s hs.1 y)]
    have h₂ : (fun y : SpacePoint =>
        min (g s y) (B * Real.exp (-b * ‖y.2‖ ^ 2))) = g s := by
      have hbound : Continuous (fun y : SpacePoint =>
          B * Real.exp (-b * ‖y.2‖ ^ 2)) := by fun_prop
      apply d_continuous_eq ((hslice s).min hbound) (hslice s)
      filter_upwards [hae s hs, hgauss s hs.1] with y hy hy'
      rw [hy]
      exact min_eq_left hy'
    rw [hclamp t]
    exact ⟨max_eq_left_iff.mp (congrFun h₁ x),
      min_eq_left_iff.mp (congrFun h₂ x)⟩
  let G : DField := fun z => g z.2.1 z.2.2
  have hclip (s : ℝ) (x : SpacePoint) :
      d_evol_clip B b F (0, s, x) = g s x := by
    change max 0 (min (g s x) (B * Real.exp (-b * ‖x.2‖ ^ 2))) = g s x
    rw [min_eq_left (hgb s x).2, max_eq_right (hgb s x).1]
  have hclipG (s : ℝ) (x : SpacePoint) :
      d_evol_clip B b G (0, s, x) = g s x := by
    change max 0 (min (g s x) (B * Real.exp (-b * ‖x.2‖ ^ 2))) = g s x
    rw [min_eq_left (hgb s x).2, max_eq_right (hgb s x).1]
  have hmain (t : ℝ) (x : SpacePoint) :
      g t x = f 0 (shift3D (-(d_evol_time T t)) x) +
        ∫ s in (0 : ℝ)..d_evol_time T t,
          Q (fun w => g s ((shift3D (s - d_evol_time T t) x).1, w)) x.2 := by
    have h := congrFun hfix (0, t, x)
    simp only [M, d_evol_main, hclip] at h
    exact h
  have hmainG :
      (fun t x => d_evol_main (T : ℝ) B b (f 0) G (0, t, x)) = g := by
    funext t x
    simp only [d_evol_main, hclipG]
    exact (hmain t x).symm
  obtain ⟨hN, hInt, hquot⟩ := hlin g hgc hgb
  have hquot' (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : SpacePoint) :
      d_evol_slope j g r t x =
        d_evol_linear j (T : ℝ) (f 0) D g
          (fun z => d_evol_slope j g r z.2.1 z.2.2) (r, t, x) := by
    have h := hquot r hr t x
    change d_evol_slope j
      (fun s y => d_evol_main (T : ℝ) B b (f 0) G (0, s, y)) r t x = _ at h
    rw [hmainG] at h
    exact h
  obtain ⟨dg, hdgc, hder⟩ := d_evol_derivative j hN hwp hwb g
    (fun r _ => d_evol_slope_control j hB hw g hgc hgb r) hquot'
  refine ⟨g, dg, hgc, hdgc, ?_⟩
  intro t ht
  refine ⟨hae t ht, hder t, ?_⟩
  intro x
  refine ⟨hInt x t ht, ?_⟩
  have h := hmain t (shift3D t x)
  rw [d_evol_time_eq ht, d_evol_shift_cancel] at h
  simp_rw [d_evol_shift_sub] at h
  rw [hzero]
  exact h

theorem regular_axis (j : Fin 3)
    (hZ4 : ZhuGainLossZ4)
    (B b L d : ℝ) (hB : 0 < B) (hb : 0 < b) (hL : 0 < L) (hd : 0 < d)
    (f : SpacePath) (hsol : IsMild3DSol 12 f)
    (D₀ : SpacePoint → ℝ) (hc : Continuous (f 0)) (hDc : Continuous D₀)
    (hD : ∀ x : Torus3, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => f 0 (x + axis j r, v)) (D₀ (x, v)) 0)
    (hDb : ∀ x, |D₀ x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : SpacePoint ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    ∃ g dg : ℝ → Torus3 × Vec3 → ℝ,
      Continuous (Function.uncurry g) ∧
      Continuous (Function.uncurry dg) ∧
      (∀ t ≥ 0, ∀ x : Torus3, ∀ v : Vec3,
        HasDerivAt (fun r : ℝ => g t (x + axis j r, v)) (dg t (x, v)) 0) ∧
      g 0 = f 0 ∧
      (∀ t ≥ 0, ∀ xv, 0 ≤ g t xv ∧
        g t xv ≤ B * Real.exp (-b * ‖xv.2‖ ^ 2)) ∧
      (∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
      (∀ xv : Torus3 × Vec3, ∀ t ≥ 0,
        IntervalIntegrable
          (fun s => Q (fun w => g s ((shift3D s xv).1, w)) xv.2) volume 0 t ∧
        g t (shift3D t xv) = g 0 xv +
          ∫ s in (0 : ℝ)..t, Q (fun w => g s ((shift3D s xv).1, w)) xv.2) := by
  classical
  choose G D hwin using
    d_classical_evolution j hZ4 B b L d hB hb hL hd f hsol D₀ hc hDc hD hDb hgauss
  choose idx hidx using (fun t : ℝ => exists_nat_gt t)
  let g : SpacePath := fun t => G (idx (max t 0)) (max t 0)
  let dg : SpacePath := fun t => D (idx (max t 0)) (max t 0)
  have hslice (k : ℕ) (t : ℝ) : Continuous (G k t) :=
    (hwin k).1.comp (continuous_const.prodMk continuous_id)
  have hagree (t : ℝ) (k : ℕ) (hk : max t 0 ≤ (k : ℝ)) :
      g t = G k (max t 0) ∧ dg t = D k (max t 0) := by
    let s := max t 0
    let j := idx s
    have hs : 0 ≤ s := le_max_right _ _
    have hj := (hwin j).2.2 s ⟨hs, (hidx s).le⟩
    have hk' := (hwin k).2.2 s ⟨hs, hk⟩
    have he : G j s = G k s :=
      d_continuous_eq (hslice j s) (hslice k s) (hj.1.trans hk'.1.symm)
    refine ⟨he, ?_⟩
    change D j s = D k s
    funext x
    have hd := hj.2.1 x.1 x.2
    rw [he] at hd
    exact hd.unique (hk'.2.1 x.1 x.2)
  have hg : Continuous (Function.uncurry g) :=
    d_window_continuous G g (fun k => (hwin k).1)
      (fun t k hk => (hagree t k hk).1)
  have hdg : Continuous (Function.uncurry dg) :=
    d_window_continuous D dg (fun k => (hwin k).2.1)
      (fun t k hk => (hagree t k hk).2)
  have he (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : t ≤ (k : ℝ)) :
      g t = G k t ∧ dg t = D k t := by
    have h := hagree t k (by rw [max_eq_left ht]; exact hk)
    simpa only [max_eq_left ht] using h
  have hae (t : ℝ) (ht : 0 ≤ t) : g t =ᵐ[volume] f t := by
    rw [(he t ht (idx t) (hidx t).le).1]
    exact ((hwin (idx t)).2.2 t ⟨ht, (hidx t).le⟩).1
  have hgc (t : ℝ) : Continuous (g t) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hg0 : g 0 = f 0 := by
    apply d_continuous_eq (hgc 0) _ (hae 0 le_rfl)
    exact hc
  refine ⟨g, dg, hg, hdg, ?_, hg0, ?_, ?_, ?_⟩
  · intro t ht x v
    obtain ⟨h₁, h₂⟩ := he t ht (idx t) (hidx t).le
    rw [h₁, h₂]
    exact ((hwin (idx t)).2.2 t ⟨ht, (hidx t).le⟩).2.1 x v
  · intro t ht
    let B : SpacePoint → ℝ :=
      fun x => B * Real.exp (-b * ‖x.2‖ ^ 2)
    have hB : Continuous B := by
      unfold B
      fun_prop
    have hlo : (fun x => max (g t x) 0) = g t := by
      apply d_continuous_eq ((hgc t).max continuous_const) (hgc t)
      filter_upwards [hae t ht] with x hx
      rw [hx, max_eq_left (hsol.nonneg t ht x)]
    have hup : (fun x => min (g t x) (B x)) = g t := by
      apply d_continuous_eq ((hgc t).min hB) (hgc t)
      filter_upwards [hae t ht, hgauss t ht] with x hx hx'
      rw [hx]
      exact min_eq_left hx'
    intro x
    exact ⟨max_eq_left_iff.mp (congrFun hlo x), min_eq_left_iff.mp (congrFun hup x)⟩
  · intro t ht
    exact hae t ht
  · intro xv t ht
    let k := idx t
    have hk : t ≤ (k : ℝ) := (hidx t).le
    obtain ⟨hi, hc⟩ := ((hwin k).2.2 t ⟨ht, hk⟩).2.2 xv
    let L (p : SpacePath) (s : ℝ) :=
      Q (fun w => p s ((shift3D s xv).1, w)) xv.2
    have hL : L g =ᵐ[volume.restrict (Ioc 0 t)] L (G k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      unfold L
      rw [(he s hs.1.le k (hs.2.trans hk)).1]
    refine ⟨⟨Integrable.congr hi.1 hL.symm, ?_⟩, ?_⟩
    · simp [Ioc_eq_empty_of_le ht]
    · change g t (shift3D t xv) = g 0 xv + ∫ s in (0 : ℝ)..t, L g s
      change G k t (shift3D t xv) = G k 0 xv + ∫ s in (0 : ℝ)..t, L (G k) s at hc
      rw [(he t ht k hk).1, (he 0 le_rfl k (Nat.cast_nonneg k)).1,
        intervalIntegral.integral_of_le ht, integral_congr_ae hL]
      rw [intervalIntegral.integral_of_le ht] at hc
      exact hc

end BoltzmannRelaxation.PartII
