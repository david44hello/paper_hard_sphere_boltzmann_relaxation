-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Witness
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.SphereGeometry
public import BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PartB_Near
public import BoltzmannRelaxation.Proofs.PartG
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal Topology

private abbrev DPhase := Torus3 × Vec3

private abbrev DPlanar := Torus1 × Vec3

private abbrev DPath := ℝ → DPlanar → ℝ

private def d_proj (x : DPhase) : DPlanar := (x.1 0, x.2)

private lemma d_circle_prob : IsProbabilityMeasure (volume : Measure Torus1) := by
  constructor
  first
  | solve | simp
  | obtain ⟨R, hR⟩ :=
      (isCompact_univ (X := Torus1)).isBounded.subset_closedBall (0 : Torus1)
    have he : Metric.closedBall (0 : Torus1) (max R 1) = Set.univ :=
      Set.eq_univ_of_univ_subset
        (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
    have h : (1 : ℝ) ≤ 2 * max R 1 := by
      linarith [le_max_right R (1 : ℝ)]
    rw [← he, AddCircle.volume_closedBall]
    simp [min_eq_left h, min_eq_right h]

private lemma d_proj_mp :
    MeasurePreserving d_proj volume volume := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) := d_circle_prob
  have he : MeasurePreserving (fun x : Torus3 => x 0) volume volume :=
    measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure Torus1)) 0
  have hi : MeasurePreserving (id : Vec3 → Vec3) volume volume :=
    ⟨measurable_id, Measure.map_id⟩
  first
  | exact he.prod hi
  | exact he.prodMap hi

private lemma d_Q_scale (c : ℝ) (g : Vec3 → ℝ) (v : Vec3) :
    Q (fun w => c * g w) v = c * (c * Q g v) := by
  have hp : Qplus (fun w => c * g w) (fun w => c * g w) v =
      c * (c * Qplus g g v) := by
    unfold Qplus
    have e (w : Vec3) (σ : Sphere2) :
        ‖v - w‖ *
          (c * g (vPost v w σ.1) * (c * g (wPost v w σ.1))) =
        c * (c * (‖v - w‖ *
          (g (vPost v w σ.1) * g (wPost v w σ.1)))) := by
      ring
    simp_rw [e, integral_const_mul]
  have hn : nu (fun w => c * g w) v = c * nu g v := by
    unfold nu
    have e (w : Vec3) : ‖v - w‖ * (c * g w) = c * (‖v - w‖ * g w) := by
      ring
    simp_rw [e, integral_const_mul]
  unfold Q
  rw [hp, hn]
  ring

private lemma d_continuous_eq {g h : DPlanar → ℝ}
    (hg : Continuous g) (hh : Continuous h) (he : g =ᵐ[volume] h) :
    g = h := by
  funext x
  by_contra hx
  let U := {y : DPlanar | g y = h y}ᶜ
  have hu : IsOpen U := (isClosed_eq hg hh).isOpen_compl
  have hz : volume U = 0 := ae_iff.mp he
  exact (hu.measure_pos volume ⟨x, hx⟩).ne' hz

private lemma d_window_continuous
    (G : ℕ → DPath) (g : DPath)
    (hc : ∀ k, Continuous (Function.uncurry (G k)))
    (he : ∀ (t : ℝ) (k : ℕ), max t 0 ≤ (k : ℝ) → g t = G k (max t 0)) :
    Continuous (Function.uncurry g) := by
  let q : ℝ × DPlanar → ℝ × DPlanar := fun x => (max x.1 0, x.2)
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

private lemma d_torus_coe_cont :
    Continuous (fun t : ℝ => (t : Torus1)) := by
  first
  | fun_prop
  | exact continuous_quotient_mk'
  | exact AddCircle.continuous_mk' _

private lemma d_torus_period (t : ℝ) :
    ((t + 1 : ℝ) : Torus1) = (t : Torus1) := by
  rw [AddCircle.coe_add]
  simp [Torus1]

private lemma d_periodic_deriv {φ : ℝ → ℝ}
    (hc : ContDiff ℝ 1 φ) (hp : Function.Periodic φ 1) :
    Function.Periodic (deriv φ) 1 := by
  intro t
  have hd := (contDiff_one_iff_deriv.mp hc).1
  have h := (hd (t + 1)).hasDerivAt.comp t
    ((hasDerivAt_id' t).add_const 1)
  have he : φ ∘ (fun x : ℝ => x + 1) = φ := funext hp
  rw [he, mul_one] at h
  exact h.unique (hd t).hasDerivAt

private lemma d_periodic_ftc {F G : ℝ → ℝ}
    (hp : Function.Periodic F 1)
    (hd : ∀ t, HasDerivAt F (G t) t)
    (hc : Continuous G) :
    (∫ t in Ioc (0 : ℝ) 1, G t) = 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  have h := hp 0
  rw [zero_add] at h
  rw [he, h, sub_self]

private lemma d_periodic_primitive {G : ℝ → ℝ}
    (hc : Continuous G) (hp : Function.Periodic G 1)
    (hz : (∫ t in Ioc (0 : ℝ) 1, G t) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ 1 P ∧ Function.Periodic P 1 ∧
      ∀ t, HasDerivAt P (G t) t := by
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, G s
  have hd (t : ℝ) : HasDerivAt P (G t) t := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  have he : deriv P = G := funext fun t => (hd t).deriv
  have hcd : ContDiff ℝ 1 P := by
    rw [contDiff_one_iff_deriv, he]
    exact ⟨fun t => (hd t).differentiableAt, hc⟩
  refine ⟨P, hcd, ?_, hd⟩
  intro t
  have hi : (∫ s in t..t + 1, G s) = 0 := by
    have h := hp.intervalIntegral_add_eq t 0
    rw [zero_add, intervalIntegral.integral_of_le zero_le_one, hz] at h
    exact h
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t)
    (hc.intervalIntegrable (μ := volume) t (t + 1))
  rw [hi, add_zero] at ha
  exact ha.symm

private lemma d_periodic_square_zero {H : ℝ → ℝ}
    (hc : Continuous H) (hp : Function.Periodic H 1)
    (hz : (∫ t in Ioc (0 : ℝ) 1, H t ^ 2) = 0) :
    ∀ t, H t = 0 := by
  have hper : Function.Periodic (fun t => H t ^ 2) 1 := by
    intro t
    simp only [hp t]
  obtain ⟨P, _, hP, hd⟩ :=
    d_periodic_primitive (hc.pow 2) hper hz
  have hm : Monotone P := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact sq_nonneg _
  intro t
  have hl : P (t - 1) = P t := by
    simpa using (hP (t - 1)).symm
  have he : P =ᶠ[𝓝 t] fun _ => P t := by
    filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith)
      (show t < t + 1 by linarith)] with s hs
    exact le_antisymm ((hm hs.2.le).trans_eq (hP t))
      (hl.symm.trans_le (hm hs.1.le))
  have hzero : HasDerivAt P 0 t :=
    (hasDerivAt_const t (P t)).congr_of_eventuallyEq he
  exact sq_eq_zero_iff.mp ((hd t).unique hzero)

set_option maxHeartbeats 1200000 in
private lemma d_weak_classical_real
    (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hpF : Function.Periodic F 1) (hpG : Function.Periodic G 1)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      (∫ t in Ioc (0 : ℝ) 1, F t * deriv φ t) =
        -∫ t in Ioc (0 : ℝ) 1, G t * φ t) :
    ∀ t, HasDerivAt F (G t) t := by
  have hz : (∫ t in Ioc (0 : ℝ) 1, G t) = 0 := by
    have h := hw (fun _ => 1) contDiff_const (fun _ => rfl)
    simpa using h
  obtain ⟨P, hPc, hPp, hPd⟩ := d_periodic_primitive hG hpG hz
  let c := ∫ t in Ioc (0 : ℝ) 1, F t - P t
  let H (t : ℝ) := F t - P t - c
  have hHc : Continuous H := (hF.sub hPc.continuous).sub continuous_const
  have hHp : Function.Periodic H 1 := by
    intro t
    simp only [H, hpF t, hPp t]
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntegrableOn g (Ioc (0 : ℝ) 1) :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hHz : (∫ t in Ioc (0 : ℝ) 1, H t) = 0 := by
    unfold H
    rw [integral_sub (hi (fun t => F t - P t) (hF.sub hPc.continuous))
      (hi (fun _ => c) continuous_const), setIntegral_const]
    simp [c, Measure.real, Real.volume_Ioc, smul_eq_mul]
  obtain ⟨B, hBc, hBp, hBd⟩ := d_periodic_primitive hHc hHp hHz
  have htest := hw B hBc hBp
  have hder : deriv B = H := funext fun t => (hBd t).deriv
  rw [hder] at htest
  have hprod : Function.Periodic (fun t => (P t + c) * B t) 1 := by
    intro t
    simp only [hPp t, hBp t]
  have hft := d_periodic_ftc
    (G := fun t => G t * B t + (P t + c) * H t)
    hprod (fun t => ((hPd t).add_const c).mul (hBd t))
    ((hG.mul hBc.continuous).add
      ((hPc.continuous.add continuous_const).mul hHc))
  have hiGB := hi (fun t => G t * B t) (hG.mul hBc.continuous)
  have hiPH := hi (fun t => (P t + c) * H t)
    ((hPc.continuous.add continuous_const).mul hHc)
  rw [integral_add hiGB hiPH] at hft
  have hs : (∫ t in Ioc (0 : ℝ) 1, H t ^ 2) = 0 := by
    have he (t : ℝ) :
        H t ^ 2 = F t * H t - (P t + c) * H t := by
      unfold H
      ring
    simp_rw [he]
    rw [integral_sub (hi (fun t => F t * H t) (hF.mul hHc)) hiPH]
    linarith only [htest, hft]
  have he : F = fun t => P t + c := by
    funext t
    have h := d_periodic_square_zero hHc hHp hs t
    unfold H at h
    linarith only [h]
  rw [he]
  exact fun t => (hPd t).add_const c

private lemma d_weak_classical
    (p dp : DPlanar → ℝ) (hp : Continuous p) (hdp : Continuous dp)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3, ∫ t in Ioc (0 : ℝ) 1, p ((t : Torus1), v) * deriv φ t =
        -∫ t in Ioc (0 : ℝ) 1, dp ((t : Torus1), v) * φ t) :
    ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun t : ℝ => p (x + (t : Torus1), v)) (dp (x, v)) 0 := by
  intro x v
  let F (t : ℝ) := p ((t : Torus1), v)
  let G (t : ℝ) := dp ((t : Torus1), v)
  have hF : Continuous F :=
    hp.comp (d_torus_coe_cont.prodMk continuous_const)
  have hG : Continuous G :=
    hdp.comp (d_torus_coe_cont.prodMk continuous_const)
  have hFp : Function.Periodic F 1 := by
    intro t
    simp only [F, d_torus_period]
  have hGp : Function.Periodic G 1 := by
    intro t
    simp only [G, d_torus_period]
  have hd := d_weak_classical_real F G hF hG hFp hGp
    (fun φ hc hper => hw φ hc hper v)
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : Torus1) = x :=
    QuotientAddGroup.mk_surjective x
  have h := (hd (a + 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_add a)
  simpa only [Function.comp_def, F, G, add_zero, mul_one,
    AddCircle.coe_add] using h

private lemma d_classical_weak
    (p dp : DPlanar → ℝ) (hp : Continuous p) (hdp : Continuous dp)
    (hd : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun t : ℝ => p (x + (t : Torus1), v)) (dp (x, v)) 0) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3, ∫ t in Ioc (0 : ℝ) 1, p ((t : Torus1), v) * deriv φ t =
        -∫ t in Ioc (0 : ℝ) 1, dp ((t : Torus1), v) * φ t := by
  intro φ hc hper v
  let F (t : ℝ) := p ((t : Torus1), v)
  let G (t : ℝ) := dp ((t : Torus1), v)
  have hF : Continuous F :=
    hp.comp (d_torus_coe_cont.prodMk continuous_const)
  have hG : Continuous G :=
    hdp.comp (d_torus_coe_cont.prodMk continuous_const)
  have hder (t : ℝ) : HasDerivAt F (G t) t := by
    have h₁ : HasDerivAt (fun s : ℝ => p ((t : Torus1) + (s : Torus1), v))
        (G t) (t - t) := by
      rw [sub_self]
      exact hd _ _
    have h₂ := HasDerivAt.comp (h := fun s : ℝ => s - t) t h₁
      ((hasDerivAt_id' t).sub_const t)
    have he (s : ℝ) : (t : Torus1) + ((s - t : ℝ) : Torus1) =
        (s : Torus1) := by
      rw [← AddCircle.coe_add, add_sub_cancel]
    simpa only [Function.comp_def, he, mul_one, F] using h₂
  obtain ⟨hφd, hφc⟩ := contDiff_one_iff_deriv.mp hc
  have hprod : Function.Periodic (fun t => F t * φ t) 1 := by
    intro t
    simp only [F, d_torus_period, hper t]
  have h := d_periodic_ftc
    (G := fun t => G t * φ t + F t * deriv φ t)
    hprod (fun t => (hder t).mul (hφd t).hasDerivAt)
    ((hG.mul hc.continuous).add (hF.mul hφc))
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntegrableOn g (Ioc (0 : ℝ) 1) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_add (hi (fun t => G t * φ t) (hG.mul hc.continuous))
    (hi (fun t => F t * deriv φ t) (hF.mul hφc))] at h
  change (∫ t in Ioc (0 : ℝ) 1, F t * deriv φ t) =
    -∫ t in Ioc (0 : ℝ) 1, G t * φ t
  linarith only [h]

private abbrev DGrid := ℝ × ℝ × DPlanar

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
    (p : DPlanar → ℝ) (F : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  let x := z.2.2
  p (shift1D (-t) x) +
    ∫ s in (0 : ℝ)..t,
      Q (fun w => d_evol_clip B b F
        (z.1, s, (shift1D (s - t) x).1, w)) x.2

private noncomputable def d_evol_slope
    (g : DPath) (r : ℝ) (t : ℝ) (x : DPlanar) : ℝ :=
  (g t (x.1 + (r : Torus1), x.2) - g t x) / r

private noncomputable def d_evol_initial
    (p D : DPlanar → ℝ) (r : ℝ) (x : DPlanar) : ℝ :=
  if r = 0 then D x else
    (p (x.1 + (r : Torus1), x.2) - p x) / r

private noncomputable def d_evol_cross
    (p q : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus p q v - p v * nu q v

private noncomputable def d_evol_linear
    (T : ℝ) (p D : DPlanar → ℝ) (g : DPath)
    (F : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  let x := z.2.2
  let r := z.1
  d_evol_initial p D r (shift1D (-t) x) +
    ∫ s in (0 : ℝ)..t,
      let y := (shift1D (s - t) x).1
      d_evol_cross (fun w => F (r, s, y, w))
        (fun w => g s (y + (r : Torus1), w)) x.2 +
      d_evol_cross (fun w => g s (y, w))
        (fun w => F (r, s, y, w)) x.2

private lemma d_evol_shift_cancel (t : ℝ) (x : DPlanar) :
    shift1D (-t) (shift1D t x) = x := by
  change (x.1 + ((t * x.2 0 : ℝ) : Torus1) +
    (((-t) * x.2 0 : ℝ) : Torus1), x.2) = x
  rw [add_assoc, ← AddCircle.coe_add, neg_mul, add_neg_cancel]
  simp

private lemma d_evol_shift_sub (s t : ℝ) (x : DPlanar) :
    shift1D (s - t) (shift1D t x) = shift1D s x := by
  change (x.1 + ((t * x.2 0 : ℝ) : Torus1) +
    (((s - t) * x.2 0 : ℝ) : Torus1), x.2) =
    (x.1 + ((s * x.2 0 : ℝ) : Torus1), x.2)
  rw [add_assoc, ← AddCircle.coe_add,
    show t * x.2 0 + (s - t) * x.2 0 = s * x.2 0 by ring]

private lemma d_evol_time_mem (T t : ℝ) (hT : 0 ≤ T) :
    d_evol_time T t ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma d_evol_time_eq {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    d_evol_time T t = t := by
  simp only [d_evol_time, min_eq_left ht.2, max_eq_right ht.1]

private lemma d_evol_slope_cont
    (g : DPath) (hg : Continuous (Function.uncurry g)) (r : ℝ) :
    Continuous (fun z : DGrid => d_evol_slope g r z.2.1 z.2.2) := by
  have h₁ : Continuous (fun z : DGrid =>
      (z.2.1, z.2.2.1 + (r : Torus1), z.2.2.2)) := by fun_prop
  have h₂ : Continuous (fun z : DGrid => z.2) := continuous_snd
  exact ((hg.comp h₁).sub (hg.comp h₂)).div_const r

private lemma d_evol_slope_control
    {W : ℝ → Vec3 → ℝ} {B b : ℝ}
    (hB : 0 < B)
    (hw : ∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v)
    (g : DPath) (hg : Continuous (Function.uncurry g))
    (hb : ∀ t x, 0 ≤ g t x ∧
      g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (r : ℝ) :
    DControlled W (fun z => d_evol_slope g r z.2.1 z.2.2) := by
  refine ⟨d_evol_slope_cont g hg r, (2 * B) / |r|, by positivity, ?_⟩
  intro z
  let t := z.2.1
  let x := z.2.2
  let y : DPlanar := (x.1 + (r : Torus1), x.2)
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
    (f : DPath) (hf : IsMildPlanarSol 12 f)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : DPlanar ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (hstep : ∀ F, DControlled W F →
      ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
        |F (0, t, x) - f t x| ≤ C * W t x.2) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
        |M F (0, t, x) - f t x| ≤ C / 2 * W t x.2)
    (F : DField) (hF : DControlled W F) (he : F = M F) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (fun x => F (0, t, x)) =ᵐ[volume] f t := by
  obtain ⟨A, hA, hAb⟩ := hF.2
  let C (n : ℕ) := (A + B) * (1 / 2 : ℝ) ^ n
  have hC (n : ℕ) : 0 ≤ C n := by unfold C; positivity
  have hiter (n : ℕ) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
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
  have hall : ∀ᵐ x : DPlanar ∂volume, ∀ n : ℕ,
      |F (0, t, x) - f t x| ≤ C n * W t x.2 :=
    ae_all_iff.mpr fun n => hiter n t ht
  filter_upwards [hall] with x hx
  have hlim : Tendsto C atTop (𝓝 0) := d_half_limit (A + B)
  have h := hlim.mul (tendsto_const_nhds (x := W t x.2))
  rw [zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ge_of_tendsto h (Eventually.of_forall hx)) (abs_nonneg _)))

private lemma d_evol_derivative
    {W : ℝ → Vec3 → ℝ} {N : DField → DField}
    (hN : DPicard W N)
    (hw : ∀ t v, 0 < W t v)
    (hwb : ∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J)
    (g : DPath)
    (hs : ∀ r : ℝ, r ≠ 0 →
      DControlled W (fun z => d_evol_slope g r z.2.1 z.2.2))
    (he : ∀ r : ℝ, r ≠ 0 → ∀ t x,
      d_evol_slope g r t x =
        N (fun z => d_evol_slope g r z.2.1 z.2.2) (r, t, x)) :
    ∃ dg : DPath, Continuous (Function.uncurry dg) ∧
      ∀ t, ∀ x : Torus1, ∀ v : Vec3,
        HasDerivAt (fun r : ℝ => g t (x + (r : Torus1), v)) (dg t (x, v)) 0 := by
  obtain ⟨H, hH, hfix⟩ := d_picard_fixed W N hw hwb hN
  let dg : DPath := fun t x => H (0, t, x)
  have hdc : Continuous (Function.uncurry dg) :=
    hH.1.comp (continuous_const.prodMk continuous_id)
  have hquot (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : DPlanar) :
      H (r, t, x) = d_evol_slope g r t x := by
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
    Continuous (fun z : ℝ × DPlanar => shift1D z.1 z.2) := by
  have h : Continuous (fun z : ℝ × DPlanar => z.1 * z.2.2 0) := by
    fun_prop
  exact (continuous_snd.fst.add (d_torus_coe_cont.comp h)).prodMk
    continuous_snd.snd

private lemma d_evol_time_cont (T : ℝ) :
    Continuous (d_evol_time T) :=
  continuous_const.max (continuous_id.min continuous_const)

set_option maxHeartbeats 1600000 in
private lemma d_evol_integral_cont
    (T : ℝ) (hT : 0 ≤ T) (H : DField) (hH : Continuous H) :
    Continuous (fun z : DGrid =>
      ∫ s in (0 : ℝ)..d_evol_time T z.2.1,
        H (z.1, s, shift1D (s - d_evol_time T z.2.1) z.2.2)) := by
  classical
  let τ (z : DGrid) := d_evol_time T z.2.1
  have hτ : Continuous τ := (d_evol_time_cont T).comp continuous_snd.fst
  let F (p : DGrid × ℝ) :=
    H (p.1.1, p.2, shift1D (p.2 - τ p.1) p.1.2.2)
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

private lemma d_evol_initial_deriv
    (p D : DPlanar → ℝ)
    (hd : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + (r : Torus1), v)) (D (x, v)) 0)
    (x : DPlanar) (r s : ℝ) :
    HasDerivAt (fun t : ℝ => p (x.1 + ((t * r : ℝ) : Torus1), x.2))
      (D (x.1 + ((s * r : ℝ) : Torus1), x.2) * r) s := by
  let y := x.1 + ((s * r : ℝ) : Torus1)
  have h₁ : HasDerivAt (fun t : ℝ => p (y + (t : Torus1), x.2))
      (D (y, x.2)) (s * r - s * r) := by
    rw [sub_self]
    exact hd _ _
  have h₂ : HasDerivAt (fun t : ℝ => t * r - s * r) r s := by
    simpa using ((hasDerivAt_id' s).mul_const r).sub_const (s * r)
  have h := HasDerivAt.comp (h := fun t : ℝ => t * r - s * r) s h₁ h₂
  have he (t : ℝ) :
      y + ((t * r - s * r : ℝ) : Torus1) =
        x.1 + ((t * r : ℝ) : Torus1) := by
    unfold y
    rw [add_assoc, ← AddCircle.coe_add, add_sub_cancel]
  simpa only [Function.comp_def, he, y] using h

set_option maxHeartbeats 1600000 in
private lemma d_evol_initial_data
    {p D : DPlanar → ℝ} {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hDc : Continuous D)
    (hder : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + (r : Torus1), v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2)) :
    Continuous (fun z : ℝ × DPlanar => d_evol_initial p D z.1 z.2) ∧
      ∀ r x, |d_evol_initial p D r x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2) := by
  let F (z : ℝ × DPlanar) (s : ℝ) :=
    D (z.2.1 + ((s * z.1 : ℝ) : Torus1), z.2.2)
  have hc (z : ℝ × DPlanar) : Continuous (F z) :=
    hDc.comp ((continuous_const.add
      (d_torus_coe_cont.comp (continuous_id.mul continuous_const))).prodMk
        continuous_const)
  have hi (z : ℝ × DPlanar) : IntegrableOn (F z) (Ioc (0 : ℝ) 1) :=
    (hc z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (r : ℝ) (x : DPlanar) :
      d_evol_initial p D r x = ∫ s in Ioc (0 : ℝ) 1, F (r, x) s := by
    by_cases hr : r = 0
    · subst r
      simp [d_evol_initial, F, setIntegral_const, Measure.real,
        Real.volume_Ioc, smul_eq_mul]
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => p (x.1 + ((t * r : ℝ) : Torus1), x.2))
      (a := (0 : ℝ)) (b := 1)
      (fun s _ => d_evol_initial_deriv p D hder x r s)
      (((hc (r, x)).mul continuous_const).intervalIntegrable 0 1)
    change (∫ s in (0 : ℝ)..1, F (r, x) s * r) = _ at hft
    rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const] at hft
    simp only [one_mul, zero_mul, AddCircle.coe_zero, add_zero] at hft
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
      have h : Continuous (fun y : ℝ × DPlanar => F y s) :=
        hDc.comp ((continuous_snd.fst.add
          (d_torus_coe_cont.comp (continuous_const.mul continuous_fst))).prodMk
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
    (T : ℝ) (I : ℝ → DPlanar → ℝ) (H : DField) (z : DGrid) : ℝ :=
  let t := d_evol_time T z.2.1
  I z.1 (shift1D (-t) z.2.2) +
    ∫ s in (0 : ℝ)..t, H (z.1, s, shift1D (s - t) z.2.2)

private lemma d_evol_path_cont
    (H : DField) (hH : Continuous H) (r t : ℝ) (x : DPlanar) :
    Continuous (fun s : ℝ => H (r, s, shift1D (s - t) x)) :=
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
    (I : ℝ → DPlanar → ℝ) (hI : Continuous (Function.uncurry I))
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
      (t : ℝ) (x : DPlanar) :
      |d_evol_flow T I (S F) (r, t, x) -
        d_evol_flow T I (S G) (r, t, x)| ≤ C / 2 * W t x.2 := by
    let τ := d_evol_time T t
    have hτ : τ ∈ Icc (0 : ℝ) T := d_evol_time_mem T t hT
    have hp := d_evol_path_cont _ (hc F hF) r τ x
    have hq := d_evol_path_cont _ (hc G hG) r τ x
    have h := d_evol_integral_bound hw hC hτ x.2
      (fun s => S F (r, s, shift1D (s - τ) x))
      (fun s => S G (r, s, shift1D (s - τ) x))
      (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
      (ae_of_all _ fun s => hlip F G hF hG r C hC hb' s
        (shift1D (s - τ) x))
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
        I z.1 (shift1D (-(d_evol_time T z.2.1)) z.2.2)) :=
      hI.comp (continuous_fst.prodMk
        (d_evol_shift_cont.comp (ht.neg.prodMk continuous_snd.snd)))
    exact hinit.add (d_evol_integral_cont T hT _ (hc F hF))
  · intro z
    have h := hcontract F (fun _ => 0) hF (d_control_zero W)
      z.1 C hC (fun t x => by simpa using hCb (z.1, t, x)) z.2.1 z.2.2
    have he : d_evol_flow T I (S (fun _ => 0)) z =
        I z.1 (shift1D (-(d_evol_time T z.2.1)) z.2.2) := by
      simp [d_evol_flow, hz]
    change |d_evol_flow T I (S F) z -
      d_evol_flow T I (S (fun _ => 0)) z| ≤ C / 2 * W z.2.1 z.2.2.2 at h
    rw [he] at h
    have h₁ := hAb z.1 (shift1D (-(d_evol_time T z.2.1)) z.2.2) z.2.1
    have h₂ := abs_sub_le (d_evol_flow T I (S F) z)
      (I z.1 (shift1D (-(d_evol_time T z.2.1)) z.2.2)) 0
    simp only [sub_zero] at h₂
    rw [add_mul]
    exact h₂.trans ((add_le_add h h₁).trans_eq (add_comm _ _))

private lemma d_evol_main_picard
    {T B b d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hT : 0 ≤ T) (hB : 0 < B)
    (p : DPlanar → ℝ) (hp : Continuous p)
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

private noncomputable def d_evol_base (g : DPath) (z : DGrid) : ℝ :=
  g z.2.1 z.2.2

private noncomputable def d_evol_translated (g : DPath) (z : DGrid) : ℝ :=
  g z.2.1 (z.2.2.1 + (z.1 : Torus1), z.2.2.2)

private lemma d_evol_base_fields
    {m B b : ℝ} (hB : 0 < B) (hmb : m ≤ b)
    (g : DPath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    DEField m (d_evol_base g) ∧ DEField m (d_evol_translated g) := by
  have hb' (t : ℝ) (x : DPlanar) :
      |g t x| ≤ B * Real.exp (-m * ‖x.2‖ ^ 2) := by
    rw [abs_of_nonneg (hgb t x).1]
    exact (hgb t x).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hmb) (sq_nonneg _))) hB.le)
  refine ⟨⟨hg.comp continuous_snd, B, hB.le,
    fun z => hb' z.2.1 z.2.2⟩, ?_, B, hB.le, ?_⟩
  · exact hg.comp (continuous_snd.fst.prodMk
      ((continuous_snd.snd.fst.add (d_torus_coe_cont.comp continuous_fst)).prodMk
        continuous_snd.snd.snd))
  · exact fun z => hb' z.2.1 (z.2.2.1 + (z.1 : Torus1), z.2.2.2)

set_option maxHeartbeats 2400000 in
private lemma d_evol_linear_picard
    {T B b L d m : ℝ} {W : ℝ → Vec3 → ℝ}
    (hw : DEWindow T B b d m W) (hT : 0 ≤ T)
    (hB : 0 < B) (hL : 0 < L) (hd : 0 < d)
    (p D : DPlanar → ℝ) (hDc : Continuous D)
    (hD : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => p (x + (r : Torus1), v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (g : DPath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    DPicard W (d_evol_linear T p D g) := by
  let P := d_evol_translated g
  let R := d_evol_base g
  let S := d_evol_force P R
  obtain ⟨hR, hP⟩ := d_evol_base_fields hB hw.base g hg hgb
  obtain ⟨hi, hib⟩ := d_evol_initial_data hL hd hDc hD hDb
  have hc (F : DField) (hF : DControlled W F) : Continuous (S F) :=
    (d_evol_pair_cont hw.pos (d_evol_control_field hw hF) hP).add
      (d_evol_pair_cont hw.pos hR (d_evol_control_field hw hF))
  have hz (z : DGrid) : S (fun _ => 0) z = 0 := by
    simp [S, d_evol_force, d_evol_pair, d_evol_at, d_evol_cross, Qplus, nu]
  refine d_evol_flow_picard hw hT (d_evol_initial p D) hi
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
      let y : DPlanar := (x.1 + (r : Torus1), w)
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

private lemma d_evol_collision_cont
    {m B b : ℝ} (hm : 0 < m) (hB : 0 < B) (hmb : m ≤ b)
    (g : DPath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Continuous (fun z : ℝ × DPlanar =>
      Q (fun w => g z.1 (z.2.1, w)) z.2.2) := by
  have h := (d_evol_base_fields hB hmb g hg hgb).1
  have heq : (fun z : ℝ × DPlanar => Q (fun w => g z.1 (z.2.1, w)) z.2.2) =
      fun z => d_evol_pair (d_evol_base g) (d_evol_base g) (0, z) := by
    funext z
    have hat : d_evol_at (d_evol_base g) (0, z) = fun w => g z.1 (z.2.1, w) := rfl
    simp only [d_evol_pair, hat]
    rfl
  rw [heq]
  exact (d_evol_pair_cont hm h h).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 2400000 in
private lemma d_evol_quotient_identity
    {T B b m : ℝ} (hm : 0 < m) (hB : 0 < B) (hmb : m ≤ b)
    (p D : DPlanar → ℝ)
    (g : DPath) (hg : Continuous (Function.uncurry g))
    (hgb : ∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : DPlanar) :
    d_evol_slope
      (fun s y => d_evol_main T B b p
        (fun z => g z.2.1 z.2.2) (0, s, y)) r t x =
    d_evol_linear T p D g
      (fun z => d_evol_slope g r z.2.1 z.2.2) (r, t, x) := by
  let τ := d_evol_time T t
  let y : DPlanar := (x.1 + (r : Torus1), x.2)
  let H (z : ℝ × DPlanar) :=
    Q (fun w => g z.1 (z.2.1, w)) z.2.2
  let A (z : DPlanar) (s : ℝ) := H (s, shift1D (s - τ) z)
  have hH : Continuous H := d_evol_collision_cont hm hB hmb g hg hgb
  have hA (z : DPlanar) : Continuous (A z) :=
    hH.comp (continuous_id.prodMk
      (d_evol_shift_cont.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)))
  have hclip (s : ℝ) (z : DPlanar) :
      d_evol_clip B b (fun a => g a.2.1 a.2.2) (0, s, z) = g s z := by
    change max 0 (min (g s z) (B * Real.exp (-b * ‖z.2‖ ^ 2))) = _
    rw [min_eq_left (hgb s z).2, max_eq_right (hgb s z).1]
  have hmain (z : DPlanar) :
      d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, z) =
        p (shift1D (-τ) z) + ∫ s in (0 : ℝ)..τ, A z s := by
    simp only [d_evol_main, hclip]
    rfl
  have hshift (s : ℝ) :
      (shift1D s y).1 = (shift1D s x).1 + (r : Torus1) := by
    change x.1 + (r : Torus1) + ((s * x.2 0 : ℝ) : Torus1) =
      x.1 + ((s * x.2 0 : ℝ) : Torus1) + (r : Torus1)
    exact add_right_comm _ _ _
  let V (s : ℝ) (w : Vec3) := g s ((shift1D (s - τ) x).1, w)
  let U (s : ℝ) (w : Vec3) := g s ((shift1D (s - τ) x).1 + (r : Torus1), w)
  let Z (s : ℝ) (w : Vec3) := (U s w - V s w) / r
  have hv (s : ℝ) (a : Torus1) :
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
      (p (shift1D (-τ) y) - p (shift1D (-τ) x)) / r =
        d_evol_initial p D r (shift1D (-τ) x) := by
    rw [d_evol_initial, if_neg hr]
    have hy : shift1D (-τ) y =
        ((shift1D (-τ) x).1 + (r : Torus1), (shift1D (-τ) x).2) :=
      Prod.ext (hshift _) rfl
    rw [hy]
  change (d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, y) -
      d_evol_main T B b p (fun a => g a.2.1 a.2.2) (0, t, x)) / r =
    d_evol_initial p D r (shift1D (-τ) x) +
      ∫ s in (0 : ℝ)..τ,
        d_evol_cross (Z s) (U s) x.2 + d_evol_cross (V s) (Z s) x.2
  rw [hmain y, hmain x, ← hinit]
  simp_rw [← he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hA y).intervalIntegrable _ _)
      ((hA x).intervalIntegrable _ _)]
  ring

private lemma d_shift_meas :
    Measurable (fun z : ℝ × DPlanar => shift1D z.1 z.2) := by
  have hc : Continuous (fun r : ℝ => (r : Torus1)) := by
    first
    | fun_prop
    | exact continuous_quotient_mk'
    | exact AddCircle.continuous_mk' _
  have h : Continuous (fun z : ℝ × DPlanar => z.1 * z.2.2 0) := by
    fun_prop
  exact ((continuous_snd.fst.add (hc.comp h)).prodMk continuous_snd.snd).measurable

open MeasureTheory.Measure in
private lemma d_shift_mp (t : ℝ) :
    MeasurePreserving (shift1D t) volume volume := by
  have hm : Measurable (shift1D t) :=
    d_shift_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  change ((volume : Measure Torus1).prod (volume : Measure Vec3))
      (shift1D t ⁻¹' A) =
    ((volume : Measure Torus1).prod (volume : Measure Vec3)) A
  rw [Measure.prod_apply_symm (hm hA), Measure.prod_apply_symm hA]
  apply lintegral_congr_ae
  filter_upwards with v
  let B : Set Torus1 := (fun y : Torus1 => (y, v)) ⁻¹' A
  have hB : MeasurableSet B := (measurable_id.prodMk measurable_const) hA
  have hp : MeasurePreserving
      (fun y : Torus1 => y + ((t * v 0 : ℝ) : Torus1)) volume volume :=
    measurePreserving_add_right volume _
  exact hp.measure_preimage hB.nullMeasurableSet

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

private def d_collision_slice (f : DPath) (p : ℝ × DPlanar) (w : Vec3) : ℝ :=
  f p.1 ((shift1D p.1 p.2).1, w)

private lemma d_collision_slice_meas
    (f : DPath) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × DPlanar =>
      nu (d_collision_slice f p) p.2.2) ∧
    Measurable (fun p : ℝ × DPlanar =>
      Qplus (d_collision_slice f p) (d_collision_slice f p) p.2.2) := by
  apply d_collision_meas (d_collision_slice f) (fun p => p.2.2) _ measurable_snd.snd
  exact hf.comp (measurable_fst.fst.prodMk
    ((d_shift_meas.fst.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 2400000 in
private lemma d_collision_along
    (T : ℝ) (f g : DPath)
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (he : ∀ s ∈ Icc (0 : ℝ) T, g s =ᵐ[volume] f s) :
    ∀ᵐ x : DPlanar ∂volume, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      nu (d_collision_slice g (s, x)) x.2 =
        nu (d_collision_slice f (s, x)) x.2 ∧
      Qplus (d_collision_slice g (s, x)) (d_collision_slice g (s, x)) x.2 =
        Qplus (d_collision_slice f (s, x)) (d_collision_slice f (s, x)) x.2 := by
  let P (p : ℝ × DPlanar) :=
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
  let F (y : Torus1) (v : Vec3) := f s (y, v)
  let G (y : Torus1) (v : Vec3) := g s (y, v)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (Function.uncurry G) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hsec : ∀ᵐ y : Torus1 ∂volume, G y =ᵐ[volume] F y := by
    have hh : ∀ᵐ p ∂(volume : Measure Torus1).prod (volume : Measure Vec3),
        g s p = f s p := he s ⟨hs.1.le, hs.2⟩
    exact Measure.ae_ae_of_ae_prod hh
  let R (p : DPlanar) := nu (G p.1) p.2 = nu (F p.1) p.2 ∧
    Qplus (G p.1) (G p.1) p.2 = Qplus (F p.1) (F p.1) p.2
  have hmc (L : Torus1 → Vec3 → ℝ)
      (hL : Measurable (Function.uncurry L)) :
      Measurable (fun p : DPlanar => nu (L p.1) p.2) ∧
      Measurable (fun p : DPlanar => Qplus (L p.1) (L p.1) p.2) :=
    d_collision_meas (fun p : DPlanar => L p.1) Prod.snd
      (hL.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  have hmG := hmc G hG
  have hmF := hmc F hF
  have hRm : MeasurableSet {p | R p} :=
    (measurableSet_eq_fun hmG.1 hmF.1).inter
      (measurableSet_eq_fun hmG.2 hmF.2)
  have hr : ∀ᵐ p ∂(volume : Measure Torus1).prod (volume : Measure Vec3), R p := by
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
    (f : DPath) (hf : IsMildPlanarSol 12 f)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : DPlanar ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (F : DField) (hF : DControlled W F)
    (C : ℝ) (hC : 0 ≤ C)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
      |F (0, t, x) - f t x| ≤ C * W t x.2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
      |d_evol_main T B b (f 0) F (0, t, x) - f t x| ≤
        C / 2 * W t x.2 := by
  intro t ht
  let P : DPath := fun s x => d_evol_clip B b F (0, s, x)
  let g0 : DPath := fun s x =>
    max 0 (min (f s x) (B * Real.exp (-b * ‖x.2‖ ^ 2)))
  let g : DPath := fun s x =>
    max (P s x - C * W s x.2) (min (g0 s x) (P s x + C * W s x.2))
  have hPclip : DEField m (d_evol_clip B b F) :=
    d_evol_clip_field hB hw.base hF.1
  have hPc : Continuous (Function.uncurry P) :=
    hPclip.1.comp (continuous_const.prodMk continuous_id)
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hWm : Measurable (Function.uncurry W) := hw.cont.measurable
  have hg0m : Measurable (Function.uncurry g0) := by
    have hE : Measurable (fun z : ℝ × DPlanar =>
        B * Real.exp (-b * ‖z.2.2‖ ^ 2)) := by fun_prop
    exact measurable_const.max (hf.meas.min hE)
  have hgm : Measurable (Function.uncurry g) := by
    have hCW : Measurable (fun z : ℝ × DPlanar => C * W z.1 z.2.2) :=
      measurable_const.mul (hWm.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (hPm.sub hCW).max (hg0m.min (hPm.add hCW))
  have hWnn (s : ℝ) (v : Vec3) : 0 ≤ W s v :=
    (Real.exp_pos _).le.trans (hw.lower s v)
  have hP0 (s : ℝ) (x : DPlanar) : 0 ≤ P s x := le_max_left _ _
  have hPE (s : ℝ) (x : DPlanar) :
      P s x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) :=
    max_le (by positivity) (min_le_right _ _)
  have hg0_0 (s : ℝ) (x : DPlanar) : 0 ≤ g0 s x := le_max_left _ _
  have hg0_E (s : ℝ) (x : DPlanar) :
      g0 s x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) :=
    max_le (by positivity) (min_le_right _ _)
  have hgb (s : ℝ) (x : DPlanar) :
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
  have hPg (s : ℝ) (x : DPlanar) : |P s x - g s x| ≤ C * W s x.2 := by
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
  have hval : ∀ᵐ x : DPlanar ∂volume, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      g s (shift1D s x) = f s (shift1D s x) := by
    let E (p : ℝ × DPlanar) := g p.1 (shift1D p.1 p.2) = f p.1 (shift1D p.1 p.2)
    have hEm : MeasurableSet {p | E p} :=
      measurableSet_eq_fun (hgm.comp (measurable_fst.prodMk d_shift_meas))
        (hf.meas.comp (measurable_fst.prodMk d_shift_meas))
    apply d_ae_flip (μ := volume.restrict (Ioc 0 t)) (ν := volume) E hEm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (d_shift_mp s).quasiMeasurePreserving.ae (hge s ⟨hs.1.le, hs.2⟩)
  have hQclip_cont : Continuous (fun z : ℝ × DPlanar =>
      Q (fun w => P z.1 (z.2.1, w)) z.2.2) := by
    have heq : (fun z : ℝ × DPlanar => Q (fun w => P z.1 (z.2.1, w)) z.2.2) =
        fun z => d_evol_pair (d_evol_clip B b F) (d_evol_clip B b F) (0, z) := by
      funext z
      have hat : d_evol_at (d_evol_clip B b F) (0, z) = fun w => P z.1 (z.2.1, w) := rfl
      simp only [d_evol_pair, hat]
      rfl
    rw [heq]
    exact (d_evol_pair_cont hw.pos hPclip hPclip).comp
      (continuous_const.prodMk continuous_id)
  have hchar : ∀ᵐ x : DPlanar ∂volume,
      |d_evol_main T B b (f 0) F (0, t, shift1D t x) - f t (shift1D t x)| ≤
        C / 2 * W t x.2 := by
    filter_upwards [hf.mild_eq, halong, hval] with x hx hxcol hxval
    have hPint : IntervalIntegrable
        (fun s => Q (fun w => P s ((shift1D s x).1, w)) x.2) volume 0 t := by
      have hpath : Continuous (fun s : ℝ => (s, shift1D s x)) :=
        continuous_id.prodMk
          (d_evol_shift_cont.comp (continuous_id.prodMk continuous_const))
      exact (hQclip_cont.comp hpath).intervalIntegrable _ _
    have hRint : IntervalIntegrable
        (fun s => Q (fun w => f s ((shift1D s x).1, w)) x.2) volume 0 t :=
      (hx t ht.1).1
    have hmain_eq : d_evol_main T B b (f 0) F (0, t, shift1D t x) =
        f 0 x + ∫ s in (0 : ℝ)..t, Q (fun w => P s ((shift1D s x).1, w)) x.2 := by
      simp only [d_evol_main, d_evol_time_eq ht, d_evol_shift_cancel, d_evol_shift_sub]
      rfl
    rw [hmain_eq, (hx t ht.1).2, add_sub_add_left_eq_sub]
    refine d_evol_integral_bound hw hC ht x.2 _ _ hPint hRint ?_
    filter_upwards [hxcol, hxval] with s hcol hv
    have hQeq : Q (fun w => f s ((shift1D s x).1, w)) x.2 =
        Q (fun w => g s ((shift1D s x).1, w)) x.2 := by
      unfold Q
      have hnu : nu (fun w => g s ((shift1D s x).1, w)) x.2 =
          nu (fun w => f s ((shift1D s x).1, w)) x.2 := hcol.1
      have hqp : Qplus (fun w => g s ((shift1D s x).1, w))
            (fun w => g s ((shift1D s x).1, w)) x.2 =
          Qplus (fun w => f s ((shift1D s x).1, w))
            (fun w => f s ((shift1D s x).1, w)) x.2 := hcol.2
      have hpt : g s ((shift1D s x).1, x.2) = f s ((shift1D s x).1, x.2) := hv
      dsimp only
      rw [hnu, hqp, hpt]
    rw [hQeq]
    refine d_evol_Q_difference hw hB s hC
      (hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun w => d_evol_clip_abs hB F (0, s, (shift1D s x).1, w))
      (fun w => hgb s ((shift1D s x).1, w))
      (fun w => hPg s ((shift1D s x).1, w)) x.2
  filter_upwards [(d_shift_mp (-t)).quasiMeasurePreserving.ae hchar] with x hx
  have heq : shift1D t (shift1D (-t) x) = x := by
    change (x.1 + (((-t) * x.2 0 : ℝ) : Torus1) +
      ((t * x.2 0 : ℝ) : Torus1), x.2) = x
    rw [add_assoc, ← AddCircle.coe_add, neg_mul, neg_add_cancel]
    simp
  have hv2 : (shift1D (-t) x).2 = x.2 := rfl
  simpa only [heq, hv2] using hx

set_option maxHeartbeats 2400000 in
private lemma d_evol_duhamel_estimates
    (T B b L d : ℝ) (hT : 0 ≤ T) (hB : 0 < B) (hb : 0 < b)
    (hL : 0 < L) (hd : 0 < d)
    (f : DPath) (hf : IsMildPlanarSol 12 f)
    (D : DPlanar → ℝ) (hc : Continuous (f 0)) (hDc : Continuous D)
    (hD : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => f 0 (x + (r : Torus1), v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : DPlanar ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) :
    ∃ W : ℝ → Vec3 → ℝ,
      (∀ t v, Real.exp (-b * ‖v‖ ^ 2) ≤ W t v) ∧
      (∃ J : ℝ, 0 < J ∧ ∀ t v, W t v ≤ J) ∧
      DPicard W (d_evol_main T B b (f 0)) ∧
      (∀ F, DControlled W F →
        ∀ C : ℝ, 0 ≤ C →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
          |F (0, t, x) - f t x| ≤ C * W t x.2) →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : DPlanar ∂volume,
          |d_evol_main T B b (f 0) F (0, t, x) - f t x| ≤
            C / 2 * W t x.2) ∧
      ∀ g : DPath, Continuous (Function.uncurry g) →
        (∀ t x, 0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2)) →
        DPicard W (d_evol_linear T (f 0) D g) ∧
        (∀ x : DPlanar, ∀ t ∈ Icc (0 : ℝ) T,
          IntervalIntegrable
            (fun s => Q (fun w => g s ((shift1D s x).1, w)) x.2) volume 0 t) ∧
        (∀ r : ℝ, r ≠ 0 → ∀ t x,
          d_evol_slope
            (fun s y => d_evol_main T B b (f 0)
              (fun z => g z.2.1 z.2.2) (0, s, y)) r t x =
          d_evol_linear T (f 0) D g
            (fun z => d_evol_slope g r z.2.1 z.2.2) (r, t, x)) := by
  obtain ⟨m, W, hw⟩ := d_evol_window T B b d hT hB hb hd
  have h0 (x : DPlanar) :
      |f 0 x| ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
    have hc' : Continuous (fun y : DPlanar =>
        B * Real.exp (-b * ‖y.2‖ ^ 2)) := by fun_prop
    have he : (fun y : DPlanar =>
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
  refine ⟨d_evol_linear_picard hw hT hB hL hd (f 0) D hDc hD hDb g hg hgb,
    ?_, d_evol_quotient_identity hw.pos hB hw.base (f 0) D g hg hgb⟩
  intro x t ht
  have hQ := d_evol_collision_cont hw.pos hB hw.base g hg hgb
  have hpath : Continuous (fun s : ℝ => (s, shift1D s x)) :=
    continuous_id.prodMk
      (d_evol_shift_cont.comp (continuous_id.prodMk continuous_const))
  exact (hQ.comp hpath).intervalIntegrable _ _

set_option maxHeartbeats 2400000 in
private lemma d_classical_evolution
    (hZ4 : ZhuGainLossZ4)
    (B b L d : ℝ) (hB : 0 < B) (hb : 0 < b)
    (hL : 0 < L) (hd : 0 < d)
    (f : DPath) (hf : IsMildPlanarSol 12 f)
    (D : DPlanar → ℝ) (hc : Continuous (f 0)) (hDc : Continuous D)
    (hD : ∀ x : Torus1, ∀ v : Vec3,
      HasDerivAt (fun r : ℝ => f 0 (x + (r : Torus1), v)) (D (x, v)) 0)
    (hDb : ∀ x, |D x| ≤ L * Real.exp (-d * ‖x.2‖ ^ 2))
    (hgauss : ∀ t ≥ 0, ∀ᵐ x : DPlanar ∂volume,
      f t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2))
    (T : ℕ) :
    ∃ g dg : DPath,
      Continuous (Function.uncurry g) ∧
      Continuous (Function.uncurry dg) ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        g t =ᵐ[volume] f t ∧
        (∀ x : Torus1, ∀ v : Vec3,
          HasDerivAt (fun r : ℝ => g t (x + (r : Torus1), v)) (dg t (x, v)) 0) ∧
        ∀ xv : DPlanar,
          IntervalIntegrable
            (fun s => Q (fun w => g s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
          g t (shift1D t xv) = g 0 xv +
            ∫ s in (0 : ℝ)..t, Q (fun w => g s ((shift1D s xv).1, w)) xv.2 := by
  have hT : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  let M := d_evol_main (T : ℝ) B b (f 0)
  obtain ⟨W, hw, hwb, hM, hstep, hlin⟩ :=
    d_evol_duhamel_estimates (T : ℝ) B b L d hT hB hb hL hd
      f hf D hc hDc hD hDb hgauss
  have hwp (t : ℝ) (v : Vec3) : 0 < W t v :=
    (Real.exp_pos _).trans_le (hw t v)
  obtain ⟨F, hF, hfix⟩ := d_picard_fixed W M hwp hwb hM
  let g : DPath := fun t x => F (0, t, x)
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
  have hgb (t : ℝ) (x : DPlanar) :
      0 ≤ g t x ∧ g t x ≤ B * Real.exp (-b * ‖x.2‖ ^ 2) := by
    let s := d_evol_time T t
    have hs : s ∈ Icc (0 : ℝ) (T : ℝ) :=
      d_evol_time_mem _ _ hT
    have h₁ : (fun y => max (g s y) 0) = g s := by
      apply d_continuous_eq ((hslice s).max continuous_const) (hslice s)
      filter_upwards [hae s hs] with y hy
      rw [hy, max_eq_left (hf.nonneg s hs.1 y)]
    have h₂ : (fun y : DPlanar =>
        min (g s y) (B * Real.exp (-b * ‖y.2‖ ^ 2))) = g s := by
      have hbound : Continuous (fun y : DPlanar =>
          B * Real.exp (-b * ‖y.2‖ ^ 2)) := by fun_prop
      apply d_continuous_eq ((hslice s).min hbound) (hslice s)
      filter_upwards [hae s hs, hgauss s hs.1] with y hy hy'
      rw [hy]
      exact min_eq_left hy'
    rw [hclamp t]
    exact ⟨max_eq_left_iff.mp (congrFun h₁ x),
      min_eq_left_iff.mp (congrFun h₂ x)⟩
  let G : DField := fun z => g z.2.1 z.2.2
  have hclip (s : ℝ) (x : DPlanar) :
      d_evol_clip B b F (0, s, x) = g s x := by
    change max 0 (min (g s x) (B * Real.exp (-b * ‖x.2‖ ^ 2))) = g s x
    rw [min_eq_left (hgb s x).2, max_eq_right (hgb s x).1]
  have hclipG (s : ℝ) (x : DPlanar) :
      d_evol_clip B b G (0, s, x) = g s x := by
    change max 0 (min (g s x) (B * Real.exp (-b * ‖x.2‖ ^ 2))) = g s x
    rw [min_eq_left (hgb s x).2, max_eq_right (hgb s x).1]
  have hmain (t : ℝ) (x : DPlanar) :
      g t x = f 0 (shift1D (-(d_evol_time T t)) x) +
        ∫ s in (0 : ℝ)..d_evol_time T t,
          Q (fun w => g s ((shift1D (s - d_evol_time T t) x).1, w)) x.2 := by
    have h := congrFun hfix (0, t, x)
    simp only [M, d_evol_main, hclip] at h
    exact h
  have hmainG :
      (fun t x => d_evol_main (T : ℝ) B b (f 0) G (0, t, x)) = g := by
    funext t x
    simp only [d_evol_main, hclipG]
    exact (hmain t x).symm
  obtain ⟨hN, hInt, hquot⟩ := hlin g hgc hgb
  have hquot' (r : ℝ) (hr : r ≠ 0) (t : ℝ) (x : DPlanar) :
      d_evol_slope g r t x =
        d_evol_linear (T : ℝ) (f 0) D g
          (fun z => d_evol_slope g r z.2.1 z.2.2) (r, t, x) := by
    have h := hquot r hr t x
    change d_evol_slope
      (fun s y => d_evol_main (T : ℝ) B b (f 0) G (0, s, y)) r t x = _ at h
    rw [hmainG] at h
    exact h
  obtain ⟨dg, hdgc, hder⟩ := d_evol_derivative hN hwp hwb g
    (fun r _ => d_evol_slope_control hB hw g hgc hgb r) hquot'
  refine ⟨g, dg, hgc, hdgc, ?_⟩
  intro t ht
  refine ⟨hae t ht, hder t, ?_⟩
  intro x
  refine ⟨hInt x t ht, ?_⟩
  have h := hmain t (shift1D t x)
  rw [d_evol_time_eq ht, d_evol_shift_cancel] at h
  simp_rw [d_evol_shift_sub] at h
  rw [hzero]
  exact h

private lemma d_planar_regular_on
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (α K0 β0 K β : ℝ) (u : Vec3) (temp : ℝ)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (hK : 0 < K) (hβ : 0 < β) (htemp : 0 < temp)
    (n0 dn0 : DPlanar → ℝ)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hn0_cont : Continuous n0) (hdn0_cont : Continuous dn0)
    (hderiv0 : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3, ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
        -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbd0 : ∀ xv, n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2))
    (f : DPath) (hsol : IsMildPlanarSol 12 f)
    (hf0 : f 0 = fun xv => Real.pi * α * n0 xv)
    (hgauss : ∀ t ≥ 0, ∀ᵐ xv : DPlanar ∂volume,
      f t xv ≤ (Real.pi * α * K) * Real.exp (-β * ‖xv.2‖ ^ 2))
    (T : ℕ) :
    ∃ g dg : DPath,
      Continuous (Function.uncurry g) ∧
      Continuous (Function.uncurry dg) ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
        g t =ᵐ[volume] f t ∧
        (∀ x : Torus1, ∀ v : Vec3,
          HasDerivAt (fun r : ℝ => g t (x + (r : Torus1), v)) (dg t (x, v)) 0) ∧
        ∀ xv : DPlanar,
          IntervalIntegrable
            (fun s => Q (fun w => g s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
          g t (shift1D t xv) = g 0 xv +
            ∫ s in (0 : ℝ)..t, Q (fun w => g s ((shift1D s xv).1, w)) xv.2 := by
  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  let D : DPlanar → ℝ := fun x => a * dn0 x
  have hfc : Continuous (f 0) := by
    rw [hf0]
    exact continuous_const.mul hn0_cont
  have hDc : Continuous D := continuous_const.mul hdn0_cont
  have hclass := d_weak_classical n0 dn0 hn0_cont hdn0_cont hderiv0
  have hD (x : Torus1) (v : Vec3) :
      HasDerivAt (fun r : ℝ => f 0 (x + (r : Torus1), v)) (D (x, v)) 0 := by
    rw [hf0]
    exact (hclass x v).const_mul a
  have hDb (x : DPlanar) :
      |D x| ≤ a * K0 * Real.exp (-β0 * ‖x.2‖ ^ 2) := by
    unfold D
    rw [abs_mul, abs_of_pos ha, mul_assoc a K0]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (hdat.nonneg x)).trans (hbd0 x)) ha.le
  exact d_classical_evolution hZ4 (a * K) β (a * K0) β0
    (mul_pos ha hK) hβ (mul_pos ha hK0) hβ0
    f hsol D hfc hDc hD hDb hgauss T

set_option maxHeartbeats 1600000 in
private lemma d_planar_regular
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (α K0 β0 K β : ℝ) (u : Vec3) (temp : ℝ)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (hK : 0 < K) (hβ : 0 < β) (htemp : 0 < temp)
    (n0 dn0 : Torus1 × Vec3 → ℝ)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hn0_cont : Continuous n0) (hdn0_cont : Continuous dn0)
    (hderiv0 : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3, ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
        -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbd0 : ∀ xv, n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2))
    (f : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol 12 f)
    (hf0 : f 0 = fun xv => Real.pi * α * n0 xv)
    (hgauss : ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      f t xv ≤ (Real.pi * α * K) * Real.exp (-β * ‖xv.2‖ ^ 2)) :
    ∃ g dg : ℝ → Torus1 × Vec3 → ℝ,
      Continuous (Function.uncurry g) ∧
      Continuous (Function.uncurry dg) ∧
      (∀ t ≥ 0, ∀ x : Torus1, ∀ v : Vec3,
        HasDerivAt (fun r : ℝ => g t (x + (r : Torus1), v)) (dg t (x, v)) 0) ∧
      g 0 = f 0 ∧
      (∀ t ≥ 0, ∀ xv, 0 ≤ g t xv ∧
        g t xv ≤ (Real.pi * α * K) * Real.exp (-β * ‖xv.2‖ ^ 2)) ∧
      (∀ t ≥ 0, liftPlanar (g t) =ᵐ[volume] liftPlanar (f t)) ∧
      (∀ xv : Torus1 × Vec3, ∀ t ≥ 0,
        IntervalIntegrable
          (fun s => Q (fun w => g s ((shift1D s xv).1, w)) xv.2) volume 0 t ∧
        g t (shift1D t xv) = g 0 xv +
          ∫ s in (0 : ℝ)..t, Q (fun w => g s ((shift1D s xv).1, w)) xv.2) := by
  classical
  choose G D hwin using
    d_planar_regular_on hZ2 hZ4 hZ5 hZ6 α K0 β0 K β u temp
      hα hK0 hβ0 hK hβ htemp n0 dn0 hdat hn0_cont hdn0_cont
      hderiv0 hbd0 f hsol hf0 hgauss
  choose idx hidx using (fun t : ℝ => exists_nat_gt t)
  let g : DPath := fun t => G (idx (max t 0)) (max t 0)
  let dg : DPath := fun t => D (idx (max t 0)) (max t 0)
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
    rw [hf0]
    exact continuous_const.mul hn0_cont
  refine ⟨g, dg, hg, hdg, ?_, hg0, ?_, ?_, ?_⟩
  · intro t ht x v
    obtain ⟨h₁, h₂⟩ := he t ht (idx t) (hidx t).le
    rw [h₁, h₂]
    exact ((hwin (idx t)).2.2 t ⟨ht, (hidx t).le⟩).2.1 x v
  · intro t ht
    let B : DPlanar → ℝ :=
      fun x => (Real.pi * α * K) * Real.exp (-β * ‖x.2‖ ^ 2)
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
    exact d_proj_mp.quasiMeasurePreserving.ae (hae t ht)
  · intro xv t ht
    let k := idx t
    have hk : t ≤ (k : ℝ) := (hidx t).le
    obtain ⟨hi, hc⟩ := ((hwin k).2.2 t ⟨ht, hk⟩).2.2 xv
    let L (p : DPath) (s : ℝ) :=
      Q (fun w => p s ((shift1D s xv).1, w)) xv.2
    have hL : L g =ᵐ[volume.restrict (Ioc 0 t)] L (G k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      unfold L
      rw [(he s hs.1.le k (hs.2.trans hk)).1]
    refine ⟨⟨Integrable.congr hi.1 hL.symm, ?_⟩, ?_⟩
    · simp [Ioc_eq_empty_of_le ht]
    · change g t (shift1D t xv) = g 0 xv + ∫ s in (0 : ℝ)..t, L g s
      change G k t (shift1D t xv) = G k 0 xv + ∫ s in (0 : ℝ)..t, L (G k) s at hc
      rw [(he t ht k hk).1, (he 0 le_rfl k (Nat.cast_nonneg k)).1,
        intervalIntegral.integral_of_le ht, integral_congr_ae hL]
      rw [intervalIntegral.integral_of_le ht] at hc
      exact hc

private lemma d_orthoDir_add_pi (e : Sphere2) (θ : ℝ) :
    orthoDir e (θ + Real.pi) = -orthoDir e θ := by
  unfold orthoDir
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, ← neg_add]

private lemma d_orthoDir_add_two_pi (e : Sphere2) (θ : ℝ) :
    orthoDir e (θ + 2 * Real.pi) = orthoDir e θ := by
  unfold orthoDir
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma d_lintegral_shift_pi (H : ℝ → ℝ≥0∞)
    (hper : ∀ θ, H (θ + 2 * Real.pi) = H θ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), H (θ + Real.pi)) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), H θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit : Ioc (0 : ℝ) (2 * Real.pi) =
      Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have h1 : (∫⁻ θ in Ioc (0 : ℝ) Real.pi, H (θ + Real.pi)) =
      ∫⁻ θ in Ioc Real.pi (2 * Real.pi), H θ := by
    have himg : (fun θ : ℝ => θ + Real.pi) '' Ioc (0 : ℝ) Real.pi =
        Ioc Real.pi (2 * Real.pi) := by
      ext x; simp only [mem_image, mem_Ioc]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨h1, h2⟩; exact ⟨x - Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (fun x _ => ((hasDerivAt_id' x).add_const Real.pi).hasDerivWithinAt)
      (add_left_injective Real.pi).injOn]
    simp
  have h2 : (∫⁻ θ in Ioc Real.pi (2 * Real.pi), H (θ + Real.pi)) =
      ∫⁻ θ in Ioc (0 : ℝ) Real.pi, H θ := by
    have himg : (fun θ : ℝ => θ - Real.pi) '' Ioc Real.pi (2 * Real.pi) =
        Ioc (0 : ℝ) Real.pi := by
      ext x; simp only [mem_image, mem_Ioc]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨h1, h2⟩; exact ⟨x + Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (fun x _ => ((hasDerivAt_id' x).sub_const Real.pi).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith)]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    have heq : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
    rw [heq, hper]
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj,
    lintegral_union measurableSet_Ioc hdisj, h1, h2, add_comm]

set_option maxHeartbeats 1600000 in
private lemma d_sphere_omega_to_sigma (v w : Vec3)
    (F : Vec3 × Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : Sphere2,
      ENNReal.ofReal (max 0 (inner ℝ (v - w) ω.1)) *
        F (v - (inner ℝ (v - w) ω.1) • ω.1, w + (inner ℝ (v - w) ω.1) • ω.1) ∂sphereArea) =
    ENNReal.ofReal (Real.pi * ‖v - w‖) *
      ∫⁻ σ : Sphere2, F (vPost v w σ.1, wPost v w σ.1) ∂sphereProb := by
  by_cases hr : v - w = 0
  · simp [hr]
  have hnorm_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hr
  let r := v - w
  let e : Sphere2 := ⟨‖r‖⁻¹ • r, by
    simp only [Sphere2, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'⟩
  have he_norm : ‖e.1‖ = 1 := by simp [Sphere2]
  have hr_eq : r = ‖r‖ • e.1 := by
    change r = ‖r‖ • (‖r‖⁻¹ • r)
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  let H1 : Vec3 → ℝ≥0∞ := fun η =>
    ENNReal.ofReal (max 0 (inner ℝ r η)) *
      F (v - (inner ℝ r η) • η, w + (inner ℝ r η) • η)
  have hH1 : Measurable H1 := by
    unfold H1
    have hdot_m : Measurable (fun η : Vec3 => inner ℝ r η) :=
      ((continuous_const : Continuous fun _ : Vec3 => r).inner continuous_id).measurable
    refine Measurable.mul ?_ (hF.comp ?_)
    · exact (measurable_const.max hdot_m).ennreal_ofReal
    · exact (measurable_const.sub (hdot_m.smul measurable_id)).prodMk
        (measurable_const.add (hdot_m.smul measurable_id))
  let H2 : Vec3 → ℝ≥0∞ := fun σ => F (vPost v w σ, wPost v w σ)
  have hH2 : Measurable H2 := by
    unfold H2 vPost wPost
    exact hF.comp (by fun_prop)
  have hprob : (∫⁻ σ : Sphere2, H2 σ.1 ∂sphereProb) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ * ∫⁻ σ : Sphere2, H2 σ.1 ∂sphereArea := by
    unfold sphereProb
    rw [sphereArea_univ_eq, lintegral_smul_measure]
    rfl
  change (∫⁻ ω : Sphere2, H1 ω.1 ∂sphereArea) =
    ENNReal.ofReal (Real.pi * ‖r‖) * ∫⁻ σ : Sphere2, H2 σ.1 ∂sphereProb
  rw [sphereArea_around e H1 hH1, hprob, sphereArea_around e H2 hH2]
  have hdot : ∀ u θ : ℝ,
      inner ℝ r (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) = ‖r‖ * u := by
    intro u θ
    conv_lhs => rw [hr_eq]
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (orthoDir e θ) e.1, orthoDir_inner_eq_zero,
      real_inner_self_eq_norm_sq, he_norm]
    simp
  have hsplit : (∫⁻ u in Ioo (-1 : ℝ) 1,
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        H1 (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) =
      ∫⁻ u in Ioo (0 : ℝ) 1,
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          H1 (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) := by
    have hunion : Ioo (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_Ioo, mem_union, mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt u 0 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2.1
    rw [hunion, lintegral_union measurableSet_Ioo hdisj]
    have hzero : (∫⁻ u in Ioc (-1 : ℝ) 0,
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          H1 (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) = 0 := by
      have hcongr : (∫⁻ u in Ioc (-1 : ℝ) 0,
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            H1 (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) =
          ∫⁻ _u in Ioc (-1 : ℝ) 0, (0 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hle : ‖r‖ * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnorm_pos.le hu.2
        have hinner : ∀ θ, H1 (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) = 0 := fun θ => by
          simp [H1, hdot u θ, max_eq_left hle, hu.2]
        simp [hinner]
      rw [hcongr, lintegral_zero]
    rw [hzero, zero_add]
  rw [hsplit]
  have hphi_img : (fun u : ℝ => 1 - 2 * u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext z; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      constructor <;> nlinarith
    · intro ⟨hz1, hz2⟩
      refine ⟨Real.sqrt ((1 - z) / 2), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' zero_lt_one]; norm_num; linarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hphi_inj : Set.InjOn (fun u : ℝ => 1 - 2 * u ^ 2) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hsq : a ^ 2 = b ^ 2 := by linarith
    have hab' := sq_eq_sq₀ ha.1.le hb.1.le
    exact hab'.mp hsq
  have hphi_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * u) (Ioo (0 : ℝ) 1) u := fun u _ => by
    have h1 := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 2)
    convert h1.hasDerivWithinAt using 1
    simp [Nat.cast_ofNat]
    ring
  rw [← hphi_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hphi_deriv hphi_inj]
  have hcoef : ENNReal.ofReal (Real.pi * ‖r‖) * (ENNReal.ofReal (4 * Real.pi))⁻¹ =
      ENNReal.ofReal (‖r‖ / 4) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4 * Real.pi),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [← mul_assoc, hcoef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have habs : |-4 * u| = 4 * u := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hu.1]
  rw [habs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖r‖ / 4)]
  have hmul4 : ‖r‖ / 4 * (4 * u) = ‖r‖ * u := by ring
  rw [hmul4, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hshift := d_lintegral_shift_pi
    (fun θ => ENNReal.ofReal (‖r‖ * u) *
      H2 (Real.sqrt (1 - (1 - 2 * u ^ 2) ^ 2) • orthoDir e θ + (1 - 2 * u ^ 2) • e.1))
    (fun θ => by rw [d_orthoDir_add_two_pi])
  rw [← hshift]
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  have hsqrt : Real.sqrt (1 - (1 - 2 * u ^ 2) ^ 2) = 2 * u * Real.sqrt (1 - u ^ 2) := by
    have h1 : 1 - (1 - 2 * u ^ 2) ^ 2 = (2 * u) ^ 2 * (1 - u ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hu.1])]
  have hσ_eq : Real.sqrt (1 - (1 - 2 * u ^ 2) ^ 2) • orthoDir e (θ + Real.pi) +
      (1 - 2 * u ^ 2) • e.1 =
      e.1 - (2 * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) := by
    rw [hsqrt, d_orthoDir_add_pi, smul_neg, smul_add, smul_smul, smul_smul]
    module
  have hv_eq : vPost v w (e.1 - (2 * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) =
      v - (‖r‖ * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) := by
    unfold vPost
    change (1 / 2 : ℝ) • (v + w) + (‖r‖ / 2) •
        (e.1 - (2 * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) = _
    rw [smul_sub, smul_smul, smul_smul,
      show ‖r‖ / 2 * ‖r‖⁻¹ = 1 / 2 by
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hnorm_pos.ne', one_mul, one_div],
      show ‖r‖ / 2 * (2 * u) = ‖r‖ * u by ring]
    change (1 / 2 : ℝ) • (v + w) + ((1 / 2 : ℝ) • (v - w) - _) = _
    module
  have hw_eq : wPost v w (e.1 - (2 * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) =
      w + (‖r‖ * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1) := by
    unfold wPost
    change (1 / 2 : ℝ) • (v + w) - (‖r‖ / 2) •
        (e.1 - (2 * u) • (Real.sqrt (1 - u ^ 2) • orthoDir e θ + u • e.1)) = _
    rw [smul_sub, smul_smul, smul_smul,
      show ‖r‖ / 2 * ‖r‖⁻¹ = 1 / 2 by
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hnorm_pos.ne', one_mul, one_div],
      show ‖r‖ / 2 * (2 * u) = ‖r‖ * u by ring]
    change (1 / 2 : ℝ) • (v + w) - ((1 / 2 : ℝ) • (v - w) - _) = _
    module
  simp only [H1, H2, hdot u θ, hσ_eq, hv_eq, hw_eq]
  rw [max_eq_right (mul_nonneg (norm_nonneg r) hu.1.le)]

private lemma d_first_gauss_int_early {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Vec3 => (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)) volume := by
  have hb2 : 0 < b / 2 := by positivity
  let C := 2 + 2 / b
  have hC : 0 < C := by unfold C; positivity
  let H : Vec3 → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (‖w‖ * Real.exp (-(b / 2) * ‖w‖ ^ 2))
  have hH : Measurable H := by unfold H; fun_prop
  have hrad2 : Integrable (fun r : ℝ => r ^ 2 * Real.exp (-(b / 2) * r ^ 2)) := by
    simpa [Real.rpow_two, sq_abs, Real.norm_eq_abs] using
      (integrable_rpow_mul_exp_neg_mul_sq hb2 (s := (2 : ℝ)) (by norm_num))
  have hfin_rad : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2 * Real.exp (-(b / 2) * r ^ 2))) < ⊤ := by
    have h := hrad2.integrableOn (s := Ioi 0) |>.2
    rw [hasFiniteIntegral_iff_norm] at h
    refine lt_of_le_of_lt ?_ h
    refine setLIntegral_mono_ae (by fun_prop) ?_
    filter_upwards with r _
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hlint : (∫⁻ w : Vec3, ENNReal.ofReal (Real.exp (-(b / 2) * ‖w‖ ^ 2))) < ⊤ := by
    have hrad_eq := lintegral_div_norm_eq_sphere_radial 0 H hH
    have heq : (∫⁻ w : Vec3, ENNReal.ofReal (Real.exp (-(b / 2) * ‖w‖ ^ 2))) =
        ∫⁻ w : Vec3, H w / ENNReal.ofReal ‖0 - w‖ := by
      refine lintegral_congr_ae ?_
      have hne : ∀ᵐ w : Vec3 ∂volume, w ≠ 0 :=
        compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hne] with w hw
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      simp only [H, zero_sub, norm_neg, ENNReal.ofReal_mul hpos.le]
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [heq, hrad_eq]
    have hinner : ∀ ω : Sphere2,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * H (0 + r • ω.1)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-(b / 2) * r ^ 2)) := by
      intro ω
      have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 ≤ r := le_of_lt hr
      have hnorm : ‖(0 : Vec3) + r • ω.1‖ = r := by
        rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, hω, mul_one]
      simp only [H, hnorm, ← ENNReal.ofReal_mul hr0]
      congr 1; ring
    simp_rw [hinner, lintegral_const, sphereArea_univ_eq]
    exact ENNReal.mul_lt_top hfin_rad ENNReal.ofReal_lt_top
  have hgauss : Integrable (fun w : Vec3 => Real.exp (-(b / 2) * ‖w‖ ^ 2)) volume := by
    refine ⟨(by fun_prop : Measurable fun w : Vec3 => Real.exp (-(b / 2) * ‖w‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ hlint
    refine lintegral_mono fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  refine (hgauss.const_mul C).mono'
    (by fun_prop : Measurable fun w : Vec3 => (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : 1 + (b / 2) * ‖w‖ ^ 2 ≤ Real.exp ((b / 2) * ‖w‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * ‖w‖ ^ 2)]
  have hpoly : 1 + ‖w‖ ≤ C * Real.exp ((b / 2) * ‖w‖ ^ 2) := by
    have h1 : 1 + ‖w‖ ≤ 2 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
    have h2 : 2 + ‖w‖ ^ 2 ≤ C * (1 + (b / 2) * ‖w‖ ^ 2) := by
      have hC_eq : C * (1 + (b / 2) * ‖w‖ ^ 2) =
          (2 + ‖w‖ ^ 2) + (2 / b + b * ‖w‖ ^ 2) := by
        unfold C; field_simp; ring
      have hrem : 0 ≤ 2 / b + b * ‖w‖ ^ 2 := by positivity
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hexp hC.le))
  calc (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)
      ≤ C * Real.exp ((b / 2) * ‖w‖ ^ 2) * Real.exp (-b * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = C * Real.exp (-(b / 2) * ‖w‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1600000 in
private lemma d_QDHM_eq_pi_mul_Q {B β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    (g : Vec3 → ℝ) (hgm : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hgb : ∀ w, g w ≤ B * Real.exp (-β * ‖w‖ ^ 2)) (v : Vec3) :
    QDHM g v = Real.pi * Q g v := by
  have hinner_eq : ∀ w : Vec3,
      (∫ ω : Sphere2,
        max 0 (inner ℝ (v - w) ω.1) *
          (g (v - (inner ℝ (v - w) ω.1) • ω.1) * g (w + (inner ℝ (v - w) ω.1) • ω.1) -
            g v * g w) ∂sphereArea) =
      Real.pi * ((∫ σ : Sphere2,
        ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) -
        ‖v - w‖ * (g v * g w)) := by
    intro w
    have hM_fin : sphereArea Set.univ < ⊤ := by
      rw [sphereArea_univ_eq]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure sphereArea := ⟨hM_fin⟩
    let G1 : Sphere2 → ℝ := fun ω =>
      max 0 (inner ℝ (v - w) ω.1) *
        (g (v - (inner ℝ (v - w) ω.1) • ω.1) * g (w + (inner ℝ (v - w) ω.1) • ω.1))
    let G2 : Sphere2 → ℝ := fun ω =>
      max 0 (inner ℝ (v - w) ω.1) * (g v * g w)
    have hbd_g : ∀ u : Vec3, g u ≤ B := fun u =>
      (hgb u).trans (mul_le_of_le_one_right hB.le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u‖])))
    have hdot_le : ∀ ω : Sphere2, max 0 (inner ℝ (v - w) ω.1) ≤ ‖v - w‖ := fun ω => by
      have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
      exact max_le (norm_nonneg _)
        ((real_inner_le_norm (v - w) ω.1).trans (by rw [hω, mul_one]))
    have hG1_int : Integrable G1 sphereArea := by
      refine (integrable_const (‖v - w‖ * (B * B))).mono' ?_ (ae_of_all _ fun ω => ?_)
      · unfold G1
        exact (((continuous_const.max (continuous_const.inner continuous_subtype_val)).measurable).mul
          ((hgm.comp (by fun_prop)).mul (hgm.comp (by fun_prop)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_left _ _) (mul_nonneg (hgn _) (hgn _)))]
        exact mul_le_mul (hdot_le ω)
          (mul_le_mul (hbd_g _) (hbd_g _) (hgn _) hB.le)
          (mul_nonneg (hgn _) (hgn _)) (norm_nonneg _)
    have hG2_int : Integrable G2 sphereArea := by
      refine (integrable_const (‖v - w‖ * (B * B))).mono' ?_ (ae_of_all _ fun ω => ?_)
      · unfold G2
        exact (((continuous_const.max (continuous_const.inner continuous_subtype_val)).measurable).mul
          measurable_const).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_left _ _) (mul_nonneg (hgn _) (hgn _)))]
        exact mul_le_mul (hdot_le ω)
          (mul_le_mul (hbd_g _) (hbd_g _) (hgn _) hB.le)
          (mul_nonneg (hgn _) (hgn _)) (norm_nonneg _)
    have hsub_eq : (fun ω : Sphere2 =>
        max 0 (inner ℝ (v - w) ω.1) *
          (g (v - (inner ℝ (v - w) ω.1) • ω.1) * g (w + (inner ℝ (v - w) ω.1) • ω.1) -
            g v * g w)) = fun ω => G1 ω - G2 ω := by
      funext ω; simp only [G1, G2]; ring
    rw [hsub_eq, integral_sub hG1_int hG2_int]
    have hI1 : (∫ ω : Sphere2, G1 ω ∂sphereArea) =
        Real.pi * ∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
          mul_nonneg (le_max_left _ _) (mul_nonneg (hgn _) (hgn _))) hG1_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _)))
          (((continuous_const.measurable.mul ((hgm.comp (by unfold vPost; fun_prop)).mul
            (hgm.comp (by unfold wPost; fun_prop))))).aestronglyMeasurable)]
      have h1 : (∫⁻ ω : Sphere2, ENNReal.ofReal (G1 ω) ∂sphereArea) =
          ∫⁻ ω : Sphere2, ENNReal.ofReal (max 0 (inner ℝ (v - w) ω.1)) *
            ENNReal.ofReal (g (v - (inner ℝ (v - w) ω.1) • ω.1) *
              g (w + (inner ℝ (v - w) ω.1) • ω.1)) ∂sphereArea := by
        refine lintegral_congr fun ω => ENNReal.ofReal_mul (le_max_left _ _)
      rw [h1, d_sphere_omega_to_sigma v w (fun p => ENNReal.ofReal (g p.1 * g p.2))
        (((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).ennreal_ofReal)]
      rw [ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h2 : (∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) =
          ∫⁻ σ : Sphere2, ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb := by
        refine lintegral_congr fun σ => (ENNReal.ofReal_mul (norm_nonneg _)).symm
      rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
    have hI2 : (∫ ω : Sphere2, G2 ω ∂sphereArea) =
        Real.pi * (‖v - w‖ * (g v * g w)) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
          mul_nonneg (le_max_left _ _) (mul_nonneg (hgn _) (hgn _))) hG2_int.aestronglyMeasurable]
      have h1 : (∫⁻ ω : Sphere2, ENNReal.ofReal (G2 ω) ∂sphereArea) =
          ∫⁻ ω : Sphere2, ENNReal.ofReal (max 0 (inner ℝ (v - w) ω.1)) *
            ENNReal.ofReal (g v * g w) ∂sphereArea := by
        refine lintegral_congr fun ω => ENNReal.ofReal_mul (le_max_left _ _)
      rw [h1, d_sphere_omega_to_sigma v w (fun _ => ENNReal.ofReal (g v * g w)) measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (mul_nonneg (hgn v) (hgn w)), mul_assoc]
    rw [hI1, hI2, mul_sub]
  unfold QDHM Q Qplus nu
  simp_rw [hinner_eq]
  rw [integral_const_mul]
  congr 1
  have hloss_int : Integrable (fun w : Vec3 => ‖v - w‖ * (g v * g w)) volume := by
    have hdom : Integrable (fun w : Vec3 => (B * B * ang v) * ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2))) volume :=
      (d_first_gauss_int_early hβ).const_mul (B * B * ang v)
    refine hdom.mono' ((continuous_const.sub continuous_id).norm.measurable.mul
      (measurable_const.mul hgm)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _)))]
    have hdist : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
      have hm := mul_le_mul_of_nonneg_right (one_le_ang v) (norm_nonneg w)
      linarith [norm_sub_le v w, norm_le_ang v]
    have hgv : g v ≤ B := (hgb v).trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])))
    calc ‖v - w‖ * (g v * g w)
        ≤ (ang v * (1 + ‖w‖)) * (B * (B * Real.exp (-β * ‖w‖ ^ 2))) :=
          mul_le_mul hdist (mul_le_mul hgv (hgb w) (hgn w) hB.le)
            (mul_nonneg (hgn v) (hgn w)) (mul_nonneg (ang_pos v).le (by positivity))
      _ = (B * B * ang v) * ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2)) := by ring
  have hgain_int : Integrable (fun w : Vec3 =>
      ∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) volume := by
    have hdom : Integrable (fun w : Vec3 =>
        (B * B * ang v * Real.exp (-β * ‖v‖ ^ 2)) * ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2))) volume :=
      (d_first_gauss_int_early hβ).const_mul _
    have hv_m : Measurable (fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1) := by
      unfold vPost; fun_prop
    have hw_m : Measurable (fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1) := by
      unfold wPost; fun_prop
    have hm : Measurable (fun w : Vec3 =>
        ∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) :=
      ((((continuous_const.sub continuous_fst).norm.measurable).mul
          ((hgm.comp hv_m).mul (hgm.comp hw_m))).stronglyMeasurable.integral_prod_right'
        (ν := sphereProb)).measurable
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have hnonneg : 0 ≤ ∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb :=
      integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hdist : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
      have hm' := mul_le_mul_of_nonneg_right (one_le_ang v) (norm_nonneg w)
      linarith [norm_sub_le v w, norm_le_ang v]
    have hpt : ∀ σ : Sphere2,
        ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ≤
          (B * B * ang v * Real.exp (-β * ‖v‖ ^ 2)) * ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2)) := fun σ => by
      have he : Real.exp (-β * ‖vPost v w σ.1‖ ^ 2) * Real.exp (-β * ‖wPost v w σ.1‖ ^ 2) =
          Real.exp (-β * ‖v‖ ^ 2) * Real.exp (-β * ‖w‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, norm_sq_vPost_add_wPost v w σ]
      calc ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))
          ≤ (ang v * (1 + ‖w‖)) *
              ((B * Real.exp (-β * ‖vPost v w σ.1‖ ^ 2)) * (B * Real.exp (-β * ‖wPost v w σ.1‖ ^ 2))) :=
            mul_le_mul hdist
              (mul_le_mul (hgb _) (hgb _) (hgn _) (by positivity))
              (mul_nonneg (hgn _) (hgn _)) (mul_nonneg (ang_pos v).le (by positivity))
        _ = (B * B * ang v) * (1 + ‖w‖) *
              (Real.exp (-β * ‖vPost v w σ.1‖ ^ 2) * Real.exp (-β * ‖wPost v w σ.1‖ ^ 2)) := by ring
        _ = _ := by rw [he]; ring
    calc (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb)
        ≤ ∫ _σ : Sphere2, (B * B * ang v * Real.exp (-β * ‖v‖ ^ 2)) *
            ((1 + ‖w‖) * Real.exp (-β * ‖w‖ ^ 2)) ∂sphereProb :=
          integral_mono_of_nonneg (ae_of_all _ fun σ =>
            mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _)))
            (integrable_const _) (ae_of_all _ hpt)
      _ = _ := by simp
  rw [integral_sub hgain_int hloss_int]
  have hloss_eq : (∫ w : Vec3, ‖v - w‖ * (g v * g w)) = g v * ∫ w : Vec3, ‖v - w‖ * g w := by
    have h1 : (fun w : Vec3 => ‖v - w‖ * (g v * g w)) = fun w => g v * (‖v - w‖ * g w) := by
      funext w; ring
    rw [h1, integral_const_mul]
  rw [hloss_eq]

/-- **Lemma 7.1 (`lem:smooth`, Smooth data give continuous solutions):**
If `n₀` and `∂_{x₁} n₀` are continuous with `n₀ + |∂_{x₁} n₀| ≤ K₀ exp(-β₀ |v|²)` and
`f = π α n` is the mild planar solution with uniform Gaussian bound `K exp(-β |v|²)`, then `n`
has a continuous representative solving `(∂_t + v · ∇_x) n = α Q_DHM(n, n)` along every
characteristic (`IsSmoothDHMSol α n`) with the same Gaussian bound everywhere. -/
theorem lem_smooth
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (α K0 β0 K β : ℝ) (u : Vec3) (temp : ℝ)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0) (hK : 0 < K) (hβ : 0 < β) (htemp : 0 < temp)
    (n0 dn0 : Torus1 × Vec3 → ℝ)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hn0_cont : Continuous n0) (hdn0_cont : Continuous dn0)
    (hderiv0 : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3, ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
        -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbd0 : ∀ xv, n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2))
    (f : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol 12 f)
    (hf0 : f 0 = fun xv => Real.pi * α * n0 xv)
    (hgauss : ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      f t xv ≤ (Real.pi * α * K) * Real.exp (-β * ‖xv.2‖ ^ 2)) :
    ∃ n : ℝ → Torus3 × Vec3 → ℝ,
      IsSmoothDHMSol α n ∧
      n 0 = liftPlanar n0 ∧
      (∀ t ≥ 0, ∀ xv, n t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2)) ∧
      (∀ t ≥ 0, n t =ᵐ[volume] fun xv => (Real.pi * α)⁻¹ * liftPlanar (f t) xv) := by
  obtain ⟨g, dg, hg, hdg, hder, hg0, hgb, hgf, hchar⟩ :=
    d_planar_regular hZ2 hZ4 hZ5 hZ6 α K0 β0 K β u temp
      hα hK0 hβ0 hK hβ htemp n0 dn0 hdat hn0_cont hdn0_cont
      hderiv0 hbd0 f hsol hf0 hgauss
  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  let n : ℝ → DPhase → ℝ := fun t xv => a⁻¹ * liftPlanar (g t) xv
  let dn : ℝ → DPhase → Vec3 :=
    fun t xv => (a⁻¹ * liftPlanar (dg t) xv) • stdBasis 0
  let p : ℝ × DPhase → ℝ × Torus1 × Vec3 :=
    fun txv => (txv.1, txv.2.1 0, txv.2.2)
  have hp : Continuous p := by
    unfold p
    fun_prop
  have hn : Continuous (Function.uncurry n) := by
    change Continuous (fun txv => a⁻¹ * Function.uncurry g (p txv))
    exact continuous_const.mul (hg.comp hp)
  have hdn : Continuous (Function.uncurry dn) := by
    change Continuous (fun txv => (a⁻¹ * Function.uncurry dg (p txv)) • stdBasis 0)
    exact (continuous_const.mul (hdg.comp hp)).smul continuous_const
  have hgrad : ∀ t ≥ 0, HasSpatialGrad3D (n t) (dn t) := by
    intro t ht x v i
    by_cases hi : i = 0
    · subst i
      simpa [n, dn, liftPlanar, stdBasis_apply, smul_eq_mul] using
        (hder t ht (x 0) v).const_mul a⁻¹
    · have hi' : (0 : Fin 3) ≠ i := Ne.symm hi
      simpa [n, dn, liftPlanar, stdBasis_apply, hi, hi',
        Function.update_of_ne, smul_eq_mul] using
        (hasDerivAt_const (0 : ℝ) (a⁻¹ * g t (x 0, v)))
  have hn0 : n 0 = liftPlanar n0 := by
    funext xv
    change a⁻¹ * g 0 (xv.1 0, xv.2) = n0 (xv.1 0, xv.2)
    rw [hg0, hf0]
    exact inv_mul_cancel_left₀ ha.ne' _
  have hnonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ n t xv := by
    intro t ht xv
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hgb t ht (xv.1 0, xv.2)).1
  have hbound : ∀ t ≥ 0, ∀ xv, n t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
    intro t ht xv
    have h := (hgb t ht (xv.1 0, xv.2)).2
    change a⁻¹ * g t (xv.1 0, xv.2) ≤ _
    rw [inv_mul_le_iff₀ ha]
    simpa only [a, mul_assoc] using h
  refine ⟨n, ⟨hn, ⟨dn, hdn, hgrad⟩, hnonneg, ?_⟩, hn0, hbound, ?_⟩
  · intro xv t ht
    let y : Torus1 × Vec3 := (xv.1 0, xv.2)
    obtain ⟨hi, he⟩ := hchar y t ht
    have eq (s : ℝ) (hs : 0 ≤ s) :
        α * QDHM (fun w => n s ((shift3D s xv).1, w)) xv.2 =
          a⁻¹ * Q (fun w => g s ((shift1D s y).1, w)) y.2 := by
      have hgm : Measurable (fun w : Vec3 => n s ((shift3D s xv).1, w)) :=
        (hn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
      rw [d_QDHM_eq_pi_mul_Q hK hβ _ hgm (fun w => hnonneg s hs _) (fun w => hbound s hs _)]
      have h1 : α * (Real.pi * Q (fun w => n s ((shift3D s xv).1, w)) xv.2) =
          a * Q (fun w => a⁻¹ * g s ((shift1D s y).1, w)) y.2 := by
        change α * (Real.pi * Q (fun w => a⁻¹ * g s ((shift1D s y).1, w)) y.2) = _
        unfold a; ring
      rw [h1, d_Q_scale, mul_inv_cancel_left₀ ha.ne']
    have heq_on : Set.EqOn
        (fun s => α * QDHM (fun w => n s ((shift3D s xv).1, w)) xv.2)
        (fun s => a⁻¹ * Q (fun w => g s ((shift1D s y).1, w)) y.2) (uIoc 0 t) := by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact eq s hs.1.le
    refine ⟨(hi.const_mul a⁻¹).congr (fun s hs => (heq_on hs).symm), ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => heq_on hs)]
    change a⁻¹ * g t (shift1D t y) = a⁻¹ * g 0 y + _
    rw [he, mul_add, intervalIntegral.integral_const_mul]
  · intro t ht
    filter_upwards [hgf t ht] with xv hx
    exact congrArg (fun r : ℝ => a⁻¹ * r) hx

private lemma d_phase_sf : SigmaFinite (volume : Measure DPhase) := by
  letI : SigmaFinite (volume : Measure Torus3) := by
    change SigmaFinite (Measure.pi (fun _ : Fin 3 => (volume : Measure Torus1)))
    infer_instance
  change SigmaFinite ((volume : Measure Torus3).prod (volume : Measure Vec3))
  infer_instance

private lemma d_config_sf (s : ℕ) :
    SigmaFinite (volume : Measure (Fin s → DPhase)) := by
  letI : SigmaFinite (volume : Measure DPhase) := d_phase_sf
  change SigmaFinite (Measure.pi (fun _ : Fin s => (volume : Measure DPhase)))
  infer_instance

private lemma d_prod_integral {s : ℕ} (f : Fin s → DPhase → ℝ) :
    (∫ z : Fin s → DPhase, ∏ i, f i (z i)) =
      ∏ i, ∫ x : DPhase, f i x := by
  letI : SigmaFinite (volume : Measure DPhase) := d_phase_sf
  exact integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin s => DPhase) f

private lemma d_tensor_mass (s : ℕ) {g : DPhase → ℝ}
    (hg : (∫ x, g x) = 1) :
    (∫ z, tensorPow3D g s z) = 1 := by
  unfold tensorPow3D
  rw [d_prod_integral (fun _ : Fin s => g)]
  simp [hg]

private lemma d_int_of_mass {X : Type*} [MeasureSpace X] {g : X → ℝ}
    (hg : (∫ x, g x) = 1) : Integrable g := by
  by_contra h
  rw [integral_undef h] at hg
  exact zero_ne_one hg

private lemma d_tensor_int (s : ℕ) {g : DPhase → ℝ}
    (hg : (∫ x, g x) = 1) :
    Integrable (tensorPow3D g s) :=
  d_int_of_mass (d_tensor_mass s hg)

private lemma d_l1_triangle {X : Type*} [MeasureSpace X]
    {f g h : X → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x, |f x - h x|) ≤ (∫ x, |f x - g x|) + ∫ x, |g x - h x| := by
  have h₁ : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have h₂ : Integrable (fun x => |g x - h x|) := (hg.sub hh).abs
  have h₃ : Integrable (fun x => |f x - h x|) := (hf.sub hh).abs
  rw [← integral_add h₁ h₂]
  exact integral_mono h₃ (h₁.add h₂) (fun x => abs_sub_le _ _ _)

private lemma d_integral_mono_nonneg {X : Type*} [MeasureSpace X]
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (hle : ∀ x, f x ≤ g x) :
    (∫ x, f x) ≤ ∫ x, g x := by
  by_cases hi : Integrable f
  · exact integral_mono hi hg hle
  · rw [integral_undef hi]
    exact integral_nonneg (fun x => (hf x).trans (hle x))

/-- **Step 5 of Theorem 2.5 (`thm:D`):** Tensor-power `L¹` telescoping bound:
if `g, M ≥ 0` on `𝕋³ × ℝ³` are integrable with `∫ g = 1` and `∫ M = 1`, then
`∫ |g^{⊗ s} - M^{⊗ s}| ≤ s ∫ |g - M|`. -/
theorem l1_tensorPow_sub_le
    (s : ℕ) (g M : Torus3 × Vec3 → ℝ)
    (hg_nonneg : ∀ xv, 0 ≤ g xv) (hM_nonneg : ∀ xv, 0 ≤ M xv)
    (hg_int : Integrable g) (hM_int : Integrable M)
    (hg_mass : (∫ xv, g xv) = 1) (hM_mass : (∫ xv, M xv) = 1) :
    (∫ z : Fin s → Torus3 × Vec3, |tensorPow3D g s z - tensorPow3D M s z|) ≤
      (s : ℝ) * (∫ xv : Torus3 × Vec3, |g xv - M xv|) := by
  classical
  let a : Finset (Fin s) → Fin s → DPhase → ℝ :=
    fun S i => if i ∈ S then g else M
  let F : Finset (Fin s) → (Fin s → DPhase) → ℝ :=
    fun S z => ∏ j, a S j (z j)
  let D := ∫ xv : DPhase, |g xv - M xv|
  have ha (S : Finset (Fin s)) (j : Fin s) (x : DPhase) :
      0 ≤ a S j x := by
    by_cases hj : j ∈ S
    · simpa [a, hj] using hg_nonneg x
    · simpa [a, hj] using hM_nonneg x
  have hmass (S : Finset (Fin s)) (j : Fin s) :
      (∫ x, a S j x) = 1 := by
    by_cases hj : j ∈ S
    · simpa [a, hj] using hg_mass
    · simpa [a, hj] using hM_mass
  have hF (S : Finset (Fin s)) : Integrable (F S) := by
    apply d_int_of_mass
    change (∫ z : Fin s → DPhase, ∏ j, a S j (z j)) = 1
    rw [d_prod_integral (a S)]
    simp [hmass]
  have hstep (S : Finset (Fin s)) (i : Fin s) (hi : i ∉ S) :
      (∫ z, |F (insert i S) z - F S z|) = D := by
    let b : Fin s → DPhase → ℝ :=
      fun j x => if j = i then |g x - M x| else a S j x
    have hp (z : Fin s → DPhase) :
        |F (insert i S) z - F S z| = ∏ j, b j (z j) := by
      have split (v : Fin s → ℝ) :
          (∏ j, v j) = v i * ∏ j ∈ Finset.univ.erase i, v j :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have h₁ : (∏ j ∈ Finset.univ.erase i, a (insert i S) j (z j)) =
          ∏ j ∈ Finset.univ.erase i, a S j (z j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [a, hji]
      have h₂ : (∏ j ∈ Finset.univ.erase i, b j (z j)) =
          ∏ j ∈ Finset.univ.erase i, a S j (z j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [b, hji]
      have hpos : 0 ≤ ∏ j ∈ Finset.univ.erase i, a S j (z j) :=
        Finset.prod_nonneg (fun j _ => ha S j (z j))
      unfold F
      rw [split (fun j => a (insert i S) j (z j)),
        split (fun j => a S j (z j)), split (fun j => b j (z j)), h₁, h₂]
      have h₃ : a (insert i S) i (z i) = g (z i) := by simp [a]
      have h₄ : a S i (z i) = M (z i) := by simp [a, hi]
      have h₅ : b i (z i) = |g (z i) - M (z i)| := by simp [b]
      rw [h₃, h₄, h₅, ← sub_mul, abs_mul, abs_of_nonneg hpos]
    simp_rw [hp]
    rw [d_prod_integral b]
    rw [Finset.prod_eq_single i]
    · simp [b, D]
    · intro j _ hji
      simpa [b, hji] using hmass S j
    · simp
  have htel (S : Finset (Fin s)) :
      (∫ z, |F S z - F ∅ z|) ≤ (S.card : ℝ) * D := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      calc
        _ ≤ (∫ z, |F (insert i S) z - F S z|) +
            ∫ z, |F S z - F ∅ z| :=
          d_l1_triangle (hF _) (hF _) (hF _)
        _ ≤ D + (S.card : ℝ) * D := by
          rw [hstep S i hi]
          exact add_le_add_right ih _
        _ = _ := by
          rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
          ring
  simpa [F, a, D, tensorPow3D] using htel Finset.univ

private def d_box (y : Torus3) (r : ℝ) : Set Torus3 :=
  {x | ∀ k : Fin 3, dist (x k) (y k) < r}

private lemma d_box_open (y : Torus3) (r : ℝ) : IsOpen (d_box y r) := by
  simp only [d_box, Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro k
  exact isOpen_lt ((continuous_apply k).dist continuous_const) continuous_const

private lemma d_circle_ball (y : Torus1) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball y r) ≤ ENNReal.ofReal (2 * r) := by
  refine (measure_mono Metric.ball_subset_closedBall).trans ?_
  rw [AddCircle.volume_closedBall]
  first
  | exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  | exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  | exact min_le_left _ _
  | exact min_le_right _ _
  | simp [min_le_iff, ENNReal.ofReal_mul, hr.le, mul_comm, ← two_mul]

private lemma d_box_volume (y : Torus3) (r : ℝ) (hr : 0 < r) :
    volume (d_box y r) ≤ ENNReal.ofReal ((2 * r) ^ 3) := by
  have he : d_box y r =
      Set.pi Set.univ (fun k : Fin 3 => Metric.ball (y k) r) := by
    ext x
    simp [d_box, Set.mem_pi, Metric.mem_ball]
  rw [he]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure Torus1))
    (Set.pi Set.univ (fun k : Fin 3 => Metric.ball (y k) r)) ≤ _
  rw [Measure.pi_pi]
  calc
    _ ≤ ∏ _k : Fin 3, ENNReal.ofReal (2 * r) :=
      Finset.prod_le_prod' (fun k _ => d_circle_ball (y k) r hr)
    _ = _ := by
      rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
      simp

private lemma d_dist_coord (x y : Torus3) (k : Fin 3) :
    dist (x k) (y k) ≤ torus3Dist x y := by
  unfold torus3Dist
  have hs : dist (x k) (y k) ^ 2 ≤
      ∑ j : Fin 3, dist (x j) (y j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (dist (x j) (y j)))
      (Finset.mem_univ k)
  rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (x k) (y k))]
  exact Real.sqrt_le_sqrt hs

private lemma d_dist_symm (x y : Torus3) :
    torus3Dist x y = torus3Dist y x := by
  unfold torus3Dist
  simp_rw [dist_comm (x _) (y _)]

private lemma d_dist_continuous :
    Continuous (fun p : Torus3 × Torus3 => torus3Dist p.1 p.2) := by
  unfold torus3Dist
  fun_prop

private lemma d_coord_meas {s : ℕ} (i : Fin s) :
    Measurable (fun z : Fin s → DPhase => (z i).1) := by
  have h : Measurable (fun z : Fin s → DPhase => z i) :=
    measurable_pi_apply i
  exact h.fst

set_option maxHeartbeats 3200000 in
private lemma d_dist_meas {X : Type*} [MeasurableSpace X]
    {f g : X → Torus3} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => torus3Dist (f x) (g x)) := by
  have h (k : Fin 3) :
      Measurable (fun x => dist (f x k) (g x k) ^ 2) := by
    have hf' : Measurable (fun x => f x k) :=
      (measurable_pi_apply k).comp hf
    have hg' : Measurable (fun x => g x k) :=
      (measurable_pi_apply k).comp hg
    have hd := hf'.dist hg'
    simp only [sq]
    exact hd.mul hd
  simp only [torus3Dist, Fin.sum_univ_three]
  exact Real.continuous_sqrt.measurable.comp
    (((h 0).add (h 1)).add (h 2))

private lemma d_pair_meas {s : ℕ} (i j : Fin s) :
    Measurable (fun z : Fin s → DPhase =>
      torus3Dist (z i).1 (z j).1) :=
  d_dist_meas (d_coord_meas i) (d_coord_meas j)

private lemma d_box_mass
    (C2 : ℝ) (hC2 : 0 ≤ C2) (n : DPhase → ℝ)
    (hn_nonneg : ∀ xv, 0 ≤ n xv) (hn_int : Integrable n)
    (hn_dens : ∀ x : Torus3, (∫ v : Vec3, n (x, v)) ≤ C2)
    (y : Torus3) (r : ℝ) (hr : 0 < r) :
    (∫ xv : DPhase, (Prod.fst ⁻¹' d_box y r).indicator n xv) ≤
      C2 * (2 * r) ^ 3 := by
  classical
  let B := d_box y r
  have hB : MeasurableSet B := (d_box_open y r).measurableSet
  let f : DPhase → ℝ := (Prod.fst ⁻¹' B).indicator n
  have hf : Integrable f := hn_int.indicator (measurable_fst hB)
  have hv : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (d_box_volume y r hr)
  have hc : Integrable (B.indicator (fun _ : Torus3 => C2)) := by
    rw [integrable_indicator_iff hB]
    exact integrableOn_const hv
  have hmono (x : Torus3) :
      (∫ v : Vec3, f (x, v)) ≤ B.indicator (fun _ => C2) x := by
    by_cases hx : x ∈ B
    · simpa [f, hx] using hn_dens x
    · simp [f, hx]
  have hfpos (x : Torus3) : 0 ≤ ∫ v : Vec3, f (x, v) := by
    apply integral_nonneg
    intro v
    exact Set.indicator_nonneg (fun _ _ => hn_nonneg _) _
  change (∫ xv, f xv ∂(volume : Measure Torus3).prod
    (volume : Measure Vec3)) ≤ _
  rw [integral_prod _ hf]
  calc
    _ ≤ ∫ x, B.indicator (fun _ => C2) x :=
      d_integral_mono_nonneg hfpos hc hmono
    _ = (volume B).toReal * C2 := by
      rw [integral_indicator hB, setIntegral_const]
      simp [Measure.real, smul_eq_mul]
    _ ≤ (2 * r) ^ 3 * C2 := by
      apply mul_le_mul_of_nonneg_right _ hC2
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (d_box_volume y r hr)
      simpa [B, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ 3)] using h
    _ = _ := mul_comm _ _

private lemma d_rect_integral
    {s : ℕ} (n : DPhase → ℝ) (hm : (∫ x, n x) = 1)
    (i j : Fin s) (hij : i ≠ j) (A B : Set Torus3) :
    (∫ z : Fin s → DPhase,
      {z : Fin s → DPhase | (z i).1 ∈ A ∧ (z j).1 ∈ B}.indicator
        (tensorPow3D n s) z) =
      (∫ x : DPhase, (Prod.fst ⁻¹' A).indicator n x) *
      (∫ x : DPhase, (Prod.fst ⁻¹' B).indicator n x) := by
  classical
  let χ : Set Torus3 → Torus3 → ℝ :=
    fun S => S.indicator (fun _ => 1)
  let J : Set Torus3 → ℝ :=
    fun S => ∫ x : DPhase, (Prod.fst ⁻¹' S).indicator n x
  let a : Fin s → DPhase → ℝ := fun k x =>
    (if k = i then χ A x.1 else 1) *
    (if k = j then χ B x.1 else 1) * n x
  have hχ (S : Set Torus3) (x : DPhase) :
      χ S x.1 * n x = (Prod.fst ⁻¹' S).indicator n x := by
    by_cases hx : x.1 ∈ S <;> simp [χ, hx]
  have hprod (z : Fin s → DPhase) :
      {z : Fin s → DPhase | (z i).1 ∈ A ∧ (z j).1 ∈ B}.indicator
        (tensorPow3D n s) z = ∏ k, a k (z k) := by
    simp only [a, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]
    by_cases hi : (z i).1 ∈ A <;> by_cases hj : (z j).1 ∈ B <;>
      simp [χ, tensorPow3D, hi, hj]
  have hint (k : Fin s) :
      (∫ x, a k x) = (if k = i then J A else 1) *
        (if k = j then J B else 1) := by
    by_cases hi : k = i
    · subst k
      simp only [a, if_true, if_neg hij, mul_one, hχ, J]
    · by_cases hj : k = j
      · subst k
        simp only [a, if_true, if_neg hi, one_mul, hχ, J]
      · simp [a, hi, hj, hm]
  simp_rw [hprod]
  rw [d_prod_integral a]
  have hsingle (l : Fin s) (c : ℝ) :
      (∏ k : Fin s, if k = l then c else 1) = c := by
    rw [Finset.prod_eq_single l]
    · simp
    · intro k _ hkl
      simp [hkl]
    · simp
  simp only [hint, Finset.prod_mul_distrib, hsingle]
  rfl

set_option maxHeartbeats 1600000 in
private lemma d_pair_bound
    {s : ℕ} (C2 ε δ : ℝ) (hC2 : 0 ≤ C2)
    (hε : 0 < ε) (hδ : 0 < δ)
    (n : DPhase → ℝ) (hn_nonneg : ∀ x, 0 ≤ n x)
    (hn_int : Integrable n) (hn_mass : (∫ x, n x) = 1)
    (hn_dens : ∀ x : Torus3, (∫ v : Vec3, n (x, v)) ≤ C2)
    (i j : Fin s) (hij : i ≠ j) :
    (∫ z : Fin s → DPhase,
      {z : Fin s → DPhase | torus3Dist (z i).1 (z j).1 < ε}.indicator
        (tensorPow3D n s) z) ≤ C2 * (2 * (ε + δ)) ^ 3 := by
  classical
  let F := tensorPow3D n s
  let K := C2 * (2 * (ε + δ)) ^ 3
  let P : Set (Fin s → DPhase) :=
    {z | torus3Dist (z i).1 (z j).1 < ε}
  let H : Set Torus3 → (Fin s → DPhase) → ℝ :=
    fun A => (P ∩ {z | (z j).1 ∈ A}).indicator F
  let J : Set Torus3 → ℝ :=
    fun A => ∫ x : DPhase, (Prod.fst ⁻¹' A).indicator n x
  have hF : Integrable F := d_tensor_int s hn_mass
  have hpos (z : Fin s → DPhase) : 0 ≤ F z :=
    Finset.prod_nonneg (fun k _ => hn_nonneg (z k))
  have hP : MeasurableSet P :=
    measurableSet_lt (d_pair_meas i j) measurable_const
  have hH (A : Set Torus3) (hA : MeasurableSet A) : Integrable (H A) := by
    exact hF.indicator (hP.inter (d_coord_meas j hA))
  have hJ (A : Set Torus3) : 0 ≤ J A := by
    exact integral_nonneg (fun x =>
      Set.indicator_nonneg (fun _ _ => hn_nonneg _) x)
  have hpiece (A : Set Torus3) (hA : MeasurableSet A)
      (c : Torus3) (hsub : A ⊆ d_box c δ) :
      (∫ z, H A z) ≤ K * J A := by
    let B := d_box c (ε + δ)
    let R : Set (Fin s → DPhase) :=
      {z | (z i).1 ∈ B ∧ (z j).1 ∈ A}
    have hB : MeasurableSet B := (d_box_open _ _).measurableSet
    have hR : MeasurableSet R :=
      (d_coord_meas i hB).inter (d_coord_meas j hA)
    have hinc : P ∩ {z | (z j).1 ∈ A} ⊆ R := by
      intro z hz
      refine ⟨?_, hz.2⟩
      intro k
      have h₁ : dist ((z i).1 k) ((z j).1 k) < ε :=
        (d_dist_coord _ _ k).trans_lt hz.1
      have h₂ : dist ((z j).1 k) (c k) < δ := hsub hz.2 k
      exact (dist_triangle _ _ _).trans_lt (add_lt_add h₁ h₂)
    calc
      _ ≤ ∫ z, R.indicator F z := by
        apply integral_mono (hH A hA) (hF.indicator hR)
        intro z
        by_cases hz : z ∈ P ∩ {z | (z j).1 ∈ A}
        · rw [show H A z = F z from Set.indicator_of_mem hz _,
            Set.indicator_of_mem (hinc hz)]
        · rw [show H A z = 0 from Set.indicator_of_notMem hz _]
          exact Set.indicator_nonneg (fun _ _ => hpos _) _
      _ = J B * J A := d_rect_integral n hn_mass i j hij B A
      _ ≤ K * J A :=
        mul_le_mul_of_nonneg_right
          (d_box_mass C2 hC2 n hn_nonneg hn_int hn_dens c
            (ε + δ) (add_pos hε hδ)) (hJ A)
  have hcover (S : Finset Torus3) :
      ∀ A : Set Torus3, MeasurableSet A →
        (∀ x ∈ A, ∃ c ∈ S, x ∈ d_box c δ) →
        (∫ z, H A z) ≤ K * J A := by
    induction S using Finset.induction_on with
    | empty =>
      intro A hA hc
      have he : A = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨c, hc', _⟩ := hc x hx
        simp at hc'
      subst A
      simp [H, J]
    | @insert c S hc ih =>
      intro A hA hcov
      let B := A ∩ d_box c δ
      let D := A \ d_box c δ
      have hm := (d_box_open c δ).measurableSet
      have hB : MeasurableSet B := hA.inter hm
      have hD : MeasurableSet D := hA.diff hm
      have hd : ∀ x ∈ D, ∃ y ∈ S, x ∈ d_box y δ := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hcov x hx.1
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact (hx.2 hxy).elim
        · exact ⟨y, hy, hxy⟩
      have hsplit (z : Fin s → DPhase) : H A z = H B z + H D z := by
        by_cases hp : z ∈ P <;> by_cases ha : (z j).1 ∈ A <;>
          by_cases hb : (z j).1 ∈ d_box c δ <;>
          simp [H, B, D, hp, ha, hb]
      have hjsplit : J A = J B + J D := by
        unfold J
        rw [← integral_add (hn_int.indicator (measurable_fst hB))
          (hn_int.indicator (measurable_fst hD))]
        apply integral_congr_ae
        filter_upwards with x
        by_cases ha : x.1 ∈ A <;> by_cases hb : x.1 ∈ d_box c δ <;>
          simp [B, D, ha, hb]
      simp_rw [hsplit]
      rw [integral_add (hH B hB) (hH D hD), hjsplit, mul_add]
      exact add_le_add (hpiece B hB c (fun _ hx => hx.2)) (ih D hD hd)
  have hcov : (Set.univ : Set Torus3) ⊆ ⋃ c : Torus3, d_box c δ := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, fun k => by simpa using hδ⟩
  obtain ⟨S, hS⟩ :=
    isCompact_univ.elim_finite_subcover (fun c => d_box c δ)
      (fun c => d_box_open c δ) hcov
  have hfinal := hcover S Set.univ MeasurableSet.univ (by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hS hx)
    obtain ⟨hmem, hbox⟩ := Set.mem_iUnion.mp hc
    exact ⟨c, hmem, hbox⟩)
  simpa [H, P, F, J, K, hn_mass] using hfinal

private lemma d_sum_integral_bound
    {X ι : Type*} [MeasureSpace X] (S : Finset ι)
    (f : ι → X → ℝ) (B : ℝ)
    (hi : ∀ i, Integrable (f i)) (hb : ∀ i, (∫ x, f i x) ≤ B) :
    Integrable (fun x => ∑ i ∈ S, f i x) ∧
      (∫ x, ∑ i ∈ S, f i x) ≤ (S.card : ℝ) * B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hne ih =>
    simp only [Finset.sum_insert hne, Finset.card_insert_of_notMem hne,
      Nat.cast_add, Nat.cast_one]
    refine ⟨(hi i).add ih.1, ?_⟩
    rw [integral_add (hi i) ih.1, add_mul, one_mul, add_comm]
    exact add_le_add ih.2 (hb i)

set_option maxHeartbeats 1600000 in
/-- **Step 4 of Theorem 2.5 (`thm:D`):** Removing the collision-exclusion indicator `1_{𝒟_s(ε)}`:
if `n ≥ 0` on `𝕋³ × ℝ³` has `∫ n = 1` and uniform spatial density bound `∫ n(x, v) dv ≤ C₂`, then
`∫_{𝒟_s(ε)^c} n^{⊗ s} ≤ C₂ * (4π / 3) * s² * ε³` for `0 < ε ≤ 1/2`. -/
theorem l1_admissible_complement_le
    (s : ℕ) (C2 ε : ℝ) (hC2 : 0 ≤ C2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (n : Torus3 × Vec3 → ℝ)
    (hn_meas : Measurable n) (hn_nonneg : ∀ xv, 0 ≤ n xv)
    (hn_int : Integrable n) (hn_mass : (∫ xv, n xv) = 1)
    (hn_dens : ∀ x : Torus3, (∫ v : Vec3, n (x, v)) ≤ C2) :
    (∫ z : Fin s → Torus3 × Vec3,
      |(tensorPow3D n s z) - Set.indicator (admissibleSet s ε) (tensorPow3D n s) z|) ≤
      C2 * (4 * Real.pi / 3) * (s : ℝ) ^ 2 * ε ^ 3 := by
  classical
  let δ := ε / 100
  have hδ : 0 < δ := by unfold δ; positivity
  have hnum : (2 * (ε + δ)) ^ 3 ≤ 2 * (4 * Real.pi / 3) * ε ^ 3 := by
    have hp := Real.pi_gt_d2
    have h : (2 * (1 + (1 : ℝ) / 100)) ^ 3 ≤ 2 * (4 * Real.pi / 3) := by
      norm_num at hp ⊢
      linarith
    have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hε0.le 3)
    unfold δ
    convert hh using 1 <;> ring
  let F := tensorPow3D n s
  let P : Fin s → Fin s → Set (Fin s → DPhase) :=
    fun i j => {z | torus3Dist (z i).1 (z j).1 < ε}
  let G : Fin s → Fin s → (Fin s → DPhase) → ℝ :=
    fun i j => if i = j then fun _ => 0 else (P i j).indicator F
  let B := C2 * (2 * (ε + δ)) ^ 3
  have hB : 0 ≤ B := by unfold B; positivity
  have hF : Integrable F := d_tensor_int s hn_mass
  have hFpos (z : Fin s → DPhase) : 0 ≤ F z :=
    Finset.prod_nonneg (fun i _ => hn_nonneg (z i))
  have hP (i j : Fin s) : MeasurableSet (P i j) :=
    measurableSet_lt (d_pair_meas i j) measurable_const
  have hGi (i j : Fin s) : Integrable (G i j) := by
    by_cases hij : i = j
    · simp [G, hij]
    · simpa [G, hij] using hF.indicator (hP i j)
  have hGp (i j : Fin s) (z : Fin s → DPhase) : 0 ≤ G i j z := by
    by_cases hij : i = j
    · simp [G, hij]
    · simp only [G, if_neg hij]
      exact Set.indicator_nonneg (fun _ _ => hFpos _) _
  have hGb (i j : Fin s) : (∫ z, G i j z) ≤ B := by
    by_cases hij : i = j
    · simpa [G, hij] using hB
    · simpa [G, P, F, B, hij] using
        d_pair_bound C2 ε δ hC2 hε0 hδ n hn_nonneg hn_int hn_mass
          hn_dens i j hij
  let L : (Fin s → DPhase) → ℝ :=
    fun z => |F z - (admissibleSet s ε).indicator F z|
  have hpoint (z : Fin s → DPhase) :
      2 * L z ≤ ∑ i, ∑ j, G i j z := by
    have hrow (i : Fin s) : 0 ≤ ∑ j, G i j z :=
      Finset.sum_nonneg (fun j _ => hGp i j z)
    by_cases hz : z ∈ admissibleSet s ε
    · have hl : L z = 0 := by simp [L, hz]
      rw [hl, mul_zero]
      exact Finset.sum_nonneg (fun i _ => hrow i)
    · have hl : L z = F z := by
        simp [L, hz, abs_of_nonneg (hFpos z)]
      have hbad : ∃ i j : Fin s, i ≠ j ∧ torus3Dist (z i).1 (z j).1 < ε := by
        by_contra h
        apply hz
        intro i j hij
        exact le_of_not_gt (fun hd => h ⟨i, j, hij, hd⟩)
      obtain ⟨i, j, hij, hd⟩ := hbad
      have hd' : torus3Dist (z j).1 (z i).1 < ε := by
        rw [d_dist_symm]
        exact hd
      have h₁ : G i j z = F z := by simp [G, P, hij, hd]
      have h₂ : G j i z = F z := by simp [G, P, hij.symm, hd']
      have hi : F z ≤ ∑ k, G i k z := by
        rw [← h₁]
        exact Finset.single_le_sum (fun k _ => hGp i k z) (Finset.mem_univ j)
      have hj : F z ≤ ∑ k, G j k z := by
        rw [← h₂]
        exact Finset.single_le_sum (fun k _ => hGp j k z) (Finset.mem_univ i)
      rw [hl, two_mul]
      calc
        _ ≤ (∑ k, G i k z) + ∑ k, G j k z := add_le_add hi hj
        _ = ∑ k ∈ ({i, j} : Finset (Fin s)), ∑ l, G k l z := by
          simp [hij]
        _ ≤ ∑ k, ∑ l, G k l z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => hrow k)
  have hrows (i : Fin s) :=
    d_sum_integral_bound Finset.univ (G i) B (hGi i) (hGb i)
  have htotal := d_sum_integral_bound Finset.univ
    (fun i z => ∑ j, G i j z) ((s : ℝ) * B)
    (fun i => (hrows i).1) (fun i => by simpa using (hrows i).2)
  have hle := d_integral_mono_nonneg
    (f := fun z => 2 * L z)
    (fun z => mul_nonneg (by norm_num) (abs_nonneg _)) htotal.1 hpoint
  rw [integral_const_mul] at hle
  have hsum : 2 * (∫ z, L z) ≤ (s : ℝ) * ((s : ℝ) * B) :=
    hle.trans (by simpa using htotal.2)
  have hb' : B ≤ C2 * (2 * (4 * Real.pi / 3) * ε ^ 3) :=
    mul_le_mul_of_nonneg_left hnum hC2
  have hfinal := hsum.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg s)) (Nat.cast_nonneg s))
  change (∫ z, L z) ≤ _
  linarith

private lemma d_admissible_meas (s : ℕ) (ε : ℝ) :
    MeasurableSet (admissibleSet s ε) := by
  have he : admissibleSet s ε =
      ⋂ i : Fin s, ⋂ j : Fin s, ⋂ _h : i ≠ j,
        {z : Fin s → DPhase | ε ≤ torus3Dist (z i).1 (z j).1} := by
    ext z
    simp [admissibleSet]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le measurable_const (d_pair_meas i j)

open MeasureTheory.Measure in
set_option maxHeartbeats 800000 in
private lemma d_append_mp (s k : ℕ) :
    MeasurePreserving
      (fun p : (Fin s → DPhase) × (Fin k → DPhase) => Fin.append p.1 p.2)
      volume volume := by
  letI : SigmaFinite (volume : Measure DPhase) := d_phase_sf
  let e : (Fin s ⊕ Fin k) ≃ Fin (s + k) := finSumFinEquiv
  let E := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin s ⊕ Fin k => DPhase)
  let P := MeasurableEquiv.piCongrLeft
    (fun _ : Fin (s + k) => DPhase) e
  have hE : MeasurePreserving E.symm volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin s ⊕ Fin k => DPhase)
  have hP : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin (s + k) => DPhase) e
  have he : (fun p : (Fin s → DPhase) × (Fin k → DPhase) =>
      Fin.append p.1 p.2) = (P ∘ E.symm) := by
    funext p l
    obtain ⟨a, rfl⟩ := e.surjective l
    change Fin.append p.1 p.2 (e a) =
      Equiv.piCongrLeft (fun _ : Fin (s + k) => DPhase) e (E.symm p) (e a)
    rw [Equiv.piCongrLeft_apply_apply]
    cases a with
    | inl i =>
      change Fin.append p.1 p.2 (Fin.castAdd k i) = p.1 i
      simp
    | inr j =>
      change Fin.append p.1 p.2 (Fin.natAdd s j) = p.2 j
      simp
  rw [he]
  exact hP.comp hE

private def DConv {X : Type*} [MeasureSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  Integrable g ∧ (∀ k, Integrable (f k)) ∧
    Tendsto (fun k => ∫ x, |f k x - g x|) atTop (𝓝 0)

private lemma d_conv_integral {X : Type*} [MeasureSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (h : DConv f g) :
    Tendsto (fun k => ∫ x, f k x) atTop (𝓝 (∫ x, g x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ h.2.2
  intro k
  rw [← integral_sub (h.2.1 k) h.1, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs

private lemma d_conv_add {X : Type*} [MeasureSpace X]
    {f p : ℕ → X → ℝ} {g q : X → ℝ}
    (hf : DConv f g) (hp : DConv p q) :
    DConv (fun k x => f k x + p k x) (fun x => g x + q x) := by
  refine ⟨hf.1.add hp.1, fun k => (hf.2.1 k).add (hp.2.1 k), ?_⟩
  have ht := hf.2.2.add hp.2.2
  rw [zero_add] at ht
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ ht
  intro k
  have h₁ : Integrable (fun x => |f k x - g x|) :=
    ((hf.2.1 k).sub hf.1).abs
  have h₂ : Integrable (fun x => |p k x - q x|) :=
    ((hp.2.1 k).sub hp.1).abs
  rw [← integral_add h₁ h₂]
  apply d_integral_mono_nonneg (fun _ => abs_nonneg _) (h₁.add h₂)
  intro x
  change |f k x + p k x - (g x + q x)| ≤
    |f k x - g x| + |p k x - q x|
  rw [show f k x + p k x - (g x + q x) =
    (f k x - g x) + (p k x - q x) by ring]
  exact abs_add_le _ _

private lemma d_conv_scale {X : Type*} [MeasureSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ}
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (hf : DConv f g) :
    DConv (fun k x => a k * f k x) (fun x => b * g x) := by
  refine ⟨hf.1.const_mul _, fun k => (hf.2.1 k).const_mul _, ?_⟩
  have h₁ := ha.abs.mul hf.2.2
  have h₂ := (ha.sub (tendsto_const_nhds (x := b))).abs.mul
    (tendsto_const_nhds (x := ∫ x, |g x|))
  have ht := h₁.add h₂
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at ht
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ ht
  intro k
  calc
    _ ≤ (∫ x, |a k * f k x - a k * g x|) +
        ∫ x, |a k * g x - b * g x| :=
      d_l1_triangle ((hf.2.1 k).const_mul (a k))
        (hf.1.const_mul (a k)) (hf.1.const_mul b)
    _ = _ := by
      simp_rw [← mul_sub, ← sub_mul, abs_mul, integral_const_mul]

private lemma d_conv_sum {X ι : Type*} [MeasureSpace X]
    (S : Finset ι) (f : ι → ℕ → X → ℝ) (g : ι → X → ℝ)
    (h : ∀ i, DConv (f i) (g i)) :
    DConv (fun k x => ∑ i ∈ S, f i k x) (fun x => ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [DConv]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact d_conv_add (h i) ih

private lemma d_conv_indicator {X : Type*} [MeasureSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (h : DConv f g)
    {A : Set X} (hA : MeasurableSet A) :
    DConv (fun k => A.indicator (f k)) (A.indicator g) := by
  classical
  refine ⟨h.1.indicator hA, fun k => (h.2.1 k).indicator hA, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ h.2.2
  intro k
  apply d_integral_mono_nonneg (fun _ => abs_nonneg _) ((h.2.1 k).sub h.1).abs
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, abs_nonneg]

private lemma d_conv_tensor
    {f : ℕ → DPhase → ℝ} {g : DPhase → ℝ}
    (h : DConv f g) (hf : ∀ k x, 0 ≤ f k x)
    (hg : ∀ x, 0 ≤ g x) (hmf : ∀ k, (∫ x, f k x) = 1)
    (hmg : (∫ x, g x) = 1) (s : ℕ) :
    DConv (fun k => tensorPow3D (f k) s) (tensorPow3D g s) := by
  refine ⟨d_tensor_int s hmg, fun k => d_tensor_int s (hmf k), ?_⟩
  have ht := (tendsto_const_nhds (x := (s : ℝ))).mul h.2.2
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun k => l1_tensorPow_sub_le s (f k) g (hf k) hg
      (h.2.1 k) h.1 (hmf k) hmg) ht

private lemma d_conv_comp {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    {f : ℕ → Y → ℝ} {g : Y → ℝ} (h : DConv f g)
    {p : X → Y} (hp : MeasurePreserving p volume volume) :
    DConv (fun k x => f k (p x)) (fun x => g (p x)) := by
  refine ⟨hp.integrable_comp_of_integrable h.1,
    fun k => hp.integrable_comp_of_integrable (h.2.1 k), ?_⟩
  have he (k : ℕ) :
      (∫ x, |f k (p x) - g (p x)|) = ∫ y, |f k y - g y| := by
    have hm : AEStronglyMeasurable (fun y => |f k y - g y|)
        (Measure.map p volume) := by
      rw [hp.map_eq]
      exact ((h.2.1 k).sub h.1).abs.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  simp_rw [he]
  exact h.2.2

private lemma d_conv_marginal
    {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {f : ℕ → X × Y → ℝ} {g : X × Y → ℝ} (h : DConv f g) :
    DConv (fun k x => ∫ y, f k (x, y)) (fun x => ∫ y, g (x, y)) := by
  refine ⟨h.1.integral_prod_left, fun k => (h.2.1 k).integral_prod_left, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ h.2.2
  intro k
  have hi : Integrable (fun p : X × Y => |f k p - g p|)
      ((volume : Measure X).prod (volume : Measure Y)) :=
    ((h.2.1 k).sub h.1).abs
  have hsec (a : X × Y → ℝ) (ha : Integrable a) :
      ∀ᵐ x : X ∂volume, Integrable (fun y : Y => a (x, y)) := by
    first
    | exact ha.prod_left_ae
    | exact ha.prod_right_ae
  change (∫ x : X, |(∫ y : Y, f k (x, y)) - ∫ y : Y, g (x, y)|) ≤
    ∫ p, |f k p - g p| ∂(volume : Measure X).prod (volume : Measure Y)
  rw [integral_prod _ hi]
  have hleft : Integrable (fun x : X =>
      |(∫ y : Y, f k (x, y)) - ∫ y : Y, g (x, y)|) :=
    ((h.2.1 k).integral_prod_left.sub h.1.integral_prod_left).abs
  apply integral_mono_ae hleft hi.integral_prod_left
  filter_upwards [hsec (f k) (h.2.1 k), hsec g h.1] with x hx hy
  change |(∫ y : Y, f k (x, y)) - ∫ y : Y, g (x, y)| ≤
    ∫ y : Y, |f k (x, y) - g (x, y)|
  rw [← integral_sub hx hy]
  exact abs_integral_le_integral_abs

/-- At fixed diameter a finite cover by sufficiently small balls gives a packing limit. -/
private lemma packing_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j > N, admissibleSet j ε = ∅ := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ (X := Torus3)).finite_cover_balls
    (show 0 < ε / 4 by positivity)
  letI := hs.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro j hj
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hnear (i : Fin j) : ∃ x : s, dist (z i).1 x.val < ε / 4 := by
    have h := hcover (mem_univ (z i).1)
    obtain ⟨x, hx, hd⟩ := mem_iUnion₂.mp h
    exact ⟨⟨x, hx⟩, Metric.mem_ball.mp hd⟩
  choose center hc using hnear
  have hinj : Function.Injective center := by
    intro i k he
    by_contra hne
    have hd : dist (z i).1 (z k).1 < ε / 2 := by
      have hi := hc i
      rw [he] at hi
      linarith [dist_triangle_right (z i).1 (z k).1 (center k).val, hc k]
    have hcoord (r : Fin 3) :
        dist ((z i).1 r) ((z k).1 r) ^ 2 ≤ (ε / 2) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg ((dist_le_pi_dist _ _ r).trans hd.le) 2
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hcoord r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    apply (hz i k hne).not_gt
    unfold torus3Dist
    exact (Real.sqrt_lt (by positivity) hε.le).2 (hsum.trans_lt (by nlinarith [sq_pos_of_pos hε]))
  have := Fintype.card_le_of_injective center hinj
  rw [Fintype.card_fin] at this
  exact hj.not_ge this

private lemma d_corr_cutoff
    (dhm : DHMInput) (n : DPhase → ℝ) (α ε t : ℝ) (s N : ℕ)
    (hα : 0 < α) (hε : 0 < ε) (ht : 0 ≤ t)
    (hN : ∀ j > N, admissibleSet j ε = ∅) :
    dhm.corr n α ε t s =
      fun z => (α⁻¹ * ε ^ 2) ^ s *
        ∑ k ∈ Finset.range (N + 1),
          (Nat.factorial k : ℝ)⁻¹ *
            ((gcPartition n α ε N)⁻¹ * (α * ε ^ (-2 : ℝ)) ^ (s + k)) *
              ∫ y : Fin k → DPhase,
                Set.indicator (admissibleSet (s + k) ε) (tensorPow3D n (s + k))
                  (dhm.flow ε (-t) (s + k) (Fin.append z y)) := by
  exact funext (dhm.corr_def n α ε t s hα hε ht N hN)

private lemma d_partition_pos
    (n : DPhase → ℝ) (hn : ∀ x, 0 ≤ n x)
    (hm : (∫ x, n x) = 1) (α ε : ℝ) (N : ℕ)
    (hα : 0 < α) (hε : 0 < ε) :
    0 < gcPartition n α ε N := by
  classical
  unfold gcPartition
  apply Finset.sum_pos'
  · intro j _
    have hi : 0 ≤ ∫ z : Fin j → DPhase,
        (admissibleSet j ε).indicator (tensorPow3D n j) z := by
      apply integral_nonneg
      intro z
      exact Set.indicator_nonneg
        (fun x _ => Finset.prod_nonneg (fun i _ => hn (x i))) z
    positivity
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have he : admissibleSet 0 ε = Set.univ := by
      ext z
      simp [admissibleSet]
    rw [he, Set.indicator_univ, d_tensor_mass 0 hm]
    norm_num

private lemma d_corr_conv
    (dhm : DHMInput) (α ε t : ℝ) (s : ℕ)
    (hα : 0 < α) (hε : 0 < ε) (ht : 0 ≤ t)
    {f : ℕ → DPhase → ℝ} {g : DPhase → ℝ}
    (h : DConv f g) (hf : ∀ k x, 0 ≤ f k x)
    (hg : ∀ x, 0 ≤ g x) (hmf : ∀ k, (∫ x, f k x) = 1)
    (hmg : (∫ x, g x) = 1) :
    DConv (fun k => dhm.corr (f k) α ε t s) (dhm.corr g α ε t s) := by
  classical
  obtain ⟨N, hN⟩ := packing_limit hε
  let I (p : DPhase → ℝ) (j : ℕ) :=
    (admissibleSet j ε).indicator (tensorPow3D p j)
  have hI (j : ℕ) : DConv (fun k => I (f k) j) (I g j) :=
    d_conv_indicator (d_conv_tensor h hf hg hmf hmg j) (d_admissible_meas j ε)
  have hz : Tendsto (fun k => gcPartition (f k) α ε N)
      atTop (𝓝 (gcPartition g α ε N)) := by
    unfold gcPartition
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul (d_conv_integral (hI j))
  have hzinv := hz.inv₀ (d_partition_pos g hg hmg α ε N hα hε).ne'
  let J (p : DPhase → ℝ) (j : ℕ) (z : Fin s → DPhase) :=
    ∫ y : Fin j → DPhase,
      I p (s + j) (dhm.flow ε (-t) (s + j) (Fin.append z y))
  have hJ (j : ℕ) : DConv (fun k => J (f k) j) (J g j) := by
    letI : SigmaFinite (volume : Measure (Fin s → DPhase)) := d_config_sf s
    letI : SigmaFinite (volume : Measure (Fin j → DPhase)) := d_config_sf j
    have hp := (dhm.flow_mp ε (-t) (s + j) hε).comp (d_append_mp s j)
    exact d_conv_marginal (X := Fin s → DPhase) (Y := Fin j → DPhase)
      (d_conv_comp (hI (s + j)) hp)
  let a (p : DPhase → ℝ) (j : ℕ) :=
    (Nat.factorial j : ℝ)⁻¹ *
      ((gcPartition p α ε N)⁻¹ * (α * ε ^ (-2 : ℝ)) ^ (s + j))
  have ha (j : ℕ) : Tendsto (fun k => a (f k) j) atTop (𝓝 (a g j)) :=
    tendsto_const_nhds.mul (hzinv.mul tendsto_const_nhds)
  have hs := d_conv_sum (Finset.range (N + 1))
    (fun j k z => a (f k) j * J (f k) j z)
    (fun j z => a g j * J g j z)
    (fun j => d_conv_scale (ha j) (hJ j))
  have hc := d_conv_scale
    (tendsto_const_nhds (x := (α⁻¹ * ε ^ 2) ^ s) (f := atTop)) hs
  simp_rw [d_corr_cutoff dhm _ α ε t s N hα hε ht hN]
  exact hc

private lemma d_power_zero (p : ℝ) (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using
    (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

private lemma d_log_bound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |Real.log ε| ^ 2 * ε ≤ 4 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hε.le] at h
  have hl : |Real.log ε| ≤ 2 * (Real.sqrt ε)⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hε.le hε1)]
    linarith
  have hm := mul_le_mul_of_nonneg_right hl hs.le
  rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at hm
  have hsq := pow_le_pow_left₀
    (mul_nonneg (abs_nonneg (Real.log ε)) hs.le) hm 2
  rw [mul_pow, Real.sq_sqrt hε.le] at hsq
  norm_num at hsq
  simpa using hsq

private lemma d_absorb (θ₀ θ D : ℝ) (hθ : 0 < θ) (hlt : θ < θ₀)
    (hθ1 : θ ≤ 1) (hD : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ s : ℕ, (s : ℝ) ≤ |Real.log ε| →
        ε ^ θ₀ + D * (s : ℝ) ^ 2 * ε ^ 3 ≤ ε ^ θ := by
  have hp := d_power_zero (θ₀ - θ) (sub_pos.mpr hlt)
  have hq := d_power_zero (2 - θ) (by linarith)
  have ht := hp.add ((tendsto_const_nhds (x := 4 * D)).mul hq)
  simp only [mul_zero, add_zero] at ht
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ (θ₀ - θ) + 4 * D * ε ^ ((2 : ℝ) - θ) < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro ε hε s hs
  have he := hε.1
  have he1 := (lt_min_iff.mp hε.2).2.le
  have her := (lt_min_iff.mp hε.2).1
  have hu : ε ∈ U := hrU (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    exact her)
  have ha : ε ^ (θ₀ - θ) + 4 * D * ε ^ ((2 : ℝ) - θ) < 1 :=
    hsub ⟨hu, he⟩
  have ham := mul_le_mul_of_nonneg_right ha.le (Real.rpow_nonneg he.le θ)
  rw [add_mul, mul_assoc (4 * D), ← Real.rpow_add he,
    ← Real.rpow_add he, sub_add_cancel, sub_add_cancel, one_mul,
    Real.rpow_two] at ham
  have hs2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs 2
  have hb := (mul_le_mul_of_nonneg_right hs2 he.le).trans (d_log_bound ε he he1)
  have hb' := mul_le_mul_of_nonneg_left hb
    (mul_nonneg hD (sq_nonneg ε))
  calc
    _ ≤ ε ^ θ₀ + 4 * D * ε ^ 2 := by
      apply add_le_add_right
      convert hb' using 1 <;> ring
    _ ≤ _ := ham

private lemma d_fixed_limit
    (θ C lam ε0 : ℝ) (hθ : 0 < θ) (hlam : 0 < lam) (hε0 : 0 < ε0)
    (T : ℝ → ℝ) (hT : Tendsto T (𝓝[>] 0) atTop)
    (F : ℝ → ℝ → ℕ → ℝ)
    (hpos : ∀ ε t s, 0 ≤ F ε t s)
    (hb : ∀ ε ∈ Ioo (0 : ℝ) ε0, ∀ t ∈ Icc (0 : ℝ) (T ε),
      ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
        F ε t s ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t))
    (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun ε => F ε (T ε) s) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε => -lam * T ε) (𝓝[>] 0) atBot :=
    hT.const_mul_atTop_of_neg (neg_neg_of_pos hlam)
  have he : Tendsto (fun ε => Real.exp (-lam * T ε)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht
  have hlim := (d_power_zero θ hθ).add
    ((tendsto_const_nhds (x := C * (s : ℝ))).mul he)
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun ε => hpos ε (T ε) s)) _ hlim
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ε0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε0)
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-(s : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hsmall, hT.eventually (eventually_ge_atTop 0),
    hlog] with ε hε hε' ht' hl
  apply hb ε ⟨hε, hε'⟩ (T ε) ⟨ht', le_rfl⟩ s hs
  have hab := neg_le_abs (Real.log ε)
  linarith

private lemma d_lift_integral (f : DPlanar → ℝ) (hf : Measurable f) :
    (∫ x : DPhase, liftPlanar f x) = ∫ y : DPlanar, f y := by
  have hm : AEStronglyMeasurable f (Measure.map d_proj volume) :=
    hf.aestronglyMeasurable
  change (∫ x : DPhase, f (d_proj x)) = _
  rw [← integral_map d_proj_mp.measurable.aemeasurable hm, d_proj_mp.map_eq]

private lemma d_slice {f : DPath} (hf : IsMildPlanarSol 12 f) (t : ℝ) :
    Measurable (f t) := by
  exact hf.meas.comp (measurable_const.prodMk measurable_id)

private lemma d_scaled_mass {a : ℝ} (ha : 0 < a)
    {f : DPlanar → ℝ} (hf : Measurable f) (hm : mass1D f = a)
    {p : DPhase → ℝ}
    (hp : p =ᵐ[volume] fun x => a⁻¹ * liftPlanar f x) :
    (∫ x, p x) = 1 := by
  rw [integral_congr_ae hp, integral_const_mul, d_lift_integral f hf]
  change a⁻¹ * mass1D f = 1
  rw [hm, inv_mul_cancel₀ ha.ne']

private lemma d_scaled_dist {a : ℝ} (ha : 0 < a)
    {f g : DPlanar → ℝ} (hf : Measurable f) (hg : Measurable g)
    {p q : DPhase → ℝ}
    (hp : p =ᵐ[volume] fun x => a⁻¹ * liftPlanar f x)
    (hq : q =ᵐ[volume] fun x => a⁻¹ * liftPlanar g x) :
    (∫ x, |p x - q x|) = a⁻¹ * ∫ y, |f y - g y| := by
  have he : (fun x => |p x - q x|) =ᵐ[volume]
      fun x => a⁻¹ * liftPlanar (fun y => |f y - g y|) x := by
    filter_upwards [hp, hq] with x hx hy
    rw [hx, hy, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    rfl
  have hab : Measurable (fun y => |f y - g y|) := by
    fun_prop
  rw [integral_congr_ae he, integral_const_mul,
    d_lift_integral _ hab]

set_option maxHeartbeats 800000 in
private lemma d_gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vec3 => Real.exp (-b * ‖v‖ ^ 2)) := by
  let H : Vec3 → ℝ≥0∞ :=
    fun v => ENNReal.ofReal (‖v‖ * Real.exp (-b * ‖v‖ ^ 2))
  have hH : Measurable H := by
    unfold H
    fun_prop
  have hrad : Integrable (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) := by
    simpa [Real.rpow_two, sq_abs, Real.norm_eq_abs] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num))
  have hrad' : IntegrableOn
      (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) (Ioi 0) :=
    hrad.integrableOn
  have hfin : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2 * Real.exp (-b * r ^ 2))) < ⊤ := by
    have h : HasFiniteIntegral
        (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2))
        (volume.restrict (Ioi 0)) := hrad'.2
    rw [hasFiniteIntegral_iff_norm] at h
    have hsquare (x : ℝ) : |x ^ 2| = x ^ 2 :=
      abs_of_nonneg (sq_nonneg x)
    simpa only [Real.norm_eq_abs, abs_mul, hsquare,
      abs_of_pos (Real.exp_pos _)] using h
  have hs (ω : Sphere2) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * H (0 + r • ω.1)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-b * r ^ 2)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    have hw : ‖ω.1‖ = 1 := by
      simpa [Metric.mem_sphere] using ω.2
    simp only [H, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hr',
      hw, mul_one]
    rw [← ENNReal.ofReal_mul hr'.le, ← mul_assoc, ← sq]
  have he :
      (∫⁻ v : Vec3, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) =
        ∫⁻ v : Vec3, H v / ENNReal.ofReal ‖0 - v‖ := by
    apply lintegral_congr_ae
    have hn : ∀ᵐ v : Vec3 ∂volume, v ≠ 0 := by
      exact compl_mem_ae_iff.mpr (measure_singleton (0 : Vec3))
    filter_upwards [hn] with v hv
    have hp := norm_pos_iff.mpr hv
    simp only [H, zero_sub, norm_neg, ENNReal.ofReal_mul hp.le]
    rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal ‖v‖), mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top, mul_one]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [he, lintegral_div_norm_eq_sphere_radial 0 H hH]
  simp_rw [hs]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hfin (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)

private lemma d_planar_gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : DPlanar => Real.exp (-b * ‖x.2‖ ^ 2)) := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) := d_circle_prob
  have hi : Integrable (fun _ : Torus1 => (1 : ℝ)) := integrable_const _
  have h := hi.mul_prod (d_gauss_int hb)
  simp only [one_mul] at h
  change Integrable (fun x : Torus1 × Vec3 => Real.exp (-b * ‖x.2‖ ^ 2))
    ((volume : Measure Torus1).prod (volume : Measure Vec3))
  exact h

private lemma d_poly_gauss {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ v : Vec3, ang v ^ (12 : ℝ) * Real.exp (-b * ‖v‖ ^ 2) ≤ B := by
  refine ⟨(6 / b) ^ 6 * Real.exp b, by positivity, ?_⟩
  intro v
  let z := b * (1 + ‖v‖ ^ 2) / 6
  have hz : 0 ≤ z := by unfold z; positivity
  have h : 1 + ‖v‖ ^ 2 ≤ (6 / b) * Real.exp z := by
    calc
      _ = (6 / b) * z := by
        unfold z
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z))
        (by positivity)
  have he : Real.exp z ^ 6 = Real.exp (b * (1 + ‖v‖ ^ 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold z
    push_cast
    ring
  have hp : ang v ^ (12 : ℝ) = (1 + ‖v‖ ^ 2) ^ 6 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show ang v ^ (12 : ℕ) = (ang v ^ 2) ^ 6 by ring, ang_sq]
  rw [hp]
  calc
    _ ≤ ((6 / b) * Real.exp z) ^ 6 * Real.exp (-b * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 6)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, he, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma d_gauss_weighted_bound {X : Type*} [MeasureSpace X]
    (v : X → Vec3) (f : X → ℝ) {A b B : ℝ}
    (hA : 0 ≤ A)
    (hB : ∀ w : Vec3, ang w ^ (12 : ℝ) * Real.exp (-b * ‖w‖ ^ 2) ≤ B)
    (hf : ∀ᵐ x ∂volume, |f x| ≤ A * Real.exp (-b * ‖v x‖ ^ 2)) :
    essSup (fun x => ENNReal.ofReal (ang (v x) ^ (12 : ℝ) * |f x|)) volume ≤
      ENNReal.ofReal (A * B) := by
  refine essSup_le_of_ae_le
    (f := fun x => ENNReal.ofReal (ang (v x) ^ (12 : ℝ) * |f x|))
    (μ := volume) (ENNReal.ofReal (A * B)) ?_
  filter_upwards [hf] with x hx
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ang (v x) ^ (12 : ℝ) * (A * Real.exp (-b * ‖v x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (ang_pos _).le _)
    _ = A * (ang (v x) ^ (12 : ℝ) * Real.exp (-b * ‖v x‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) hA

private lemma d_weight_int {f : DPlanar → ℝ} (hf : Measurable f)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (h : ∀ᵐ x ∂volume, |f x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Integrable (fun x : DPlanar => ang x.2 ^ 2 * |f x|) := by
  obtain ⟨B, hB, hpoly⟩ := d_poly_gauss (show 0 < b / 2 by positivity)
  have hm : Measurable (fun x : DPlanar => ang x.2 ^ 2 * |f x|) := by
    simp_rw [ang_sq]
    fun_prop
  apply ((d_planar_gauss_int (show 0 < b / 2 by positivity)).const_mul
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

private lemma d_scaled_datum
    {a A b : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : 0 < b)
    {u : Vec3} {temp : ℝ} {r : DPlanar → ℝ} {f : DPath}
    (hr : PlanarDatum 12 r 1 u temp)
    (hf : IsMildPlanarSol 12 f)
    (he : f 0 = fun x => a * r x)
    (hgauss : ∀ᵐ x ∂volume, f 0 x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    PlanarDatum 12 (f 0) a u temp := by
  obtain ⟨B, _, hB⟩ := d_poly_gauss hb
  have hfinite : weightedSupENN1D 12 (f 0) < ⊤ := by
    apply lt_of_le_of_lt
      (d_gauss_weighted_bound Prod.snd (f 0) hA.le hB ?_)
      ENNReal.ofReal_lt_top
    filter_upwards [hgauss] with x hx
    simpa only [abs_of_nonneg (hf.nonneg 0 le_rfl x)] using hx
  refine ⟨hr.hp, d_slice hf 0, hf.nonneg 0 le_rfl, ha, hr.htemp,
    hfinite, ?_, ?_, ?_⟩
  · rw [he]
    unfold mass1D
    rw [integral_const_mul]
    change a * mass1D r = a
    rw [hr.eq_mass, mul_one]
  · rw [he]
    unfold momentum1D
    simp_rw [mul_smul, integral_smul]
    change a • momentum1D r = a • u
    rw [hr.eq_momentum, one_smul]
  · rw [he]
    unfold energy1D
    have h (x : DPlanar) : ‖x.2‖ ^ 2 * (a * r x) = a * (‖x.2‖ ^ 2 * r x) := by
      ring
    simp_rw [h, integral_const_mul]
    change a * energy1D r = _
    rw [hr.eq_energy, one_mul]

private def d_path_lift (f : DPath) (t : ℝ) : DPhase → ℝ :=
  liftPlanar (f t)

private lemma d_path_meas {f : DPath} (hf : IsMildPlanarSol 12 f) :
    Measurable (Function.uncurry (d_path_lift f)) := by
  exact hf.meas.comp (measurable_fst.prodMk (d_proj_mp.measurable.comp measurable_snd))

private lemma d_path_eq {f : DPath} (hf : IsMildPlanarSol 12 f) :
    ∀ᵐ x : DPhase ∂volume, ∀ t ≥ 0,
      d_path_lift f t (shift3D t x) = d_path_lift f 0 x +
        ∫ s in (0 : ℝ)..t, Q (fun w =>
          d_path_lift f s ((shift3D s x).1, w)) x.2 := by
  filter_upwards [d_proj_mp.quasiMeasurePreserving.ae hf.mild_eq] with x hx
  intro t ht
  exact (hx t ht).2

set_option maxHeartbeats 1600000 in
private lemma d_planar_stability
    (hZ4 : ZhuGainLossZ4) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ R : ℝ, ∀ (f g : DPath),
      IsMildPlanarSol 12 f → IsMildPlanarSol 12 g →
      (∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
      (∀ t ≥ 0, ∀ᵐ x ∂volume, g t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
      ∀ t ≥ 0, (∫ x, |f t x - g t x|) ≤
        Real.exp (R * t) * ∫ x : DPlanar, ang x.2 ^ 2 * |f 0 x - g 0 x| := by
  obtain ⟨B, hB, hpoly⟩ := d_poly_gauss hb
  obtain ⟨Cq, _, hstab⟩ := lem_L1stab hZ4 12 (by norm_num)
  let P := A * B
  have hP : 0 ≤ P := mul_nonneg hA.le hB.le
  have hsup (f : DPath) (hf : IsMildPlanarSol 12 f)
      (hbd : ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
      (t : ℝ) (ht : 0 ≤ t) :
      weightedSupENN3D 12 (d_path_lift f t) ≤ ENNReal.ofReal P := by
    apply d_gauss_weighted_bound Prod.snd (d_path_lift f t) hA.le hpoly
    filter_upwards [d_proj_mp.quasiMeasurePreserving.ae (hbd t ht)] with x hx
    rw [abs_of_nonneg (show 0 ≤ d_path_lift f t x from hf.nonneg t ht (d_proj x))]
    exact hx
  refine ⟨Cq * P, ?_⟩
  intro f g hf hg hfb hgb t ht
  let W (s : ℝ) (x : DPlanar) := ang x.2 ^ 2 * |f s x - g s x|
  have hW (s : ℝ) : Measurable (W s) := by
    have hfs := d_slice hf s
    have hgs := d_slice hg s
    unfold W
    simp_rw [ang_sq]
    fun_prop
  have hI (s : ℝ) :
      (∫ x : DPhase, ang x.2 ^ 2 *
        |d_path_lift f s x - d_path_lift g s x|) = ∫ y, W s y :=
    d_lift_integral (W s) (hW s)
  have h := hstab t P ht hP (d_path_lift f) (d_path_lift g)
    (d_path_meas hf) (d_path_meas hg)
    (fun s hs x => ⟨hf.nonneg s hs.1 (d_proj x), hg.nonneg s hs.1 (d_proj x)⟩)
    (fun s hs => ⟨hsup f hf hfb s hs.1, hsup g hg hgb s hs.1⟩)
    (by
      filter_upwards [d_path_eq hf, d_path_eq hg] with x hx hy
      intro s hs
      exact ⟨hx s hs.1, hy s hs.1⟩)
    t ⟨ht, le_rfl⟩
  rw [hI t, hI 0] at h
  have hi : Integrable (W t) := by
    apply d_weight_int ((d_slice hf t).sub (d_slice hg t))
      (add_nonneg hA.le hA.le) hb
    filter_upwards [hfb t ht, hgb t ht] with x hx hy
    have hs := abs_sub_le (f t x) 0 (g t x)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hf.nonneg t ht x),
      abs_of_nonneg (hg.nonneg t ht x)] at hs
    rw [add_mul]
    exact hs.trans (add_le_add hx hy)
  refine le_trans (d_integral_mono_nonneg (fun _ => abs_nonneg _) hi ?_) h
  intro x
  have hw : 1 ≤ ang x.2 ^ 2 := one_le_pow₀ (one_le_ang _)
  exact le_mul_of_one_le_left (abs_nonneg _) hw

private lemma d_maxwellian_tail {a temp : ℝ} (ha : 0 < a)
    (htemp : 0 < temp) (u : Vec3) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ v, maxwellian a u temp v ≤ L * Real.exp (-c * ‖v‖ ^ 2) := by
  let c := 1 / (4 * temp)
  let D := a * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * Real.exp (‖u‖ ^ 2 / (2 * temp)), c,
    by positivity, by unfold c; positivity, ?_⟩
  intro v
  have hn : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa using norm_add_le (v - u) u
  have hs := pow_le_pow_left₀ (norm_nonneg v) hn 2
  have hs' : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖)]
  change D * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) ≤
    D * Real.exp (‖u‖ ^ 2 / (2 * temp)) * Real.exp (-c * ‖v‖ ^ 2)
  rw [mul_assoc D (Real.exp _) (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply Real.exp_le_exp.mpr
  unfold c
  field_simp
  linarith

set_option maxHeartbeats 1600000 in
private lemma d_planar_decay
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {a A b temp : ℝ} {u : Vec3} {f : DPath}
    (hA : 0 < A) (hb : 0 < b)
    (hf : IsMildPlanarSol 12 f) (hd : PlanarDatum 12 (f 0) a u temp)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    let M := fun x : DPlanar => maxwellian a u temp x.2
    mass1D M = a ∧
      ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
        ∀ t ≥ 0, (∫ x, |f t x - M x|) ≤ C * Real.exp (-lam * t) := by
  let M := fun x : DPlanar => maxwellian a u temp x.2
  have hM : Measurable M := by
    unfold M maxwellian
    fun_prop
  have hMp (x : DPlanar) : 0 < M x := maxwellian_pos hd.hm0 hd.htemp _ _
  obtain ⟨L, c, hL, hc, htail⟩ := d_maxwellian_tail hd.hm0 hd.htemp u
  let d := min b c
  have hdpos : 0 < d := lt_min hb hc
  have hMi : Integrable M := by
    apply ((d_planar_gauss_int hc).const_mul L).mono' hM.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hMp x)]
    exact htail x.2
  have hrough (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ x ∂volume, |f t x - M x| ≤ (A + L) * Real.exp (-d * ‖x.2‖ ^ 2) := by
    filter_upwards [hgauss t ht] with x hx
    have hs := abs_sub_le (f t x) 0 (M x)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hf.nonneg t ht x),
      abs_of_pos (hMp x)] at hs
    have he (r : ℝ) (hr : d ≤ r) :
        Real.exp (-r * ‖x.2‖ ^ 2) ≤ Real.exp (-d * ‖x.2‖ ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (sq_nonneg _))
    rw [add_mul]
    exact hs.trans (add_le_add
      (hx.trans (mul_le_mul_of_nonneg_left (he b (min_le_left _ _)) hA.le))
      ((htail x.2).trans (mul_le_mul_of_nonneg_left (he c (min_le_right _ _)) hL.le)))
  obtain ⟨lam, hlam, hB⟩ := thm_B_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3
    12 a u temp hd.hp hd.hm0 hd.htemp
  obtain ⟨C, hC, hdec⟩ := hB f hf hd
  obtain ⟨B, _, hpoly⟩ := d_poly_gauss hdpos
  have hfine (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ x ∂volume, |f t x - M x| ≤ C * Real.exp (-lam * t) := by
    let F (x : DPlanar) := ENNReal.ofReal (ang x.2 ^ (12 : ℝ) * |f t x - M x|)
    have htop : essSup F volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (d_gauss_weighted_bound Prod.snd (fun x => f t x - M x)
          (add_nonneg hA.le hL.le) hpoly (hrough t ht))
    have hae : ∀ᵐ x ∂volume, F x ≤ essSup F volume := by
      first
      | exact ENNReal.ae_le_essSup F
      | exact ae_le_essSup F
    filter_upwards [hae] with x hx
    have h := ENNReal.toReal_mono htop hx
    unfold F at h
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (abs_nonneg _))] at h
    have hp : 1 ≤ ang x.2 ^ (12 : ℝ) :=
      Real.one_le_rpow (one_le_ang _) (by norm_num)
    exact (le_mul_of_one_le_left (abs_nonneg _) hp).trans
      (h.trans (hdec t ht))
  let W (x : DPlanar) := Real.exp (-(d / 2) * ‖x.2‖ ^ 2)
  have hWi : Integrable W := d_planar_gauss_int (by positivity)
  have hW : 0 ≤ ∫ x, W x := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let K := (C + (A + L)) * (∫ x, W x) + 1
  have hK : 0 < K := by unfold K; positivity
  have hrate (t : ℝ) (ht : 0 ≤ t) :
      (∫ x, |f t x - M x|) ≤ K * Real.exp (-(lam / 2) * t) := by
    let U := Real.exp (-(lam / 2) * t)
    have hU : 0 < U := Real.exp_pos _
    have hfi : Integrable (f t) := by
      apply ((d_planar_gauss_int hb).const_mul A).mono'
        (d_slice hf t).aestronglyMeasurable
      filter_upwards [hgauss t ht] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t ht x)] using hx
    calc
      _ ≤ ∫ x, ((C + (A + L)) * U) * W x := by
        apply integral_mono_ae (hfi.sub hMi).abs (hWi.const_mul _)
        filter_upwards [hfine t ht, hrough t ht] with x hx hy
        have hw : 0 < W x := Real.exp_pos _
        have hu : Real.exp (-lam * t) = U * U := by
          unfold U
          rw [← Real.exp_add]
          congr 1
          ring
        have hv : Real.exp (-d * ‖x.2‖ ^ 2) = W x * W x := by
          unfold W
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hu] at hx
        rw [hv] at hy
        change |f t x - M x| ≤ (C + (A + L)) * U * W x
        rw [mul_assoc]
        rcases le_total U (W x) with h | h
        · exact hx.trans (mul_le_mul
            (le_add_of_nonneg_right (add_nonneg hA.le hL.le))
            (mul_le_mul_of_nonneg_left h hU.le)
            (mul_nonneg hU.le hU.le) (by positivity))
        · exact hy.trans (mul_le_mul
            (le_add_of_nonneg_left hC.le)
            (mul_le_mul_of_nonneg_right h hw.le)
            (mul_nonneg hw.le hw.le) (by positivity))
      _ ≤ _ := by
        rw [integral_const_mul]
        change (C + (A + L)) * U * (∫ x, W x) ≤ K * U
        unfold K
        linarith
  refine ⟨?_, K, lam / 2, hK, by positivity, hrate⟩
  have hlim : Tendsto (fun t : ℝ => K * Real.exp (-(lam / 2) * t))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -(lam / 2) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    have he : Tendsto (fun t : ℝ => Real.exp (-(lam / 2) * t))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ht
    have h := (tendsto_const_nhds (x := K)).mul he
    rw [mul_zero] at h
    exact h
  have hzero : |a - mass1D M| ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hm := ((lem_H hZ4 hf hd).1 t ht).1
    have hfi : Integrable (f t) := by
      by_contra hi
      unfold mass1D at hm
      rw [integral_undef hi] at hm
      exact hd.hm0.ne hm
    calc
      _ = |(∫ x, f t x) - ∫ x, M x| := by rw [← hm]; rfl
      _ ≤ ∫ x, |f t x - M x| := by
        rw [← integral_sub hfi hMi]
        exact abs_integral_le_integral_abs
      _ ≤ _ := hrate t ht
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))).symm

open MeasureTheory.Measure in
private lemma d_translate_mp (y : Torus1) (u : Vec3) :
    MeasurePreserving
      (fun x : DPlanar => (x.1 + y, x.2 + u)) volume volume := by
  have hx : MeasurePreserving (fun x : Torus1 => x + y) volume volume :=
    measurePreserving_add_right volume y
  have hv : MeasurePreserving (fun v : Vec3 => v + u) volume volume :=
    measurePreserving_add_right volume u
  first
  | exact hx.prod hv
  | exact hx.prodMap hv

private lemma d_translate_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Vec3) (g : DPlanar → E) (hg : Integrable g) :
    (∫ x : DPlanar, g (x.1 + 0, x.2 + u)) = ∫ x, g x := by
  have hp := d_translate_mp 0 u
  have hm : AEStronglyMeasurable g
      (Measure.map (fun x : DPlanar => (x.1 + 0, x.2 + u)) volume) := by
    rw [hp.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

private lemma d_gauss_weaken {A B b c : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hcb : c ≤ b) (v : Vec3) :
    A * Real.exp (-b * ‖v‖ ^ 2) ≤ B * Real.exp (-c * ‖v‖ ^ 2) := by
  have he : Real.exp (-b * ‖v‖ ^ 2) ≤ Real.exp (-c * ‖v‖ ^ 2) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hcb) (sq_nonneg _))
  exact mul_le_mul hAB he (Real.exp_pos _).le (hA.trans hAB)

private lemma d_gauss_translate {A b : ℝ}
    (hA : 0 ≤ A) (hb : 0 < b) (y : Torus1) (u : Vec3)
    {g : DPlanar → ℝ}
    (hg : ∀ᵐ x ∂volume, g x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    ∀ᵐ x : DPlanar ∂volume,
      g (x.1 + y, x.2 + u) ≤
        (A * Real.exp (b * ‖u‖ ^ 2)) * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
  filter_upwards [(d_translate_mp y u).quasiMeasurePreserving.ae hg] with x hx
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

open MeasureTheory.Measure in
private lemma d_Q_translate (u : Vec3) (g : Vec3 → ℝ) (v : Vec3) :
    Q (fun w => g (w + u)) v = Q g (v + u) := by
  have hmid (w : Vec3) :
      (1 / 2 : ℝ) • (v + u + (w + u)) =
        (1 / 2 : ℝ) • (v + w) + u := by
    rw [add_add_add_comm v u w u, ← two_smul ℝ u, smul_add, smul_smul]
    norm_num
  have hv (w σ : Vec3) :
      vPost (v + u) (w + u) σ = vPost v w σ + u := by
    unfold vPost
    rw [hmid, add_sub_add_right_eq_sub, add_right_comm]
  have hw (w σ : Vec3) :
      wPost (v + u) (w + u) σ = wPost v w σ + u := by
    unfold wPost
    rw [hmid, add_sub_add_right_eq_sub]
    simp only [sub_eq_add_neg, add_right_comm]
  have hp :
      Qplus (fun w => g (w + u)) (fun w => g (w + u)) v =
        Qplus g g (v + u) := by
    unfold Qplus
    conv_rhs =>
      rw [← integral_add_right_eq_self (μ := volume) _ u]
    simp only [add_sub_add_right_eq_sub, hv, hw]
  have hn : nu (fun w => g (w + u)) v = nu g (v + u) := by
    unfold nu
    conv_rhs =>
      rw [← integral_add_right_eq_self (μ := volume) _ u]
    simp only [add_sub_add_right_eq_sub]
  unfold Q
  rw [hp, hn]

private lemma d_energy_int
    {r : DPlanar → ℝ} {a temp : ℝ} {u : Vec3}
    (hr : PlanarDatum 12 r a u temp) :
    Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * r x) := by
  by_contra hi
  have he := hr.eq_energy
  unfold energy1D at he
  rw [integral_undef hi] at he
  have ha := hr.hm0
  have ht := hr.htemp
  have hp : 0 < a * (‖u‖ ^ 2 + 3 * temp) := by positivity
  exact hp.ne he

set_option maxHeartbeats 1600000 in
private lemma d_centered_datum
    {a A b temp : ℝ} {u : Vec3} {r : DPlanar → ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b)
    (hr : PlanarDatum 12 r 1 u temp)
    (hbd : ∀ᵐ x : DPlanar ∂volume,
      a * r (x.1 + 0, x.2 + u) ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    PlanarDatum 12 (fun x : DPlanar => a * r (x.1 + 0, x.2 + u))
      a 0 temp := by
  let z : DPlanar → ℝ := fun x => a * r (x.1 + 0, x.2 + u)
  have hzm : Measurable z :=
    measurable_const.mul (hr.meas.comp (d_translate_mp 0 u).measurable)
  have hzp (x : DPlanar) : 0 ≤ z x :=
    mul_nonneg ha.le (hr.nonneg _)
  obtain ⟨B, _, hB⟩ := d_poly_gauss hb
  have hfin : weightedSupENN1D 12 z < ⊤ := by
    apply lt_of_le_of_lt
      (d_gauss_weighted_bound Prod.snd z hA.le hB ?_)
      ENNReal.ofReal_lt_top
    filter_upwards [hbd] with x hx
    rw [abs_of_nonneg (hzp x)]
    exact hx
  have hi : Integrable r := d_int_of_mass hr.eq_mass
  have hei := d_energy_int hr
  let V : DPlanar → Vec3 := fun x => r x • x.2
  let U : DPlanar → Vec3 := fun x => r x • u
  have hV : Integrable V := by
    have hm : Measurable V := hr.meas.smul measurable_snd
    apply (hei.add hi).mono' hm.aestronglyMeasurable
    filter_upwards with x
    change ‖r x • x.2‖ ≤ ‖x.2‖ ^ 2 * r x + r x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.nonneg x)]
    have hn : ‖x.2‖ ≤ ‖x.2‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖x.2‖ - 1)]
    have h := mul_le_mul_of_nonneg_right hn (hr.nonneg x)
    linarith
  have hU : Integrable U := hi.smul_const u
  have hmom : (∫ x, V x - U x) = 0 := by
    rw [integral_sub hV hU]
    change momentum1D r - (∫ x, r x • u) = 0
    rw [integral_smul_const, hr.eq_momentum]
    change (1 : ℝ) • u - mass1D r • u = 0
    rw [hr.eq_mass, sub_self]
  let L := innerSL ℝ u
  have hL : Integrable (fun x => L (V x)) := L.integrable_comp hV
  let E : DPlanar → ℝ := fun x => ‖x.2 - u‖ ^ 2 * r x
  have hE (x : DPlanar) :
      E x = (‖x.2‖ ^ 2 * r x + ‖u‖ ^ 2 * r x) - 2 * L (V x) := by
    change ‖x.2 - u‖ ^ 2 * r x =
      (‖x.2‖ ^ 2 * r x + ‖u‖ ^ 2 * r x) -
        2 * inner ℝ u (r x • x.2)
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u x.2]
    ring
  have hEi : Integrable E := by
    have he : E = fun x : DPlanar =>
        (‖x.2‖ ^ 2 * r x + ‖u‖ ^ 2 * r x) - 2 * L (V x) :=
      funext hE
    rw [he]
    exact (hei.add (hi.const_mul _)).sub (hL.const_mul _)
  have hEt : (∫ x, E x) = 3 * temp := by
    simp_rw [hE]
    have hsum : Integrable (fun x : DPlanar =>
        ‖x.2‖ ^ 2 * r x + ‖u‖ ^ 2 * r x) :=
      hei.add (hi.const_mul (‖u‖ ^ 2))
    have hlin : Integrable (fun x : DPlanar => 2 * L (V x)) :=
      hL.const_mul 2
    rw [integral_sub hsum hlin,
      integral_add hei (hi.const_mul (‖u‖ ^ 2)), integral_const_mul,
      integral_const_mul, L.integral_comp_comm hV]
    change energy1D r + ‖u‖ ^ 2 * mass1D r -
      2 * L (momentum1D r) = 3 * temp
    rw [hr.eq_energy, hr.eq_mass, hr.eq_momentum, one_smul]
    change 1 * (‖u‖ ^ 2 + 3 * temp) + ‖u‖ ^ 2 * 1 -
      2 * inner ℝ u u = 3 * temp
    rw [real_inner_self_eq_norm_sq]
    ring
  refine ⟨hr.hp, hzm, hzp, ha, hr.htemp, hfin, ?_, ?_, ?_⟩
  · unfold mass1D
    rw [integral_const_mul, d_translate_integral u r hi]
    change a * mass1D r = a
    rw [hr.eq_mass, mul_one]
  · unfold momentum1D
    have he (x : DPlanar) :
        (a * r (x.1 + 0, x.2 + u)) • x.2 =
          a • (V (x.1 + 0, x.2 + u) - U (x.1 + 0, x.2 + u)) := by
      simp only [V, U, ← smul_sub, add_sub_cancel_right, mul_smul]
    simp_rw [he]
    rw [integral_smul, d_translate_integral u (fun x => V x - U x)
      (hV.sub hU), hmom]
  · unfold energy1D
    have he (x : DPlanar) :
        ‖x.2‖ ^ 2 * (a * r (x.1 + 0, x.2 + u)) =
          a * E (x.1 + 0, x.2 + u) := by
      simp only [E, add_sub_cancel_right]
      ring
    simp_rw [he]
    rw [integral_const_mul, d_translate_integral u E hEi, hEt]
    simp

set_option maxHeartbeats 1600000 in
private lemma d_shift_solution
    {f : DPath} {A b : ℝ}
    (hf : IsMildPlanarSol 12 f) (hA : 0 < A) (hb : 0 < b)
    (hfg : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
    (u : Vec3) :
    IsMildPlanarSol 12 (galileanShift1D u f) ∧
      ∀ t ≥ 0, ∀ᵐ x : DPlanar ∂volume,
        galileanShift1D u f t x ≤
          (A * Real.exp (b * ‖u‖ ^ 2)) *
            Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
  let g := galileanShift1D u f
  let B := A * Real.exp (b * ‖u‖ ^ 2)
  have hB : 0 < B := mul_pos hA (Real.exp_pos _)
  have hgg (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ x ∂volume, g t x ≤ B * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) :=
    d_gauss_translate hA.le hb ((t * u 0 : ℝ) : Torus1) u (hfg t ht)
  have hgp (t : ℝ) (ht : 0 ≤ t) (x : DPlanar) : 0 ≤ g t x :=
    hf.nonneg t ht _
  refine ⟨⟨?_, hgp, ?_, ?_⟩, hgg⟩
  · let p : ℝ × DPlanar → ℝ × DPlanar :=
      fun x => (x.1, x.2.1 + ((x.1 * u 0 : ℝ) : Torus1), x.2.2 + u)
    have hc : Continuous (fun r : ℝ => (r : Torus1)) := by
      first
      | fun_prop
      | exact continuous_quotient_mk'
      | exact AddCircle.continuous_mk' _
    have hp : Continuous p := by
      have hq : Continuous (fun x : ℝ × DPlanar =>
          ((x.1 * u 0 : ℝ) : Torus1)) :=
        hc.comp (continuous_fst.mul continuous_const)
      exact continuous_fst.prodMk
        ((continuous_snd.fst.add hq).prodMk
          (continuous_snd.snd.add continuous_const))
    exact hf.meas.comp hp.measurable
  · intro T hT
    obtain ⟨D, hD, hpoly⟩ := d_poly_gauss (show 0 < b / 2 by positivity)
    refine ⟨B * D, mul_nonneg hB.le hD.le, ?_⟩
    intro t ht
    apply d_gauss_weighted_bound Prod.snd (g t) hB.le hpoly
    filter_upwards [hgg t ht.1] with x hx
    rw [abs_of_nonneg (hgp t ht.1 x)]
    exact hx
  · filter_upwards [(d_translate_mp 0 u).quasiMeasurePreserving.ae hf.mild_eq]
      with x hx
    let y : DPlanar := (x.1 + 0, x.2 + u)
    have hshift (s : ℝ) :
        (shift1D s x).1 + ((s * u 0 : ℝ) : Torus1) =
          (shift1D s y).1 := by
      change x.1 + ((s * x.2 0 : ℝ) : Torus1) +
          ((s * u 0 : ℝ) : Torus1) =
        (x.1 + 0) + ((s * (x.2 0 + u 0) : ℝ) : Torus1)
      rw [add_zero, mul_add, AddCircle.coe_add, add_assoc]
    have hQ (s : ℝ) :
        Q (fun w => galileanShift1D u f s ((shift1D s x).1, w)) x.2 =
          Q (fun w => f s ((shift1D s y).1, w)) y.2 := by
      change Q (fun w =>
        f s ((shift1D s x).1 + ((s * u 0 : ℝ) : Torus1), w + u)) x.2 = _
      rw [hshift s]
      exact d_Q_translate u (fun w => f s ((shift1D s y).1, w)) x.2
    have he (t : ℝ) :
        galileanShift1D u f t (shift1D t x) = f t (shift1D t y) := by
      change f t ((shift1D t x).1 + ((t * u 0 : ℝ) : Torus1), x.2 + u) = _
      rw [hshift t]
      rfl
    have he0 : galileanShift1D u f 0 x = f 0 y := by
      simp [galileanShift1D, y]
    intro t ht
    simp_rw [hQ]
    rw [he, he0]
    exact hx t ht

set_option maxHeartbeats 1600000 in
private lemma d_zero_entropy
    (a A b temp : ℝ) (ha : 0 < a) (hA : 0 < A)
    (hb : 0 < b) (htemp : 0 < temp) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ r : DPlanar → ℝ, PlanarDatum 12 r a 0 temp →
        (∀ᵐ x ∂volume, r x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
        relEntropy1D r (maxwellian a 0 temp) ≤ H := by
  let c := 1 / (2 * temp)
  let D := a * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  let L := |Real.log A - Real.log D|
  let W : DPlanar → ℝ := fun x => Real.exp (-c * ‖x.2‖ ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 < D := by unfold D; positivity
  have hWi : Integrable W := d_planar_gauss_int hc
  have hM (x : DPlanar) :
      maxwellian a 0 temp x.2 = D * W x := by
    unfold maxwellian D W c
    rw [sub_zero]
    congr 2
    ring
  let R := L * a + c * (a * (‖(0 : Vec3)‖ ^ 2 + 3 * temp)) +
    D * ∫ x, W x
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro r hr hrg
  have hi : Integrable r := by
    by_contra h
    have hm := hr.eq_mass
    unfold mass1D at hm
    rw [integral_undef h] at hm
    exact ha.ne hm
  have hei := d_energy_int hr
  let S : DPlanar → ℝ := fun x =>
    r x * Real.log (r x / maxwellian a 0 temp x.2) - r x +
      maxwellian a 0 temp x.2
  let U : DPlanar → ℝ := fun x =>
    (L * r x + c * (‖x.2‖ ^ 2 * r x)) + D * W x
  have hUi : Integrable U :=
    ((hi.const_mul L).add (hei.const_mul c)).add (hWi.const_mul D)
  have hUt : (∫ x, U x) = R := by
    unfold U
    have hsum : Integrable (fun x : DPlanar =>
        L * r x + c * (‖x.2‖ ^ 2 * r x)) :=
      (hi.const_mul L).add (hei.const_mul c)
    rw [integral_add hsum (hWi.const_mul D),
      integral_add (hi.const_mul L) (hei.const_mul c),
      integral_const_mul, integral_const_mul, integral_const_mul]
    change L * mass1D r + c * energy1D r + D * (∫ x, W x) = R
    rw [hr.eq_mass, hr.eq_energy]
  change (∫ x, S x) ≤ _
  by_cases hSi : Integrable S
  · refine le_trans ?_ (le_max_left R 0)
    rw [← hUt]
    apply integral_mono_ae hSi hUi
    filter_upwards [hrg] with x hx
    have hrp := hr.nonneg x
    have hA' : r x ≤ A := by
      have he : Real.exp (-b * ‖x.2‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
      exact hx.trans (mul_le_of_le_one_right hA.le he)
    change r x * Real.log (r x / maxwellian a 0 temp x.2) - r x +
      maxwellian a 0 temp x.2 ≤
        (L * r x + c * (‖x.2‖ ^ 2 * r x)) + D * W x
    rw [hM]
    by_cases hz : r x = 0
    · simp [hz]
    have hp : 0 < r x := lt_of_le_of_ne hrp (Ne.symm hz)
    have hWp : 0 < W x := Real.exp_pos _
    have hl : Real.log (r x / (D * W x)) ≤ L + c * ‖x.2‖ ^ 2 := by
      rw [Real.log_div hz (mul_pos hD hWp).ne',
        Real.log_mul hD.ne' hWp.ne']
      change Real.log (r x) -
        (Real.log D + Real.log (Real.exp (-c * ‖x.2‖ ^ 2))) ≤ _
      rw [Real.log_exp]
      have hlog := Real.log_le_log hp hA'
      have hab : Real.log A - Real.log D ≤ L := le_abs_self _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hl hrp
    linarith
  · rw [integral_undef hSi]
    exact le_max_right _ _

private lemma d_ang_pow_twelve (v : Vec3) :
    ang v ^ (12 : ℝ) = ang v ^ (12 : ℕ) := by
  rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma d_first_gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Vec3 => (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)) := by
  obtain ⟨B, hB, hp⟩ := d_poly_gauss (show 0 < b / 2 by positivity)
  have hm : Measurable (fun w : Vec3 =>
      (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)) := by fun_prop
  apply ((d_gauss_int (show 0 < b / 2 by positivity)).const_mul
    (2 * B)).mono' hm.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2))]
  have hw : ang w ≤ ang w ^ (12 : ℝ) := by
    rw [d_ang_pow_twelve]
    simpa only [pow_one] using
      (pow_le_pow_right₀ (one_le_ang w) (by decide : (1 : ℕ) ≤ 12))
  have hw' : 1 + ‖w‖ ≤ 2 * ang w ^ (12 : ℝ) := by
    linarith [one_le_ang w, norm_le_ang w]
  calc
    _ ≤ 2 * ang w ^ (12 : ℝ) * Real.exp (-b * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
    _ = 2 * (ang w ^ (12 : ℝ) * Real.exp (-(b / 2) * ‖w‖ ^ 2)) *
        Real.exp (-(b / 2) * ‖w‖ ^ 2) := by
      rw [show -b * ‖w‖ ^ 2 =
        -(b / 2) * ‖w‖ ^ 2 + -(b / 2) * ‖w‖ ^ 2 by ring,
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp w) (by norm_num)) (Real.exp_pos _).le

set_option maxHeartbeats 2400000 in
private lemma d_gauss_gain_error {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B D c : ℝ), 0 ≤ B → 0 ≤ D → b ≤ c →
        ∀ (g h : Vec3 → ℝ), Measurable g → Measurable h →
          (∀ w, 0 ≤ h w) → (∀ w, h w ≤ g w) →
          (∀ w, g w ≤ B * Real.exp (-c * ‖w‖ ^ 2)) →
          (∀ w, g w - h w ≤ D * Real.exp (-c * ‖w‖ ^ 2)) →
          ∀ v : Vec3, nu h v ≤ nu g v ∧
            Qplus g g v ≤ Qplus h h v +
              2 * B * D * (ang v * Real.exp (-c * ‖v‖ ^ 2)) * C := by
  let J : Vec3 → ℝ := fun w => (1 + ‖w‖) * Real.exp (-b * ‖w‖ ^ 2)
  have hJi : Integrable J := d_first_gauss_int hb
  have hJp (w : Vec3) : 0 ≤ J w := by unfold J; positivity
  have hJ : 0 ≤ ∫ w, J w := integral_nonneg hJp
  refine ⟨(∫ w, J w) + 1, by positivity, ?_⟩
  intro B D c hB hD hc g h hgm hhm hhp hhg hgb hdiff v
  have hgp (w : Vec3) : 0 ≤ g w := (hhp w).trans (hhg w)
  have hhb (w : Vec3) : h w ≤ B * Real.exp (-c * ‖w‖ ^ 2) :=
    (hhg w).trans (hgb w)
  have ha := ang_pos v
  have hdist (w : Vec3) : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
    have ht := norm_sub_le v w
    have hm := mul_le_mul_of_nonneg_right (one_le_ang v) (norm_nonneg w)
    linarith [norm_le_ang v]
  have hexp (w : Vec3) :
      Real.exp (-c * ‖w‖ ^ 2) ≤ Real.exp (-b * ‖w‖ ^ 2) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _))
  have hkernel (w : Vec3) :
      ‖v - w‖ * Real.exp (-c * ‖w‖ ^ 2) ≤ ang v * J w := by
    unfold J
    rw [← mul_assoc]
    exact mul_le_mul (hdist w) (hexp w) (Real.exp_pos _).le
      (mul_nonneg ha.le (by positivity))
  have hnu : Integrable (fun w : Vec3 => ‖v - w‖ * g w) := by
    have hm : Measurable (fun w : Vec3 => ‖v - w‖ * g w) := by fun_prop
    apply (hJi.const_mul (B * ang v)).mono' hm.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hgp w))]
    calc
      _ ≤ ‖v - w‖ * (B * Real.exp (-c * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hgb w) (norm_nonneg _)
      _ = B * (‖v - w‖ * Real.exp (-c * ‖w‖ ^ 2)) := by ring
      _ ≤ B * (ang v * J w) := mul_le_mul_of_nonneg_left (hkernel w) hB
      _ = _ := by ring
  refine ⟨d_integral_mono_nonneg
    (fun w => mul_nonneg (norm_nonneg (v - w)) (hhp w)) hnu
    (fun w => mul_le_mul_of_nonneg_left (hhg w) (norm_nonneg _)), ?_⟩
  let μ := (volume : Measure Vec3).prod sphereProb
  let L : Vec3 × Sphere2 → ℝ :=
    fun z => (ang v * Real.exp (-c * ‖v‖ ^ 2)) * J z.1
  let F (p : Vec3 → ℝ) (z : Vec3 × Sphere2) :=
    ‖v - z.1‖ * (p (vPost v z.1 z.2.1) * p (wPost v z.1 z.2.1))
  have hJprod : Integrable (fun z : Vec3 × Sphere2 => J z.1) μ := by
    have hi : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb :=
      integrable_const _
    simpa only [mul_one] using hJi.mul_prod hi
  have hLi : Integrable L μ :=
    hJprod.const_mul (ang v * Real.exp (-c * ‖v‖ ^ 2))
  have hLint : (∫ z, L z ∂μ) =
      (ang v * Real.exp (-c * ‖v‖ ^ 2)) * ∫ w, J w := by
    unfold L
    rw [integral_const_mul]
    change _ * (∫ z : Vec3 × Sphere2, J z.1
      ∂(volume : Measure Vec3).prod sphereProb) = _
    rw [integral_prod _ hJprod]
    simp
  have hcross (z : Vec3 × Sphere2) (X Y p q : ℝ)
      (hX : 0 ≤ X) (hY : 0 ≤ Y) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hpx : p ≤ X * Real.exp (-c * ‖vPost v z.1 z.2.1‖ ^ 2))
      (hqy : q ≤ Y * Real.exp (-c * ‖wPost v z.1 z.2.1‖ ^ 2)) :
      ‖v - z.1‖ * (p * q) ≤ X * Y * L z := by
    have he :
        Real.exp (-c * ‖vPost v z.1 z.2.1‖ ^ 2) *
          Real.exp (-c * ‖wPost v z.1 z.2.1‖ ^ 2) =
        Real.exp (-c * ‖v‖ ^ 2) * Real.exp (-c * ‖z.1‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
        norm_sq_vPost_add_wPost v z.1 z.2]
    calc
      _ ≤ ‖v - z.1‖ *
          ((X * Real.exp (-c * ‖vPost v z.1 z.2.1‖ ^ 2)) *
            (Y * Real.exp (-c * ‖wPost v z.1 z.2.1‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpx hqy hq (mul_nonneg hX (Real.exp_pos _).le))
          (norm_nonneg _)
      _ = (X * Y * Real.exp (-c * ‖v‖ ^ 2)) *
          (‖v - z.1‖ * Real.exp (-c * ‖z.1‖ ^ 2)) := by
        rw [mul_mul_mul_comm X _ Y _, he]
        ring
      _ ≤ (X * Y * Real.exp (-c * ‖v‖ ^ 2)) * (ang v * J z.1) :=
        mul_le_mul_of_nonneg_left (hkernel z.1) (by positivity)
      _ = _ := by unfold L; ring
  have hFi (p : Vec3 → ℝ) (hpm : Measurable p)
      (hpp : ∀ w, 0 ≤ p w)
      (hpb : ∀ w, p w ≤ B * Real.exp (-c * ‖w‖ ^ 2)) :
      Integrable (F p) μ := by
    have hm : Measurable (F p) := by
      unfold F vPost wPost
      fun_prop
    apply (hLi.const_mul (B * B)).mono' hm.aestronglyMeasurable
    filter_upwards with z
    have hp : 0 ≤ F p z :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (hpp _) (hpp _))
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact hcross z B B _ _ hB hB (hpp _) (hpp _) (hpb _) (hpb _)
  have hgi := hFi g hgm hgp hgb
  have hhi := hFi h hhm hhp hhb
  have hpoint (z : Vec3 × Sphere2) :
      F g z ≤ F h z + (2 * B * D) * L z := by
    let x := vPost v z.1 z.2.1
    let y := wPost v z.1 z.2.1
    have h₁ := hcross z D B (g x - h x) (g y) hD hB
      (sub_nonneg.mpr (hhg x)) (hgp y) (hdiff x) (hgb y)
    have h₂ := hcross z B D (h x) (g y - h y) hB hD
      (hhp x) (sub_nonneg.mpr (hhg y)) (hhb x) (hdiff y)
    change ‖v - z.1‖ * (g x * g y) ≤
      ‖v - z.1‖ * (h x * h y) + (2 * B * D) * L z
    linarith only [h₁, h₂]
  have hmain := integral_mono hgi (hhi.add (hLi.const_mul (2 * B * D))) hpoint
  have heqg : Qplus g g v = ∫ z, F g z ∂μ :=
    (integral_prod _ hgi).symm
  have heqh : Qplus h h v = ∫ z, F h z ∂μ :=
    (integral_prod _ hhi).symm
  rw [heqg, heqh]
  calc
    _ ≤ ∫ z, F h z + (2 * B * D) * L z ∂μ := hmain
    _ = (∫ z, F h z ∂μ) +
        2 * B * D * (ang v * Real.exp (-c * ‖v‖ ^ 2)) * (∫ w, J w) := by
      rw [integral_add hhi (hLi.const_mul (2 * B * D)),
        integral_const_mul, hLint]
      ring
    _ ≤ _ := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (by positivity)

private noncomputable def d_cmp_weight (d a l t : ℝ) (v : Vec3) : ℝ :=
  Real.exp (l * t) * Real.exp (-(d - a * t) * ‖v‖ ^ 2)

private lemma d_primitive_cont
    (q : ℝ → ℝ) (T : ℝ) (hi : IntegrableOn q (Ioc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, q s) (Icc 0 T) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let F (t : ℝ) := (Iic t).indicator q
  have hq : Integrable q μ := hi
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ s, F t s ∂μ) = ∫ s in (0 : ℝ)..t, q s := by
    have hs : Iic t ∩ Ioc (0 : ℝ) T = Ioc 0 t := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans ht.2⟩
    unfold F μ
    rw [integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hs,
      intervalIntegral.integral_of_le ht.1]
  have hc : Continuous (fun t => ∫ s, F t s ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hne : ∀ᵐ s ∂μ, s ≠ t :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
    have hm (r : ℝ) : Integrable (F r) μ :=
      hq.indicator measurableSet_Iic
    change Tendsto (fun r => ∫ s, F r s ∂μ) (𝓝 t) (𝓝 (∫ s, F t s ∂μ))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖q s‖)
      (Eventually.of_forall (fun r => (hm r).aestronglyMeasurable))
      (Eventually.of_forall (fun r => Eventually.of_forall (fun s => ?_)))
      hq.norm ?_
    · by_cases hs : s ∈ Iic r
      · simp [F, hs]
      · simp [F, hs]
    · filter_upwards [hne] with s hs
      rcases lt_or_gt_of_ne hs with h | h
      · apply tendsto_const_nhds.congr'
        filter_upwards [lt_mem_nhds h] with r hr
        have hr' : s ≤ r := le_of_lt hr
        simp [F, h.le, hr']
      · apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds h] with r hr
        have hr' : ¬s ≤ r := not_le.mpr hr
        simp [F, not_le.mpr h, hr']
  exact hc.continuousOn.congr (fun t ht => (he t ht).symm)

private lemma d_primitive_sub
    {q : ℝ → ℝ} {T a b : ℝ}
    (hi : IntegrableOn q (Ioc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in (0 : ℝ)..b, q s) - (∫ s in (0 : ℝ)..a, q s) =
      ∫ s in Ioc a b, q s := by
  have h₁ : IntervalIntegrable q volume 0 a := by
    refine ⟨hi.mono_set (Ioc_subset_Ioc le_rfl (hab.trans hb)), ?_⟩
    simp [Ioc_eq_empty_of_le ha]
  have h₂ : IntervalIntegrable q volume a b := by
    refine ⟨hi.mono_set (Ioc_subset_Ioc ha hb), ?_⟩
    simp [Ioc_eq_empty_of_le hab]
  have h := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hab] at h
  linarith

private lemma d_integral_const_Ioc (a b c : ℝ) (hab : a ≤ b) :
    (∫ _s in Ioc a b, c) = c * (b - a) := by
  rw [setIntegral_const]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, mul_comm]

set_option maxHeartbeats 3200000 in
private lemma d_scalar_comparison
    (T E : ℝ) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (F q ν : ℝ → ℝ)
    (hzero : F 0 ≤ 0)
    (hi : IntegrableOn q (Ioc 0 T))
    (hνi : IntegrableOn ν (Ioc 0 T))
    (hν : ∀ s ∈ Icc 0 T, 0 ≤ ν s)
    (heq : ∀ t ∈ Icc 0 T, F t = F 0 + ∫ s in (0 : ℝ)..t, q s)
    (hq : ∀ᵐ s ∂volume.restrict (Ioc 0 T), q s ≤ E - F s * ν s) :
    F T ≤ E * ∫ s in Icc 0 T, Real.exp (-(∫ r in Icc s T, ν r)) := by
  let V (t : ℝ) := ∫ s in (0 : ℝ)..t, ν s
  let W (t : ℝ) := Real.exp (V t - V T)
  let J (t : ℝ) := ∫ s in (0 : ℝ)..t, W s
  have hVc : ContinuousOn V (Icc 0 T) := d_primitive_cont ν T hνi
  have hFc : ContinuousOn F (Icc 0 T) :=
    (continuousOn_const.add (d_primitive_cont q T hi)).congr heq
  have hWc : ContinuousOn W (Icc 0 T) := by
    have hs : ContinuousOn (fun s => V s - V T) (Icc 0 T) :=
      hVc.sub continuousOn_const
    exact Real.continuous_exp.comp_continuousOn hs
  have hWi : IntegrableOn W (Ioc 0 T) :=
    (hWc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hJc : ContinuousOn J (Icc 0 T) := d_primitive_cont W T hWi
  have hVsub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      V b - V a = ∫ s in Ioc a b, ν s :=
    d_primitive_sub hνi ha hab hb
  have hVmono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      V a ≤ V b := by
    rw [← sub_nonneg, hVsub a b ha hab hb]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hν s ⟨ha.trans hs.1.le, hs.2.trans hb⟩
  have hV0 : V 0 = 0 := by simp [V]
  have hJ0 : J 0 = 0 := by simp [J]
  have hVp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ V s := by
    rw [← hV0]
    exact hVmono 0 s le_rfl hs.1 hs.2
  have hWp (s : ℝ) : 0 < W s := Real.exp_pos _
  have hWu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : W s ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hVmono s T hs.1 hs.2 le_rfl))
  have hJp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ J s := by
    unfold J
    rw [intervalIntegral.integral_of_le hs.1]
    exact integral_nonneg (fun r => (hWp r).le)
  have hWdiff (a b : ℝ) :
      W b - W a ≤ W b * (V b - V a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (V a - V b))
      (hWp b).le
    have he : W b * Real.exp (V a - V b) = W a := by
      unfold W
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    linarith
  have hstep (δ : ℝ) (hδ : 0 < δ) :
      F T ≤ E * J T + δ * (T + V T) := by
    let P (s : ℝ) := F s * W s - (E * J s + δ * (s + V s))
    have hPc : ContinuousOn P (Icc 0 T) :=
      (hFc.mul hWc).sub ((continuousOn_const.mul hJc).add
        (continuousOn_const.mul (continuousOn_id.add hVc)))
    have hP0 : P 0 ≤ 0 := by
      simp only [P, hJ0, hV0, mul_zero, zero_add, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hzero (hWp _).le
    by_contra h
    have hPT : 0 < P T := by
      have hw : W T = 1 := by simp [W]
      unfold P
      rw [hw, mul_one]
      exact sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hT) hPc
    have hPb : 0 < P b := hPT.trans_le (hmax ⟨hT, le_rfl⟩)
    have hb0 : 0 < b := by
      rcases hb.1.eq_or_lt with he | hlt
      · rw [← he] at hPb
        exact (not_lt_of_ge hP0 hPb).elim
      · exact hlt
    have hFb : 0 < F b := by
      have hp := mul_nonneg hE (hJp b hb)
      have hp' := mul_nonneg hδ.le (add_nonneg hb.1 (hVp b hb))
      have hmul : 0 < F b * W b := by
        unfold P at hPb
        linarith
      exact pos_of_mul_pos_left hmul (hWp b).le
    let L := max 0 (F b - δ / 4)
    have hL : 0 ≤ L := le_max_left _ _
    have hLb : L < F b := max_lt hFb (by linarith)
    have hbL : F b < L + δ / 2 := by
      have hh : F b - δ / 4 ≤ L := le_max_right _ _
      linarith
    have hloc : ∀ᶠ s in 𝓝[Icc (0 : ℝ) T] b,
        L < F s ∧ F s < L + δ / 2 ∧ E * W b - δ / 2 < E * W s := by
      have h₁ := (hFc b hb).eventually (lt_mem_nhds hLb)
      have h₂ := (hFc b hb).eventually (gt_mem_nhds hbL)
      have h₃ := ((continuousOn_const.mul hWc :
        ContinuousOn (fun s => E * W s) (Icc 0 T)) b hb).eventually
        (lt_mem_nhds (show E * W b - δ / 2 < E * W b by linarith))
      exact h₁.and (h₂.and h₃)
    obtain ⟨U, hU, hsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let a := max 0 (b - r / 2)
    have ha : 0 ≤ a := le_max_left _ _
    have hab : a < b := max_lt hb0 (by linarith)
    have haT : a ∈ Icc (0 : ℝ) T := ⟨ha, hab.le.trans hb.2⟩
    have hlocal (s : ℝ) (hs : s ∈ Icc a b) :
        L < F s ∧ F s < L + δ / 2 ∧ E * W b - δ / 2 < E * W s := by
      apply hsub
      refine ⟨hball ?_, ha.trans hs.1, hs.2.trans hb.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlow : b - r / 2 ≤ a := le_max_right _ _
      constructor <;> linarith [hs.1, hs.2]
    have hFa := hlocal a ⟨le_rfl, hab.le⟩
    have hFa0 := hL.trans hFa.1.le
    have hsub' : Ioc a b ⊆ Ioc (0 : ℝ) T :=
      Ioc_subset_Ioc ha hb.2
    have hνab : IntegrableOn ν (Ioc a b) := hνi.mono_set hsub'
    have hqab : IntegrableOn q (Ioc a b) := hi.mono_set hsub'
    have hWab : IntegrableOn W (Ioc a b) := hWi.mono_set hsub'
    have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc a b) :=
      integrableOn_const (by simp)
    have hqint : (∫ s in Ioc a b, q s) ≤
        ∫ s in Ioc a b, E - L * ν s := by
      apply integral_mono_ae hqab ((hconst E).sub (hνab.const_mul L))
      have hqr : ∀ᵐ s ∂volume.restrict (Ioc a b), q s ≤ E - F s * ν s :=
        ae_mono (Measure.restrict_mono hsub' le_rfl) hq
      filter_upwards [hqr, ae_restrict_mem measurableSet_Ioc] with s hs hs'
      have hp := hν s ⟨ha.trans hs'.1.le, hs'.2.trans hb.2⟩
      exact hs.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (hlocal s ⟨hs'.1.le, hs'.2⟩).1.le hp) E)
    rw [integral_sub (hconst E) (hνab.const_mul L),
      integral_const_mul, d_integral_const_Ioc a b E hab.le,
      ← hVsub a b ha hab.le hb.2,
      ← d_primitive_sub hi ha hab.le hb.2] at hqint
    have hFdiff : F b - F a ≤ E * (b - a) - L * (V b - V a) := by
      rw [heq b hb, heq a haT]
      linarith only [hqint]
    have hJint : (∫ _s in Ioc a b, E * W b - δ / 2) ≤
        ∫ s in Ioc a b, E * W s := by
      apply integral_mono_ae (hconst _) (hWab.const_mul E)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hlocal s ⟨hs.1.le, hs.2⟩).2.2.le
    rw [d_integral_const_Ioc a b _ hab.le, integral_const_mul,
      ← d_primitive_sub hWi ha hab.le hb.2] at hJint
    change (E * W b - δ / 2) * (b - a) ≤ E * (J b - J a) at hJint
    have hΔ : 0 ≤ V b - V a :=
      sub_nonneg.mpr (hVmono a b ha hab.le hb.2)
    have hwd : F a * (W b - W a) ≤
        (L + δ / 2) * (W b * (V b - V a)) :=
      (mul_le_mul_of_nonneg_left (hWdiff a b) hFa0).trans
        (mul_le_mul_of_nonneg_right hFa.2.1.le
          (mul_nonneg (hWp b).le hΔ))
    have hfd := mul_le_mul_of_nonneg_right hFdiff (hWp b).le
    have hrem := mul_le_mul_of_nonneg_right (hWu b hb)
      (mul_nonneg hδ.le hΔ)
    have hstrict := mul_pos hδ (sub_pos.mpr hab)
    have hmax' : P a ≤ P b := hmax haT
    unfold P at hmax'
    linarith only [hmax', hwd, hfd, hJint, hrem, hstrict,
      mul_nonneg hδ.le hΔ]
  have hfin : F T ≤ E * J T := by
    have ht : Tendsto (fun δ : ℝ => E * J T + δ * (T + V T))
        (𝓝[>] 0) (𝓝 (E * J T)) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hh := (tendsto_const_nhds (x := E * J T)).add
        (hid.mul (tendsto_const_nhds (x := T + V T)))
      simpa using hh
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hstep δ hδ
  have he : J T = ∫ s in Icc 0 T, Real.exp (-(∫ r in Icc s T, ν r)) := by
    unfold J
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [integral_Icc_eq_integral_Ioc, ← hVsub s T hs.1.le hs.2 le_rfl,
      neg_sub]
  rw [← he]
  exact hfin

private lemma d_frequency_bound
    {B d : ℝ} (hB : 0 < B) (hd : 0 < d)
    (g : Vec3 → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hbd : ∀ w, g w ≤ B * Real.exp (-d * ‖w‖ ^ 2))
    (v : Vec3) :
    nu g v ≤ (B * ang v) *
      ∫ w : Vec3, (1 + ‖w‖) * Real.exp (-d * ‖w‖ ^ 2) := by
  rw [← integral_const_mul]
  apply d_integral_mono_nonneg
    (fun w => mul_nonneg (norm_nonneg (v - w)) (hg w))
    ((d_first_gauss_int hd).const_mul (B * ang v))
  intro w
  have hdist : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
    have hm := mul_le_mul_of_nonneg_right (one_le_ang v) (norm_nonneg w)
    linarith [norm_sub_le v w, norm_le_ang v]
  calc
    _ ≤ ang v * (1 + ‖w‖) * (B * Real.exp (-d * ‖w‖ ^ 2)) :=
      mul_le_mul hdist (hbd w) (hg w)
        (mul_nonneg (ang_pos v).le (by positivity))
    _ = _ := by ring

private lemma d_cmp_weight_deriv (d a l D : ℝ) (v : Vec3) (s : ℝ) :
    HasDerivAt (fun t => D / 2 * d_cmp_weight d a l t v)
      (D / 2 * (l + a * ‖v‖ ^ 2) * d_cmp_weight d a l s v) s := by
  have h₁ : HasDerivAt (fun t : ℝ => l * t) l s := by
    simpa using (hasDerivAt_id' s).const_mul l
  have h₂ : HasDerivAt (fun t : ℝ => -(d - a * t) * ‖v‖ ^ 2)
      (a * ‖v‖ ^ 2) s := by
    simpa using
      (((hasDerivAt_const s d).sub ((hasDerivAt_id' s).const_mul a)).neg.mul_const
        (‖v‖ ^ 2))
  unfold d_cmp_weight
  convert (h₁.exp.mul h₂.exp).const_mul (D / 2) using 1 <;> ring

private lemma d_frequency_along_meas
    (f : DPath) (hf : Measurable (Function.uncurry f)) (x : DPlanar) :
    Measurable (fun s : ℝ => nu (d_collision_slice f (s, x)) x.2) := by
  let F : ℝ × Vec3 → ℝ := fun p =>
    ‖x.2 - p.2‖ * f p.1 ((shift1D p.1 x).1, p.2)
  have hF : Measurable F := by
    have h1 : Measurable (fun p : ℝ × Vec3 => ‖x.2 - p.2‖) :=
      ((continuous_const : Continuous fun _ : ℝ × Vec3 => x.2).sub continuous_snd).norm.measurable
    have hshift : Measurable (fun s : ℝ => (shift1D s x).1) :=
      (d_shift_meas.comp (measurable_id.prodMk measurable_const)).fst
    have h2 : Measurable (fun p : ℝ × Vec3 => f p.1 ((shift1D p.1 x).1, p.2)) :=
      hf.comp (measurable_fst.prodMk ((hshift.comp measurable_fst).prodMk measurable_snd))
    exact h1.mul h2
  exact d_param_integral (μ := volume) F hF

set_option maxHeartbeats 6400000 in
private lemma d_characteristic_comparison
    (f g : DPath) (hf : IsMildPlanarSol 12 f)
    (T B d a l D R e C4 : ℝ)
    (hT : 0 ≤ T) (hB : 0 < B) (hd : 0 < d)
    (ha : 0 < a) (hl : 0 ≤ l) (hD : 0 ≤ D)
    (he : 0 ≤ e) (hsmall : e * C4 ≤ 1 / 4)
    (S : Vec3 → ℝ) (hS : ∀ v, 0 ≤ S v)
    (hgm : Measurable (Function.uncurry g))
    (hge : ∀ s ∈ Icc (0 : ℝ) T, g s =ᵐ[volume] f s)
    (hgb : ∀ s ∈ Icc (0 : ℝ) T, ∀ x, 0 ≤ g s x ∧
      g s x ≤ B * Real.exp (-d * ‖x.2‖ ^ 2))
    (hinit : ∀ᵐ x ∂volume, R < ‖x.2‖ → f 0 x ≤ S x.2 / 4)
    (hloss : ∀ᵐ x : DPlanar ∂volume, ∀ t ≥ 0,
      (∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t,
          nu (fun w => f τ ((shift1D τ x).1, w)) x.2))) ≤ C4)
    (hgain : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : Torus1, ∀ v : Vec3,
      R < ‖v‖ →
      Qplus (fun w => g s (y, w)) (fun w => g s (y, w)) v ≤
        (1 / 2 : ℝ) * nu (fun w => g s (y, w)) v * S v + e * S v +
          (D / 2) * (l + a * ‖v‖ ^ 2) * d_cmp_weight d a l s v) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume, R < ‖x.2‖ →
      f t x ≤ S x.2 + (D / 2) * d_cmp_weight d a l t x.2 := by
  intro t ht
  have ht0 := ht.1
  have halong := d_collision_along t f g hf.meas hgm
    (fun s hs => hge s ⟨hs.1, hs.2.trans ht.2⟩)
  have hchar : ∀ᵐ x : DPlanar ∂volume, R < ‖x.2‖ →
      f t (shift1D t x) ≤ S x.2 + (D / 2) * d_cmp_weight d a l t x.2 := by
    filter_upwards [hf.mild_eq, hinit, hloss, halong] with x hx hx0 hxloss hxcol
    intro hv
    let v := x.2
    let p (s : ℝ) := d_collision_slice f (s, x)
    let r (s : ℝ) := d_collision_slice g (s, x)
    let ν (s : ℝ) := nu (p s) v
    let U (s : ℝ) := D / 2 * d_cmp_weight d a l s v
    let dU (s : ℝ) := D / 2 * (l + a * ‖v‖ ^ 2) * d_cmp_weight d a l s v
    let F (s : ℝ) := f s (shift1D s x) - (S v / 2 + U s)
    let q (s : ℝ) := Q (p s) v - dU s
    have hνm : Measurable ν := d_frequency_along_meas f hf.meas x
    have hνp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ ν s := by
      apply integral_nonneg
      intro w
      exact mul_nonneg (norm_nonneg _) (hf.nonneg s hs.1 _)
    have hνi : IntegrableOn ν (Ioc 0 t) := by
      let L := B * ang v *
        ∫ w : Vec3, (1 + ‖w‖) * Real.exp (-d * ‖w‖ ^ 2)
      have hL : IntegrableOn (fun _ : ℝ => L) (Ioc 0 t) :=
        integrableOn_const (by simp)
      apply hL.mono' hνm.aestronglyMeasurable
      filter_upwards [hxcol, ae_restrict_mem measurableSet_Ioc] with s hs hs'
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
      have hrg (w : Vec3) : 0 ≤ r s w ∧
          r s w ≤ B * Real.exp (-d * ‖w‖ ^ 2) :=
        hgb s hsT ((shift1D s x).1, w)
      rw [Real.norm_eq_abs, abs_of_nonneg (hνp s ⟨hs'.1.le, hs'.2⟩)]
      have heq : ν s = nu (r s) v := hs.1.symm
      rw [heq]
      exact d_frequency_bound hB hd (r s)
        (fun w => (hrg w).1) (fun w => (hrg w).2) v
    have hUp (s : ℝ) : 0 ≤ U s := by
      unfold U d_cmp_weight
      positivity
    have hdUc : Continuous dU := by
      unfold dU d_cmp_weight
      fun_prop
    have hdUi (s : ℝ) : IntervalIntegrable dU volume 0 s :=
      hdUc.intervalIntegrable _ _
    have hdUeq (s : ℝ) : (∫ τ in (0 : ℝ)..s, dU τ) = U s - U 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := U) (fun τ _ => d_cmp_weight_deriv d a l D v τ) (hdUi s)
    have hqi : IntegrableOn q (Ioc 0 t) :=
      ((hx t ht0).1.sub (hdUi t)).1
    have hshift0 : shift1D 0 x = x := by
      simp [shift1D]
    have hFzero : F 0 ≤ 0 := by
      unfold F
      rw [hshift0]
      have h₀ : f 0 x ≤ S v / 4 := hx0 hv
      linarith [hS v, hUp 0]
    have hFeq (s : ℝ) (hs : s ∈ Icc 0 t) :
        F s = F 0 + ∫ τ in (0 : ℝ)..s, q τ := by
      have hQi : IntervalIntegrable (fun τ => Q (p τ) v) volume 0 s :=
        (hx s hs.1).1
      have hch : f s (shift1D s x) =
          f 0 x + ∫ τ in (0 : ℝ)..s, Q (p τ) v :=
        (hx s hs.1).2
      unfold F q
      rw [hshift0, intervalIntegral.integral_sub hQi (hdUi s), hdUeq, hch]
      ring
    have hq : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        q s ≤ e * S v - F s * ν s := by
      filter_upwards [hxcol, ae_restrict_mem measurableSet_Ioc] with s hs hs'
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
      have hg' : Qplus (r s) (r s) v ≤
          (1 / 2 : ℝ) * nu (r s) v * S v + e * S v + dU s :=
        hgain s hsT (shift1D s x).1 v hv
      have hn : nu (r s) v = ν s := hs.1
      have hp : Qplus (r s) (r s) v = Qplus (p s) (p s) v := hs.2
      rw [hn, hp] at hg'
      have hps : p s v = f s (shift1D s x) := rfl
      change Qplus (p s) (p s) v - p s v * ν s - dU s ≤
        e * S v - (f s (shift1D s x) - (S v / 2 + U s)) * ν s
      rw [hps]
      linarith only [hg', mul_nonneg (hUp s) (hνp s ⟨hs'.1.le, hs'.2⟩)]
    have hcmp := d_scalar_comparison t (e * S v) ht0
      (mul_nonneg he (hS v)) F q ν hFzero hqi hνi hνp hFeq hq
    have hlos : (∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t, ν τ))) ≤ C4 :=
      hxloss t ht0
    have hb := hcmp.trans
      (mul_le_mul_of_nonneg_left hlos (mul_nonneg he (hS v)))
    have hsm := mul_le_mul_of_nonneg_right hsmall (hS v)
    change f t (shift1D t x) - (S v / 2 + U t) ≤ e * S v * C4 at hb
    change f t (shift1D t x) ≤ S v + U t
    linarith only [hb, hsm, hS v]
  filter_upwards [(d_shift_mp (-t)).quasiMeasurePreserving.ae hchar] with x hx
  intro hv
  have h := hx hv
  have heq : shift1D t (shift1D (-t) x) = x := by
    change (x.1 + (((-t) * x.2 0 : ℝ) : Torus1) +
      ((t * x.2 0 : ℝ) : Torus1), x.2) = x
    rw [add_assoc, ← AddCircle.coe_add, neg_mul, neg_add_cancel]
    simp
  rw [heq] at h
  exact h

set_option maxHeartbeats 3200000 in
private lemma d_barrier_comparison
    (f : DPath) (hf : IsMildPlanarSol 12 f)
    (B d P R e C4 : ℝ) (hB : 0 < B) (hd : 0 < d) (hP : 0 < P)
    (he : 0 ≤ e) (hsmall : e * C4 ≤ 1 / 4)
    (S : Vec3 → ℝ) (hSm : Measurable S) (hS : ∀ v, 0 ≤ S v)
    (hlo : ∀ v, ‖v‖ ≤ R → P * (ang v ^ (12 : ℝ))⁻¹ ≤ S v)
    (hinit : ∀ᵐ x ∂volume, R < ‖x.2‖ → f 0 x ≤ S x.2 / 4)
    (hpoly : ∀ t ≥ 0, ∀ᵐ x ∂volume, ang x.2 ^ (12 : ℝ) * f t x ≤ P)
    (hgauss : ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ B * Real.exp (-d * ‖x.2‖ ^ 2))
    (hloss : ∀ᵐ x : DPlanar ∂volume, ∀ t ≥ 0,
      (∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t,
          nu (fun w => f τ ((shift1D τ x).1, w)) x.2))) ≤ C4)
    (hbar : ∀ p : Vec3 → ℝ, Measurable p → (∀ v, 0 ≤ p v) →
      (∀ v, p v ≤ S v) → ∀ v, R < ‖v‖ →
      Qplus p p v ≤ (1 / 2 : ℝ) * nu p v * S v + e * S v) :
    ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ S x.2 := by
  obtain ⟨C, hC, hgain⟩ := d_gauss_gain_error (show 0 < d / 2 by positivity)
  intro T hT
  let a := d / (2 * (1 + T))
  have ha : 0 < a := by unfold a; positivity
  let U := 4 * B * C
  have hU : 0 < U := by unfold U; positivity
  let l := U + U ^ 2 / (4 * a)
  have hl : 0 ≤ l := by unfold l; positivity
  let W := d_cmp_weight d a l
  have hW (t : ℝ) (v : Vec3) : 0 < W t v :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hbal (v : Vec3) : 4 * B * C * ang v ≤ l + a * ‖v‖ ^ 2 := by
    have hv : ang v ≤ 1 + ‖v‖ := by
      nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
    have hy : U * ‖v‖ - a * ‖v‖ ^ 2 ≤ U ^ 2 / (4 * a) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * a)).mpr
      nlinarith [sq_nonneg (2 * a * ‖v‖ - U)]
    change U * ang v ≤ U + U ^ 2 / (4 * a) + a * ‖v‖ ^ 2
    linarith [mul_le_mul_of_nonneg_left hv hU.le]
  have hc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      d / 2 ≤ d - a * s ∧ d - a * s ≤ d := by
    have ht : a * (1 + T) = d / 2 := by
      unfold a
      field_simp
    constructor
    · linarith [mul_le_mul_of_nonneg_left hs.2 ha.le]
    · exact sub_le_self _ (mul_nonneg ha.le hs.1)
  have hp (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ x ∂volume, f t x ≤ P * (ang x.2 ^ (12 : ℝ))⁻¹ := by
    filter_upwards [hpoly t ht] with x hx
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _),
      mul_comm]
    exact hx
  let D : ℕ → ℝ := fun k => B * (1 / 2 : ℝ) ^ k
  have hD (k : ℕ) : 0 ≤ D k := by unfold D; positivity
  have hiter (k : ℕ) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume,
        f t x ≤ S x.2 + D k * W t x.2 := by
    induction k with
    | zero =>
      intro t ht
      filter_upwards [hgauss t ht.1] with x hx
      have hw : Real.exp (-d * ‖x.2‖ ^ 2) ≤ W t x.2 := by
        have h₁ : Real.exp (-d * ‖x.2‖ ^ 2) ≤
            Real.exp (-(d - a * t) * ‖x.2‖ ^ 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (hc t ht).2) (sq_nonneg _))
        exact h₁.trans (le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp_iff.mpr (mul_nonneg hl ht.1)))
      have hd0 : D 0 = B := by simp [D]
      rw [hd0]
      exact hx.trans ((mul_le_mul_of_nonneg_left hw hB.le).trans
        (le_add_of_nonneg_left (hS _)))
    | succ k ih =>
      let g : DPath := fun s x =>
        min (min (f s x) (B * Real.exp (-d * ‖x.2‖ ^ 2)))
          (S x.2 + D k * W s x.2)
      have hgm : Measurable (Function.uncurry g) := by
        have hm := hf.meas
        have hs : Measurable (fun z : ℝ × DPlanar => S z.2.2) :=
          hSm.comp measurable_snd.snd
        change Measurable (fun z : ℝ × DPlanar =>
          min (min (Function.uncurry f z)
            (B * Real.exp (-d * ‖z.2.2‖ ^ 2)))
            (S z.2.2 + D k * W z.1 z.2.2))
        unfold W d_cmp_weight
        fun_prop
      have hge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
          g s =ᵐ[volume] f s := by
        filter_upwards [hgauss s hs.1, ih s hs] with x hx hy
        simp only [g, min_eq_left hx, min_eq_left hy]
      have hgb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (x : DPlanar) :
          0 ≤ g s x ∧ g s x ≤ B * Real.exp (-d * ‖x.2‖ ^ 2) := by
        refine ⟨le_min (le_min (hf.nonneg s hs.1 x)
          (mul_nonneg hB.le (Real.exp_pos _).le))
          (add_nonneg (hS _) (mul_nonneg (hD k) (hW _ _).le)), ?_⟩
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hplus (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
          (y : Torus1) (v : Vec3) (hv : R < ‖v‖) :
          Qplus (fun w => g s (y, w)) (fun w => g s (y, w)) v ≤
            (1 / 2 : ℝ) * nu (fun w => g s (y, w)) v * S v + e * S v +
              (D k / 2) * (l + a * ‖v‖ ^ 2) * W s v := by
        let p : Vec3 → ℝ := fun w => g s (y, w)
        let q : Vec3 → ℝ := fun w => min (p w) (S w)
        have hpm : Measurable p :=
          hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hqm : Measurable q := hpm.min hSm
        have hqp (w : Vec3) : 0 ≤ q w :=
          le_min (hgb s hs (y, w)).1 (hS w)
        have hqle (w : Vec3) : q w ≤ p w := min_le_left _ _
        have hqs (w : Vec3) : q w ≤ S w := min_le_right _ _
        have hpb (w : Vec3) :
            p w ≤ B * Real.exp (-(d - a * s) * ‖w‖ ^ 2) :=
          (hgb s hs (y, w)).2.trans
            (d_gauss_weaken hB.le le_rfl (hc s hs).2 w)
        have hdiff (w : Vec3) :
            p w - q w ≤ (D k * Real.exp (l * s)) *
              Real.exp (-(d - a * s) * ‖w‖ ^ 2) := by
          have hw : p w ≤ S w + D k * W s w := min_le_right _ _
          have hpos := mul_nonneg (hD k) (hW s w).le
          rw [mul_assoc]
          change p w - min (p w) (S w) ≤ D k * W s w
          rcases le_total (p w) (S w) with h | h
          · rw [min_eq_left h, sub_self]
            exact hpos
          · rw [min_eq_right h]
            linarith
        obtain ⟨hν, hq⟩ := hgain B (D k * Real.exp (l * s)) (d - a * s)
          hB.le (mul_nonneg (hD k) (Real.exp_pos _).le) (hc s hs).1
          p q hpm hqm hqp hqle hpb hdiff v
        have hq' := (hbar q hqm hqp hqs v hv).trans
          (add_le_add_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hν (by norm_num : (0 : ℝ) ≤ 1 / 2))
              (hS v)) (e * S v))
        have herr :
            2 * B * (D k * Real.exp (l * s)) *
              (ang v * Real.exp (-(d - a * s) * ‖v‖ ^ 2)) * C ≤
            D k / 2 * (l + a * ‖v‖ ^ 2) * W s v := by
          have hm := mul_le_mul_of_nonneg_right (hbal v)
            (mul_nonneg (div_nonneg (hD k) (by norm_num : (0 : ℝ) ≤ 2))
              (hW s v).le)
          unfold W d_cmp_weight at hm ⊢
          convert hm using 1 <;> ring
        exact hq.trans (add_le_add hq' herr)
      have hstep := d_characteristic_comparison f g hf
        T B d a l (D k) R e C4 hT hB hd ha hl (hD k)
        he hsmall S hS hgm hge hgb hinit hloss hplus
      intro t ht
      filter_upwards [hstep t ht, hp t ht.1] with x hx hpx
      by_cases hv : R < ‖x.2‖
      · have hsucc : D (k + 1) = D k / 2 := by
          unfold D
          rw [pow_succ]
          ring
        rw [hsucc]
        exact hx hv
      · exact (hpx.trans (hlo x.2 (le_of_not_gt hv))).trans
          (le_add_of_nonneg_right (mul_nonneg (hD _) (hW _ _).le))
  have hlim : Tendsto D atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))
    rw [mul_zero] at h
    exact h
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
      f T x ≤ S x.2 + D k * W T x.2 :=
    ae_all_iff.mpr (fun k => hiter k T ⟨hT, le_rfl⟩)
  filter_upwards [hall] with x hx
  have ht := (tendsto_const_nhds (x := S x.2)).add
    (hlim.mul (tendsto_const_nhds (x := W T x.2)))
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall hx)

private lemma d_neg_nat_pow (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

set_option maxHeartbeats 2400000 in
private lemma d_barrier_envelope
    (A b L M R : ℝ) (hA : 0 < A) (hb : 0 < b)
    (hL : 0 < L) (hM : 0 < M) (hR : 1 ≤ R)
    (hsize : 4 * 4096 * A * L ≤ M) (hscale : 12 / b ≤ R)
    (hpoly : ∀ v : Vec3,
      ang v ^ (12 : ℝ) * Real.exp (-(b / 2) * ‖v‖ ^ 2) ≤ L) :
    ∀ v : Vec3, 0 ≤ barrierPsi M R v ∧
      barrierPsi M R v ≤
        M * Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) ∧
      (R < ‖v‖ → A * Real.exp (-b * ‖v‖ ^ 2) ≤ barrierPsi M R v / 4) := by
  have hR0 : 0 < R := by linarith
  have hβ : 6 / R ^ 2 ≤ b / 2 := by
    have hs := (div_le_iff₀ hb).mp hscale
    have hr2 : R ≤ R ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity : 0 < R ^ 2)]
    linarith [mul_le_mul_of_nonneg_right hr2 hb.le]
  have h12 (x : ℝ) (hx : 0 < x) :
      x ^ (-12 : ℝ) = (x ^ (12 : ℕ))⁻¹ := by
    simpa using d_neg_nat_pow x hx 12
  have h3 (x : ℝ) (hx : 0 < x) :
      x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
    simpa using d_neg_nat_pow x hx 3
  intro v
  by_cases hv : ‖v‖ ≤ R
  · rw [barrierPsi, if_pos hv, h12 _ (ang_pos v)]
    have hp : 1 ≤ ang v ^ (12 : ℕ) := one_le_pow₀ (one_le_ang v)
    have hlow : M * (ang v ^ (12 : ℕ))⁻¹ ≤ M := by
      rw [← div_eq_mul_inv]
      exact div_le_self hM.le hp
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hv 2
    have he : 0 ≤ 6 + -(6 / R ^ 2) * ‖v‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq
        (by positivity : (0 : ℝ) ≤ 6 / R ^ 2)
      rw [div_mul_cancel₀ _ (by positivity : R ^ 2 ≠ 0)] at hm
      linarith
    refine ⟨mul_nonneg hM.le (inv_nonneg.mpr (zero_le_one.trans hp)), ?_,
      fun h => (not_lt_of_ge hv h).elim⟩
    rw [mul_assoc M (Real.exp _) (Real.exp _), ← Real.exp_add]
    exact hlow.trans (le_mul_of_one_le_right hM.le (Real.one_le_exp_iff.mpr he))
  · have hv' := lt_of_not_ge hv
    let q := ‖v‖ / R
    let H := angR R ^ (12 : ℕ) * q ^ (3 : ℕ)
    have hq : 1 ≤ q := (one_le_div hR0).mpr hv'.le
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hH : 1 ≤ H :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_angR R))
        (one_le_pow₀ hq)
    have hH0 : 0 < H := zero_lt_one.trans_le hH
    have hrep : barrierPsi M R v =
        M / H * (Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2)) := by
      rw [barrierPsi, if_neg hv, h12 _ (angR_pos R), h3 _ hq0,
        ← Real.exp_add]
      have he : -6 * (‖v‖ ^ 2 / R ^ 2 - 1) =
          6 + -(6 / R ^ 2) * ‖v‖ ^ 2 := by ring
      rw [he]
      unfold H q
      rw [div_eq_mul_inv M, mul_inv_rev]
      ring
    rw [hrep]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [mul_assoc M (Real.exp _) (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (div_le_self hM.le hH) (by positivity)
    · intro _
      have har : angR R ≤ 2 * R := by
        nlinarith [angR_sq R, angR_pos R]
      have hqv : angR R * q ≤ 2 * ang v := by
        calc
          _ ≤ 2 * R * q := mul_le_mul_of_nonneg_right har hq0.le
          _ = 2 * ‖v‖ := by
            unfold q
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_ang v) (by norm_num)
      have hHup : H ≤ 4096 * ang v ^ (12 : ℝ) := by
        calc
          _ ≤ angR R ^ (12 : ℕ) * q ^ (12 : ℕ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hq (by decide : (3 : ℕ) ≤ 12))
              (pow_nonneg (angR_pos R).le _)
          _ = (angR R * q) ^ (12 : ℕ) := (mul_pow _ _ _).symm
          _ ≤ (2 * ang v) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (mul_nonneg (angR_pos R).le hq0.le) hqv _
          _ = _ := by rw [mul_pow, d_ang_pow_twelve]; norm_num
      have hcoeff : 4 * A * Real.exp (-(b / 2) * ‖v‖ ^ 2) ≤ M / H := by
        rw [le_div_iff₀ hH0]
        calc
          _ ≤ 4 * A * Real.exp (-(b / 2) * ‖v‖ ^ 2) *
              (4096 * ang v ^ (12 : ℝ)) :=
            mul_le_mul_of_nonneg_left hHup (by positivity)
          _ = 4 * 4096 * A *
              (ang v ^ (12 : ℝ) * Real.exp (-(b / 2) * ‖v‖ ^ 2)) := by ring
          _ ≤ 4 * 4096 * A * L :=
            mul_le_mul_of_nonneg_left (hpoly v) (by positivity)
          _ ≤ M := hsize
      have he : Real.exp (-(b / 2) * ‖v‖ ^ 2) ≤
          Real.exp 6 * Real.exp (-(6 / R ^ 2) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg ‖v‖)]
      have hm := mul_le_mul hcoeff he (Real.exp_pos _).le
        (div_nonneg hM.le hH0.le)
      rw [show -b * ‖v‖ ^ 2 =
        -(b / 2) * ‖v‖ ^ 2 + -(b / 2) * ‖v‖ ^ 2 by ring, Real.exp_add]
      linarith

set_option maxHeartbeats 2400000 in
private lemma d_gauss_from_loss
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (A b P T0 c0 C4 : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hP : 0 < P)
    (hT0 : 1 ≤ T0) (hc0 : 0 < c0) (hC4 : 0 < C4) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ f : DPath, IsMildPlanarSol 12 f →
        (∀ᵐ x ∂volume, f 0 x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
        (∀ t ≥ 0, ∀ᵐ x ∂volume, ang x.2 ^ (12 : ℝ) * f t x ≤ P) →
        (∃ B d : ℝ, 0 < B ∧ 0 < d ∧
          ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ B * Real.exp (-d * ‖x.2‖ ^ 2)) →
        (∀ᵐ x : DPlanar ∂volume,
          (∀ a T : ℝ, 0 ≤ a → T0 ≤ T →
            c0 * ang x.2 * T ≤
              ∫ t in Icc a (a + T),
                nu (fun w => f t ((shift1D t x).1, w)) x.2) ∧
          (∀ a t : ℝ, 0 ≤ a → a ≤ t →
            (∫ s in Icc a t,
              Real.exp (-(∫ τ in Icc s t,
                nu (fun w => f τ ((shift1D τ x).1, w)) x.2))) ≤ C4)) →
        ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ K * Real.exp (-β * ‖x.2‖ ^ 2) := by
  obtain ⟨R2, C, hR2, hC, hbar⟩ := lem_barrier_proved hZ5
  obtain ⟨L, hL, hpoly⟩ := d_poly_gauss (show 0 < b / 2 by positivity)
  let M := max P (4 * 4096 * A * L)
  let R := max R2 (max (12 / b) (4 * C * M * C4))
  have hMP : P ≤ M := le_max_left _ _
  have hM : 0 < M := hP.trans_le hMP
  have hR2' : R2 ≤ R := le_max_left _ _
  have hR : 1 ≤ R := hR2.trans hR2'
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hscale : 12 / b ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have herr : 4 * C * M * C4 ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  let S := barrierPsi M R
  let e := C * M * R ^ (-8 : ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  have hsmall : e * C4 ≤ 1 / 4 := by
    have h8 : R ^ (-8 : ℝ) = (R ^ (8 : ℕ))⁻¹ := by
      simpa using d_neg_nat_pow R hR0 8
    have hpow : R ≤ R ^ (8 : ℕ) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ hR (by decide : (1 : ℕ) ≤ 8))
    unfold e
    rw [h8, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < R ^ (8 : ℕ))]
    linarith
  have hen := d_barrier_envelope A b L M R hA hb hL hM hR
    (le_max_right _ _) hscale hpoly
  have hSm : Measurable S := by
    unfold S barrierPsi ang angR
    apply Measurable.ite (measurableSet_le measurable_norm measurable_const)
    · fun_prop
    · fun_prop
  have hSp (v : Vec3) : 0 ≤ S v := (hen v).1
  have hlo (v : Vec3) (hv : ‖v‖ ≤ R) :
      P * (ang v ^ (12 : ℝ))⁻¹ ≤ S v := by
    unfold S
    rw [barrierPsi, if_pos hv, Real.rpow_neg (ang_pos v).le]
    exact mul_le_mul_of_nonneg_right hMP
      (inv_nonneg.mpr (Real.rpow_nonneg (ang_pos v).le _))
  have hbar' (p : Vec3 → ℝ) (hpm : Measurable p)
      (hpp : ∀ v, 0 ≤ p v) (hps : ∀ v, p v ≤ S v)
      (v : Vec3) (hv : R < ‖v‖) :
      Qplus p p v ≤ (1 / 2 : ℝ) * nu p v * S v + e * S v :=
    hbar M R hM.le hR2' p hpm hpp hps v hv.le
  refine ⟨M * Real.exp 6, 6 / R ^ 2, by positivity, by positivity, ?_⟩
  intro f hf hf0 hfp hfg hloss
  obtain ⟨B, d, hB, hd, hbd⟩ := hfg
  have hinit : ∀ᵐ x ∂volume, R < ‖x.2‖ → f 0 x ≤ S x.2 / 4 := by
    filter_upwards [hf0] with x hx
    intro hv
    exact hx.trans ((hen x.2).2.2 hv)
  have hloss' : ∀ᵐ x : DPlanar ∂volume, ∀ t ≥ 0,
      (∫ s in Icc (0 : ℝ) t,
        Real.exp (-(∫ τ in Icc s t,
          nu (fun w => f τ ((shift1D τ x).1, w)) x.2))) ≤ C4 := by
    filter_upwards [hloss] with x hx
    intro t ht
    exact hx.2 0 t le_rfl ht
  have hcmp := d_barrier_comparison f hf B d P R e C4 hB hd hP he hsmall
    S hSm hSp hlo hinit hfp hbd hloss' hbar'
  intro t ht
  filter_upwards [hcmp t ht] with x hx
  exact hx.trans (hen x.2).2.1

set_option maxHeartbeats 2400000 in
private lemma d_zero_solver
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (a A b temp : ℝ) (ha : 0 < a) (hA : 0 < A)
    (hb : 0 < b) (htemp : 0 < temp) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ r : DPlanar → ℝ, PlanarDatum 12 r a 0 temp →
        (∀ᵐ x ∂volume, r x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
        ∃ f : DPath, IsMildPlanarSol 12 f ∧ f 0 = r ∧
          ∀ t ≥ 0, ∀ᵐ x ∂volume,
            f t x ≤ K * Real.exp (-β * ‖x.2‖ ^ 2) := by
  obtain ⟨H, hH, hent⟩ := d_zero_entropy a A b temp ha hA hb htemp
  have hp : (6 : ℝ) < 12 := by norm_num
  obtain ⟨C, hC, hpoly⟩ :=
    thm_A_proved hZ2 hZ4 hZ5 hZ6 12 a 0 temp H hp ha htemp hH
  obtain ⟨T0, c0, C4, hT0, hc0, hC4, hloss⟩ :=
    lem_loss hZ2 hZ4 12 a temp H hp ha htemp hH
  obtain ⟨B, hB, hBpoly⟩ := d_poly_gauss hb
  let P := C * (1 + A * B)
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨K, β, hK, hβ, hprop⟩ :=
    d_gauss_from_loss hZ4 hZ5 A b P T0 c0 C4
      hA hb hP hT0 hc0 hC4
  refine ⟨K, β, hK, hβ, ?_⟩
  intro r hr hrg
  obtain ⟨f, hf, hf0⟩ := (hZ6 12 a temp H hp ha htemp hH).1 r hr
  have hd : PlanarDatum 12 (f 0) a 0 temp := by
    rw [hf0]
    exact hr
  have hg0 : ∀ᵐ x ∂volume,
      f 0 x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2) := by
    rw [hf0]
    exact hrg
  have hHf := hent (f 0) hd hg0
  have hn0 : weightedNorm1D 12 (f 0) ≤ A * B := by
    have hsup : weightedSupENN1D 12 (f 0) ≤ ENNReal.ofReal (A * B) := by
      apply d_gauss_weighted_bound Prod.snd (f 0) hA.le hBpoly
      filter_upwards [hg0] with x hx
      rw [abs_of_nonneg (hf.nonneg 0 le_rfl x)]
      exact hx
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    rw [ENNReal.toReal_ofReal (mul_nonneg hA.le hB.le)] at h
    exact h
  have hpn (t : ℝ) (ht : 0 ≤ t) : weightedNorm1D 12 (f t) ≤ P :=
    (hpoly f hf hd hHf t ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hn0 _) hC.le)
  have hpt (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ x ∂volume, ang x.2 ^ (12 : ℝ) * f t x ≤ P := by
    let F (x : DPlanar) := ENNReal.ofReal (ang x.2 ^ (12 : ℝ) * |f t x|)
    obtain ⟨M, _, hM⟩ := hf.bounded_on_Icc t ht
    have htop : essSup F volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ⟨ht, le_rfl⟩)
    have hae : ∀ᵐ x ∂volume, F x ≤ essSup F volume := by
      first
      | exact ENNReal.ae_le_essSup F
      | exact ae_le_essSup F
    filter_upwards [hae] with x hx
    have h := ENNReal.toReal_mono htop hx
    unfold F at h
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (abs_nonneg _)),
      abs_of_nonneg (hf.nonneg t ht x)] at h
    exact h.trans (hpn t ht)
  obtain ⟨L, d, hL, hdpos, _, hfg⟩ :=
    thm_G_proved hZ2 hZ4 hZ5 hZ6 12 a 0 temp A b
      hp ha htemp hA hb f hf hd hg0
  exact ⟨f, hf, hf0, hprop f hf hg0 hpt
    ⟨L, d, hL, hdpos, hfg⟩ (hloss f hf hd hHf)⟩

set_option maxHeartbeats 1600000 in
private lemma d_family_solver
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (a A b : ℝ) (u : Vec3) (temp : ℝ)
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (htemp : 0 < temp) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ r : DPlanar → ℝ, PlanarDatum 12 r 1 u temp →
        (∀ᵐ x ∂volume, r x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
        ∃ f : DPath, IsMildPlanarSol 12 f ∧ f 0 = (fun x => a * r x) ∧
          ∀ t ≥ 0, ∀ᵐ x ∂volume,
            f t x ≤ K * Real.exp (-β * ‖x.2‖ ^ 2) := by
  let A' := a * (A * Real.exp (b * ‖u‖ ^ 2))
  have hA' : 0 < A' := by unfold A'; positivity
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨K, β, hK, hβ, hsolve⟩ :=
    d_zero_solver hZ2 hZ4 hZ5 hZ6 a A' (b / 2) temp ha hA' hb' htemp
  refine ⟨K * Real.exp (β * ‖-u‖ ^ 2), β / 2,
    by positivity, by positivity, ?_⟩
  intro r hr hrg
  let z : DPlanar → ℝ := fun x => a * r (x.1 + 0, x.2 + u)
  have hzg : ∀ᵐ x ∂volume, z x ≤ A' * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
    filter_upwards [d_gauss_translate hA.le hb 0 u hrg] with x hx
    unfold z A'
    rw [mul_assoc a]
    exact mul_le_mul_of_nonneg_left hx ha.le
  have hzd : PlanarDatum 12 z a 0 temp :=
    d_centered_datum ha hA' hb' hr hzg
  obtain ⟨f, hf, hf0, hfg⟩ := hsolve z hzd hzg
  obtain ⟨hg, hgg⟩ := d_shift_solution hf hK hβ hfg (-u)
  refine ⟨galileanShift1D (-u) f, hg, ?_, hgg⟩
  funext x
  unfold galileanShift1D
  rw [hf0]
  simp [z, add_assoc]

private lemma d_momentum_integrable {p : DPlanar → ℝ}
    (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hi : Integrable p)
    (he : Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * p x)) :
    Integrable (fun x : DPlanar => p x • x.2) := by
  apply (he.add hi).mono' (hm.smul measurable_snd).aestronglyMeasurable
  filter_upwards with x
  change ‖p x • x.2‖ ≤ ‖x.2‖ ^ 2 * p x + p x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn x)]
  have h : ‖x.2‖ ≤ ‖x.2‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖x.2‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_right h (hn x)]

private lemma d_energy_integrable_gauss {p : DPlanar → ℝ}
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hm : Measurable p)
    (hbd : ∀ᵐ x ∂volume, |p x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) :
    Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * p x) := by
  have hw := d_weight_int hm hA hb hbd
  have hmeas : Measurable (fun x : DPlanar => ‖x.2‖ ^ 2 * p x) := by
    fun_prop
  apply hw.mono' hmeas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ang_sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _)

private lemma d_add_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : DPlanar) (g : DPlanar → E) (hg : Integrable g) :
    (∫ x : DPlanar, g (x + y)) = ∫ x, g x := by
  have hp : MeasurePreserving (fun x : DPlanar => x + y) volume volume :=
    d_translate_mp y.1 y.2
  have hm : AEStronglyMeasurable g
      (Measure.map (fun x : DPlanar => x + y) volume) := by
    rw [hp.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

private structure DMom (p : DPlanar → ℝ) (u : Vec3) (E : ℝ) : Prop where
  meas : Measurable p
  nn : ∀ x, 0 ≤ p x
  int : Integrable p
  eint : Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * p x)
  mass : mass1D p = 1
  mom : momentum1D p = u
  energy : energy1D p = E

private lemma d_mom_of_datum {p : DPlanar → ℝ} {u : Vec3} {temp : ℝ}
    (hp : PlanarDatum 12 p 1 u temp) :
    DMom p u (‖u‖ ^ 2 + 3 * temp) := by
  refine ⟨hp.meas, hp.nonneg, d_int_of_mass hp.eq_mass, d_energy_int hp,
    hp.eq_mass, ?_, ?_⟩
  · simpa only [one_smul] using hp.eq_momentum
  · simpa only [one_mul] using hp.eq_energy

private lemma d_mom_int {p : DPlanar → ℝ} {u : Vec3} {E : ℝ}
    (hp : DMom p u E) :
    Integrable (fun x : DPlanar => p x • x.2) :=
  d_momentum_integrable hp.meas hp.nn hp.int hp.eint

set_option maxHeartbeats 1200000 in
private lemma d_mom_translate {p : DPlanar → ℝ} {u : Vec3} {E : ℝ}
    (hp : DMom p u E) (y : DPlanar) :
    DMom (fun x => p (x + y)) (u - y.2)
      (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) := by
  let V (x : DPlanar) := p x • x.2
  let U (x : DPlanar) := p x • y.2
  let L := innerSL ℝ y.2
  let W (x : DPlanar) := ‖x.2 - y.2‖ ^ 2 * p x
  have hV : Integrable V := d_mom_int hp
  have hU : Integrable U := hp.int.smul_const _
  have hL : Integrable (fun x => L (V x)) := L.integrable_comp hV
  have hW (x : DPlanar) :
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
    have hsum : Integrable (fun x : DPlanar =>
        ‖x.2‖ ^ 2 * p x + ‖y.2‖ ^ 2 * p x) :=
      hp.eint.add (hp.int.const_mul (‖y.2‖ ^ 2))
    rw [integral_sub hsum (hL.const_mul 2),
      integral_add hp.eint (hp.int.const_mul (‖y.2‖ ^ 2)),
      integral_const_mul, integral_const_mul, L.integral_comp_comm hV]
    change energy1D p + ‖y.2‖ ^ 2 * mass1D p - 2 * L (momentum1D p) = _
    rw [hp.energy, hp.mass, hp.mom, mul_one] <;> rfl
  have hmp : MeasurePreserving (fun x : DPlanar => x + y) volume volume :=
    d_translate_mp y.1 y.2
  have he (x : DPlanar) : ‖x.2‖ ^ 2 * p (x + y) = W (x + y) := by
    simp [W]
  refine ⟨hp.meas.comp hmp.measurable, fun _ => hp.nn _,
    hmp.integrable_comp_of_integrable hp.int, ?_, ?_, ?_, ?_⟩
  · simp_rw [he]
    exact hmp.integrable_comp_of_integrable hWi
  · exact (d_add_integral y p hp.int).trans hp.mass
  · unfold momentum1D
    have hv (x : DPlanar) :
        p (x + y) • x.2 = V (x + y) - U (x + y) := by
      simp [V, U, ← smul_sub]
    simp_rw [hv]
    rw [d_add_integral y (fun x => V x - U x) (hV.sub hU),
      integral_sub hV hU]
    change momentum1D p - (∫ x, p x • y.2) = _
    rw [integral_smul_const]
    change momentum1D p - mass1D p • y.2 = _
    rw [hp.mom, hp.mass, one_smul]
  · unfold energy1D
    simp_rw [he]
    rw [d_add_integral y W hWi]
    exact hWt

private structure DKernel (K : DPlanar → ℝ) (δ : ℝ) : Prop where
  cont : Continuous K
  nn : ∀ x, 0 ≤ K x
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ x, K x ≤ C
  small : ∀ x, K x ≠ 0 → ‖x.2‖ ≤ δ
  moments : DMom K 0 (energy1D K)
  energy_le : energy1D K ≤ δ ^ 2

set_option maxHeartbeats 1600000 in
private lemma d_hat_kernel
    (ρ : DPlanar → ℝ) (hρ : Continuous ρ)
    (hzero : ρ 0 = 0)
    (heven : ∀ x : Torus1, ∀ v : Vec3, ρ (x, -v) = ρ (x, v))
    (hle : ∀ x, ‖x.2‖ ≤ ρ x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : DPlanar → ℝ, DKernel K δ ∧
      (∀ x, K x ≠ 0 → ρ x ≤ δ) ∧
      ∀ x y, ρ x = ρ y → K x = K y := by
  let H (x : DPlanar) := max (δ - ρ x) 0
  have hHc : Continuous H := (continuous_const.sub hρ).max continuous_const
  have hHn (x : DPlanar) : 0 ≤ H x := le_max_right _ _
  have hHu (x : DPlanar) : H x ≤ δ :=
    max_le (sub_le_self _ ((norm_nonneg _).trans (hle x))) hδ.le
  have hHs (x : DPlanar) (hx : H x ≠ 0) : ρ x ≤ δ := by
    by_contra! h
    exact hx (max_eq_right (sub_nonpos.mpr h.le))
  let A := δ * Real.exp (δ ^ 2)
  have hA : 0 < A := by unfold A; positivity
  have hHg (x : DPlanar) :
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
    apply ((d_planar_gauss_int zero_lt_one).const_mul A).mono'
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
  let K (x : DPlanar) := Z⁻¹ * H x
  have hKc : Continuous K := continuous_const.mul hHc
  have hKn (x : DPlanar) : 0 ≤ K x :=
    mul_nonneg (inv_nonneg.mpr hZ.le) (hHn x)
  have hKi : Integrable K := hHi.const_mul _
  have hKm : mass1D K = 1 := by
    unfold mass1D K
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  have hKs (x : DPlanar) (hx : K x ≠ 0) : ρ x ≤ δ := by
    apply hHs x
    intro he
    exact hx (by simp [K, he])
  have hKsv (x : DPlanar) (hx : K x ≠ 0) : ‖x.2‖ ≤ δ :=
    (hle x).trans (hKs x hx)
  have hKeb (x : DPlanar) :
      ‖x.2‖ ^ 2 * K x ≤ δ ^ 2 * K x := by
    by_cases hx : K x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hKsv x hx) 2) (hKn x)
  have hKei : Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * K x) := by
    have hm : Measurable (fun x : DPlanar => ‖x.2‖ ^ 2 * K x) := by
      have := hKc.measurable
      fun_prop
    apply (hKi.const_mul (δ ^ 2)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hKn x))]
    exact hKeb x
  have hKe : energy1D K ≤ δ ^ 2 := by
    have h := integral_mono hKei (hKi.const_mul (δ ^ 2)) hKeb
    rw [integral_const_mul] at h
    change energy1D K ≤ δ ^ 2 * mass1D K at h
    simpa only [hKm, mul_one] using h
  have hKmom : momentum1D K = 0 := by
    have hi := d_momentum_integrable hKc.measurable hKn hKi hKei
    unfold momentum1D
    change (∫ x : Torus1 × Vec3, K x • x.2
      ∂(volume : Measure Torus1).prod (volume : Measure Vec3)) = 0
    rw [integral_prod _ hi]
    have hz (x : Torus1) : (∫ v : Vec3, K (x, v) • v) = 0 := by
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

private lemma d_small_kernel (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : DPlanar → ℝ, DKernel K δ ∧
      ∀ x, K x ≠ 0 → dist x 0 ≤ δ := by
  obtain ⟨K, hK, hs, _⟩ := d_hat_kernel
    (fun x : DPlanar => dist x 0) (continuous_id.dist continuous_const)
    (dist_self _) (by
      intro x v
      simp [Prod.dist_eq]) (by
      intro x
      simp only [Prod.dist_eq, Prod.snd_zero, dist_zero_right]
      exact le_max_right _ _) δ hδ
  exact ⟨K, hK, hs⟩

set_option maxHeartbeats 1200000 in
private lemma d_cold_profile (u : Vec3) (temp : ℝ) (ht : 0 < temp) :
    ∃ (q : DPlanar → ℝ) (E A : ℝ),
      DMom q u E ∧ E < ‖u‖ ^ 2 + 3 * temp ∧
      Continuous q ∧ 0 < A ∧
      (∀ x, q x ≤ A * Real.exp (-(1 : ℝ) * ‖x.2‖ ^ 2)) ∧
      ∀ x : Torus1, ∀ v : Vec3,
        HasDerivAt (fun r : ℝ => q (x + (r : Torus1), v)) 0 0 := by
  let δ := min temp 1
  have hδ : 0 < δ := lt_min ht zero_lt_one
  have hδt : δ ≤ temp := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsq : δ ^ 2 < 3 * temp := by
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ.le]
  obtain ⟨K, hK, _, hsame⟩ := d_hat_kernel
    (fun x : DPlanar => ‖x.2‖) continuous_snd.norm
    (by simp) (by intros; simp) (fun _ => le_rfl) δ hδ
  let y : DPlanar := (0, -u)
  let q (x : DPlanar) := K (x + y)
  have hq : DMom q u (energy1D K + ‖u‖ ^ 2) := by
    simpa [q, y] using d_mom_translate hK.moments y
  obtain ⟨C, hC, hCb⟩ := hK.bounded
  let A := C * Real.exp ((δ + ‖u‖) ^ 2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨q, energy1D K + ‖u‖ ^ 2, A, hq, ?_,
    hK.cont.comp (continuous_id.add continuous_const), hA, ?_, ?_⟩
  · linarith [hK.energy_le]
  · intro x
    by_cases hx : q x = 0
    · rw [hx]
      positivity
    have hs : ‖x.2 + -u‖ ≤ δ := hK.small (x + y) hx
    have ht' : ‖x.2‖ ≤ δ + ‖u‖ := by
      have h := norm_add_le (x.2 + -u) u
      rw [add_assoc, neg_add_cancel, add_zero] at h
      exact h.trans (add_le_add_left hs _)
    have hsq' := pow_le_pow_left₀ (norm_nonneg _) ht' 2
    unfold A
    rw [mul_assoc, ← Real.exp_add]
    exact (hCb (x + y)).trans (le_mul_of_one_le_right hC.le
      (Real.one_le_exp_iff.mpr (by linarith)))
  · intro x v
    have he : (fun r : ℝ => q (x + (r : Torus1), v)) =
        fun _ => q (x, v) := by
      funext r
      exact hsame _ _ rfl
    rw [he]
    exact hasDerivAt_const _ _

private noncomputable def d_smear (K p : DPlanar → ℝ) (x : DPlanar) : ℝ :=
  ∫ y, K y * p (x + y)

private lemma d_smear_int {K p : DPlanar → ℝ} {δ : ℝ}
    (hK : DKernel K δ) (hp : Integrable p) (x : DPlanar) :
    Integrable (fun y => K y * p (x + y)) := by
  obtain ⟨C, hC, hCb⟩ := hK.bounded
  have hmp : MeasurePreserving (fun y : DPlanar => x + y) volume volume := by
    simpa only [add_comm x] using
      (show MeasurePreserving (fun y : DPlanar => y + x) volume volume from
        d_translate_mp x.1 x.2)
  have hi : Integrable (fun y => p (x + y)) :=
    hmp.integrable_comp_of_integrable hp
  apply (hi.norm.const_mul C).mono'
    (hK.cont.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with y
  change ‖K y * p (x + y)‖ ≤ C * ‖p (x + y)‖
  rw [norm_mul, Real.norm_eq_abs (K y), abs_of_nonneg (hK.nn y)]
  exact mul_le_mul_of_nonneg_right (hCb y) (norm_nonneg _)

private lemma d_smear_cont {K p : DPlanar → ℝ} {δ : ℝ}
    (hK : DKernel K δ) (hp : Integrable p) :
    Continuous (d_smear K p) := by
  obtain ⟨C, hC, hCb⟩ := hK.bounded
  let F (x y : DPlanar) := K (y - x) * p y
  have hi (x : DPlanar) : Integrable (F x) := by
    have hm : Continuous (fun y : DPlanar => K (y - x)) :=
      hK.cont.comp (continuous_id.sub continuous_const)
    apply (hp.norm.const_mul C).mono'
      (hm.measurable.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    filter_upwards with y
    change ‖K (y - x) * p y‖ ≤ C * ‖p y‖
    rw [norm_mul, Real.norm_eq_abs (K _), abs_of_nonneg (hK.nn _)]
    exact mul_le_mul_of_nonneg_right (hCb _) (norm_nonneg _)
  have he : d_smear K p = fun x => ∫ y, F x y := by
    funext x
    rw [← d_add_integral x (F x) (hi x)]
    unfold d_smear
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

private lemma d_smear_gauss {K p : DPlanar → ℝ} {δ A b : ℝ}
    (hK : DKernel K δ) (hδ : δ ≤ 1)
    (hA : 0 < A) (hb : 0 < b) (hp : Integrable p)
    (hbd : ∀ᵐ x ∂volume, |p x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
    (x : DPlanar) :
    |d_smear K p x| ≤ A * Real.exp b * Real.exp (-(b / 2) * ‖x.2‖ ^ 2) := by
  let M := A * Real.exp b * Real.exp (-(b / 2) * ‖x.2‖ ^ 2)
  have hmp : MeasurePreserving (fun y : DPlanar => x + y) volume volume := by
    simpa only [add_comm x] using
      (show MeasurePreserving (fun y : DPlanar => y + x) volume volume from
        d_translate_mp x.1 x.2)
  have he : (∫ y, M * K y) = M := by
    rw [integral_const_mul]
    change M * mass1D K = M
    rw [hK.moments.mass, mul_one]
  refine le_trans abs_integral_le_integral_abs ?_
  change (∫ y, |K y * p (x + y)|) ≤ M
  rw [← he]
  apply integral_mono_ae (d_smear_int hK hp x).abs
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
private lemma d_smear_swap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {K p : DPlanar → ℝ} {δ E : ℝ} {u : Vec3}
    (hK : DKernel K δ) (hp : DMom p u E)
    (U : DPlanar → V) (hc : Continuous U)
    (hb : ∀ x, ‖U x‖ ≤ 1 + ‖x.2‖ ^ 2) :
    (∫ x, d_smear K p x • U x) =
      ∫ y, K y • ∫ x, p (x + y) • U x := by
  let F (z : DPlanar × DPlanar) :=
    K z.1 • (p (z.2 + z.1) • U z.2)
  let L := innerSL ℝ u
  let B (y : DPlanar) :=
    K y * (1 + (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u))
  have hB : Integrable B := by
    have hL : Integrable (fun y : DPlanar => L (K y • y.2)) :=
      L.integrable_comp (d_mom_int hK.moments)
    have he : B = fun y : DPlanar =>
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
    have hm : Measurable (fun z : DPlanar × DPlanar => p (z.2 + z.1)) :=
      hp.meas.comp (measurable_snd.add measurable_fst)
    exact (hK.cont.comp continuous_fst).stronglyMeasurable.smul
      (hm.stronglyMeasurable.smul (hc.comp continuous_snd).stronglyMeasurable)
  let A (y x : DPlanar) := K y *
    (p (x + y) + ‖x.2‖ ^ 2 * p (x + y))
  have hAi (y : DPlanar) : Integrable (A y) := by
    have h := d_mom_translate hp y
    exact (h.int.add h.eint).const_mul _
  have hAb (y x : DPlanar) : ‖F (y, x)‖ ≤ A y x := by
    simp only [F, A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nn _),
      abs_of_nonneg (hp.nn _)]
    apply mul_le_mul_of_nonneg_left _ (hK.nn y)
    calc
      _ ≤ p (x + y) * (1 + ‖x.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb x) (hp.nn _)
      _ = _ := by ring
  have hFi (y : DPlanar) : Integrable (fun x => F (y, x)) := by
    apply (hAi y).mono'
      (hFm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (hAb y)
  have hAt (y : DPlanar) : (∫ x, A y x) = B y := by
    have h := d_mom_translate hp y
    unfold A
    rw [integral_const_mul, integral_add h.int h.eint]
    change K y * (mass1D (fun x => p (x + y)) +
      energy1D (fun x => p (x + y))) = _
    rw [h.mass, h.energy]
  have hFi' : Integrable F
      ((volume : Measure DPlanar).prod (volume : Measure DPlanar)) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hFi, ?_⟩
    have hm : AEStronglyMeasurable
        (fun y : DPlanar => ∫ x : DPlanar, ‖F (y, x)‖) volume :=
      (hFm.norm.integral_prod_right'
        (ν := (volume : Measure DPlanar))).aestronglyMeasurable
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
      simp only [d_smear, F, ← mul_smul, integral_smul_const]
    _ = ∫ y, ∫ x, F (y, x) := hswap.symm
    _ = _ := by
      simp only [F, integral_smul]

private lemma d_smear_moments {K p : DPlanar → ℝ} {δ E : ℝ} {u : Vec3}
    (hK : DKernel K δ) (hp : DMom p u E)
    (hei : Integrable (fun x : DPlanar => ‖x.2‖ ^ 2 * d_smear K p x)) :
    DMom (d_smear K p) u (E + energy1D K) := by
  have hn (x : DPlanar) : 0 ≤ d_smear K p x :=
    integral_nonneg fun y => mul_nonneg (hK.nn y) (hp.nn _)
  have hm : mass1D (d_smear K p) = 1 := by
    have h := d_smear_swap hK hp (fun _ => (1 : ℝ)) continuous_const
      (fun x => by simp [sq_nonneg])
    simp only [smul_eq_mul, mul_one] at h
    have he (y : DPlanar) : (∫ x, p (x + y)) = 1 :=
      (d_mom_translate hp y).mass
    simp_rw [he, mul_one] at h
    exact h.trans hK.moments.mass
  refine ⟨(d_smear_cont hK hp.int).measurable, hn, d_int_of_mass hm, hei,
    hm, ?_, ?_⟩
  · have h := d_smear_swap hK hp Prod.snd continuous_snd
      (fun x => by nlinarith [sq_nonneg (‖x.2‖ - 1)])
    have he (y : DPlanar) :
        (∫ x : DPlanar, p (x + y) • x.2) = u - y.2 :=
      (d_mom_translate hp y).mom
    simp_rw [he, smul_sub] at h
    rw [integral_sub (hK.moments.int.smul_const u) (d_mom_int hK.moments),
      integral_smul_const] at h
    change momentum1D (d_smear K p) =
      mass1D K • u - momentum1D K at h
    simpa only [hK.moments.mass, hK.moments.mom, one_smul, sub_zero] using h
  · have h := d_smear_swap hK hp (fun x => ‖x.2‖ ^ 2)
      (continuous_snd.norm.pow 2) (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_left zero_le_one)
    have he (y : DPlanar) :
        (∫ x : DPlanar, p (x + y) • (‖x.2‖ ^ 2 : ℝ)) =
          E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u := by
      simp only [smul_eq_mul, mul_comm (p _) (‖_‖ ^ 2)]
      exact (d_mom_translate hp y).energy
    simp_rw [he] at h
    let L := innerSL ℝ u
    have hL : Integrable (fun y : DPlanar => L (K y • y.2)) :=
      L.integrable_comp (d_mom_int hK.moments)
    have hs (y : DPlanar) :
        K y • (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) =
          (E * K y + ‖y.2‖ ^ 2 * K y) - 2 * L (K y • y.2) := by
      change K y * (E + ‖y.2‖ ^ 2 - 2 * inner ℝ y.2 u) =
        _ - 2 * inner ℝ u (K y • y.2)
      rw [inner_smul_right, real_inner_comm u y.2]
      ring
    simp_rw [hs] at h
    have hsum : Integrable (fun y : DPlanar =>
        E * K y + ‖y.2‖ ^ 2 * K y) :=
      (hK.moments.int.const_mul E).add hK.moments.eint
    rw [integral_sub hsum (hL.const_mul 2),
      integral_add (hK.moments.int.const_mul E) hK.moments.eint,
      integral_const_mul, integral_const_mul,
      L.integral_comp_comm (d_mom_int hK.moments)] at h
    have he' (x : DPlanar) :
        d_smear K p x • (‖x.2‖ ^ 2 : ℝ) = ‖x.2‖ ^ 2 * d_smear K p x :=
      mul_comm _ _
    simp_rw [he'] at h
    change energy1D (d_smear K p) =
      E * mass1D K + energy1D K - 2 * L (momentum1D K) at h
    simpa only [hK.moments.mass, hK.moments.mom, map_zero,
      mul_one, mul_zero, sub_zero] using h

private lemma d_mom_mix
    {p q : DPlanar → ℝ} {u : Vec3} {E F l : ℝ}
    (hp : DMom p u E) (hq : DMom q u F)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    DMom (fun x => (1 - l) * p x + l * q x) u ((1 - l) * E + l * F) := by
  have h₁ := sub_nonneg.mpr hl'
  have he (x : DPlanar) :
      ‖x.2‖ ^ 2 * ((1 - l) * p x + l * q x) =
        (1 - l) * (‖x.2‖ ^ 2 * p x) + l * (‖x.2‖ ^ 2 * q x) := by ring
  refine ⟨(measurable_const.mul hp.meas).add (measurable_const.mul hq.meas),
    fun x => add_nonneg (mul_nonneg h₁ (hp.nn x)) (mul_nonneg hl (hq.nn x)),
    (hp.int.const_mul _).add (hq.int.const_mul _), ?_, ?_, ?_, ?_⟩
  · simp_rw [he]
    exact (hp.eint.const_mul _).add (hq.eint.const_mul _)
  · unfold mass1D
    rw [integral_add (hp.int.const_mul _) (hq.int.const_mul _),
      integral_const_mul, integral_const_mul]
    change (1 - l) * mass1D p + l * mass1D q = 1
    rw [hp.mass, hq.mass]
    ring
  · unfold momentum1D
    simp_rw [add_smul, mul_smul]
    have hip : Integrable (fun x : DPlanar => (1 - l) • (p x • x.2)) :=
      (d_mom_int hp).smul (1 - l)
    have hiq : Integrable (fun x : DPlanar => l • (q x • x.2)) :=
      (d_mom_int hq).smul l
    rw [integral_add hip hiq, integral_smul, integral_smul]
    change (1 - l) • momentum1D p + l • momentum1D q = u
    rw [hp.mom, hq.mom, ← add_smul, sub_add_cancel, one_smul]
  · unfold energy1D
    simp_rw [he]
    rw [integral_add (hp.eint.const_mul _) (hq.eint.const_mul _),
      integral_const_mul, integral_const_mul]
    change (1 - l) * energy1D p + l * energy1D q = _
    rw [hp.energy, hq.energy]

private lemma d_weak_shift_integral
    (F : ℝ → ℝ) (hp : Function.Periodic F 1) (a : ℝ) :
    (∫ t in Ioc (0 : ℝ) 1, F (t + a)) =
      ∫ t in Ioc (0 : ℝ) 1, F t := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 a] using hp.intervalIntegral_add_eq a 0

set_option maxHeartbeats 1600000 in
private lemma d_smear_test
    {K p : DPlanar → ℝ} {δ A : ℝ}
    (hK : DKernel K δ) (hm : Measurable p)
    (hp : Integrable p) (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂volume, |p x| ≤ A)
    (v : Vec3) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ t in Ioc (0 : ℝ) 1, d_smear K p ((t : Torus1), v) * ψ t) =
      ∫ y : DPlanar, K y *
        ∫ t in Ioc (0 : ℝ) 1, p (((t : Torus1), v) + y) * ψ t := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let z (t : ℝ) : DPlanar := ((t : Torus1), v)
  have hzc : Continuous z := d_torus_coe_cont.prodMk continuous_const
  let F (x : ℝ × DPlanar) := K x.2 * p (z x.1 + x.2) * ψ x.1
  have hFm : Measurable F := by
    exact ((hK.cont.measurable.comp measurable_snd).mul
      (hm.comp ((hzc.measurable.comp measurable_fst).add measurable_snd))).mul
      (hψ.measurable.comp measurable_fst)
  have hψi : Integrable ψ μ :=
    hψ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmajor : Integrable (fun x : ℝ × DPlanar =>
      (A * |ψ x.1|) * K x.2) (μ.prod volume) :=
    (hψi.abs.const_mul A).mul_prod hK.moments.int
  have hbd : ∀ᵐ x : ℝ × DPlanar ∂μ.prod volume,
      |p (z x.1 + x.2)| ≤ A := by
    have hmeas : Measurable (fun x : ℝ × DPlanar => |p (z x.1 + x.2)|) := by
      simp only [← Real.norm_eq_abs]
      exact (hm.comp ((hzc.measurable.comp measurable_fst).add measurable_snd)).norm
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hmeas measurable_const)).mpr
    filter_upwards with t
    have hmp : MeasurePreserving (fun y : DPlanar => z t + y) volume volume := by
      simpa only [add_comm (z t)] using
        (show MeasurePreserving (fun y : DPlanar => y + z t) volume volume from
          d_translate_mp (z t).1 (z t).2)
    exact hmp.quasiMeasurePreserving.ae hb
  have hFi : Integrable F (μ.prod volume) := by
    apply hmajor.mono' hFm.aestronglyMeasurable
    filter_upwards [hbd] with x hx
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nn _)]
    calc
      _ ≤ K x.2 * A * |ψ x.1| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (hK.nn _)) (abs_nonneg _)
      _ = _ := by ring
  have hswap := integral_integral_swap
    (f := fun t y => F (t, y)) hFi
  calc
    _ = ∫ t, ∫ y, F (t, y) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      change d_smear K p (z t) * ψ t =
        ∫ y : DPlanar, K y * p (z t + y) * ψ t
      rw [integral_mul_const]
      rfl
    _ = ∫ y, ∫ t, F (t, y) ∂μ ∂volume := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [F, mul_assoc, integral_const_mul, μ, z]

set_option maxHeartbeats 2000000 in
private lemma d_smear_weak
    {K p dp : DPlanar → ℝ} {δ A : ℝ}
    (hK : DKernel K δ)
    (hpm : Measurable p) (hdm : Measurable dp)
    (hpi : Integrable p) (hdi : Integrable dp) (hA : 0 ≤ A)
    (hpb : ∀ᵐ x ∂volume, |p x| ≤ A)
    (hdb : ∀ᵐ x ∂volume, |dp x| ≤ A)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ᵐ v : Vec3 ∂volume,
        ∫ r in Ioc (0 : ℝ) 1, p ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, dp ((r : Torus1), v) * φ r) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ v : Vec3,
        ∫ r in Ioc (0 : ℝ) 1, d_smear K p ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, d_smear K dp ((r : Torus1), v) * φ r := by
  intro φ hc hper v
  have hφc := (contDiff_one_iff_deriv.mp hc).2
  rw [d_smear_test hK hpm hpi hA hpb v _ hφc,
    d_smear_test hK hdm hdi hA hdb v _ hc.continuous, ← integral_neg]
  let J (g : DPlanar → ℝ) (ψ : ℝ → ℝ) (y : DPlanar) :=
    ∫ t in Ioc (0 : ℝ) 1, g (((t : Torus1), v) + y) * ψ t
  have hJ (g : DPlanar → ℝ) (ψ : ℝ → ℝ)
      (hg : Measurable g) (hψ : Continuous ψ) :
      Measurable (J g ψ) := by
    let F (z : DPlanar × ℝ) := g (((z.2 : Torus1), v) + z.1) * ψ z.2
    have hm : Measurable F :=
      (hg.comp (((d_torus_coe_cont.measurable.comp measurable_snd).prodMk
        measurable_const).add measurable_fst)).mul
          (hψ.measurable.comp measurable_snd)
    exact d_param_integral (μ := volume.restrict (Ioc 0 1)) F hm
  have hsec : ∀ᵐ y : DPlanar ∂volume,
      J p (deriv φ) y = -J dp φ y := by
    have hm : MeasurableSet {y | J p (deriv φ) y = -J dp φ y} :=
      measurableSet_eq_fun (hJ p _ hpm hφc) (hJ dp _ hdm hc.continuous).neg
    change ∀ᵐ y ∂(volume : Measure Torus1).prod (volume : Measure Vec3),
      J p (deriv φ) y = -J dp φ y
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards with x
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : Torus1) = x :=
      QuotientAddGroup.mk_surjective x
    let ψ (t : ℝ) := φ (t - a)
    have hψ : ContDiff ℝ 1 ψ :=
      hc.comp (contDiff_id.sub contDiff_const)
    have hψp : Function.Periodic ψ 1 := by
      intro t
      unfold ψ
      rw [show t + 1 - a = t - a + 1 by ring, hper]
    have hψd (t : ℝ) : deriv ψ t = deriv φ (t - a) := by
      have h := ((contDiff_one_iff_deriv.mp hc).1 (t - a)).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const a)
      simpa only [ψ, Function.comp_def, mul_one] using h.deriv
    have hmp : MeasurePreserving (fun w : Vec3 => v + w) volume volume := by
      simpa only [add_comm v] using
        (show MeasurePreserving (fun w : Vec3 => w + v) volume volume from
          measurePreserving_add_right volume v)
    filter_upwards [hmp.quasiMeasurePreserving.ae (hw ψ hψ hψp)] with w hw'
    let F (t : ℝ) := p ((t : Torus1), v + w) * deriv ψ t
    let G (t : ℝ) := dp ((t : Torus1), v + w) * ψ t
    have hFp : Function.Periodic F 1 := by
      intro t
      simp only [F, d_torus_period, d_periodic_deriv hψ hψp t]
    have hGp : Function.Periodic G 1 := by
      intro t
      simp only [G, d_torus_period, hψp t]
    have heF (t : ℝ) : F (t + a) =
        p (((t : Torus1), v) + ((a : Torus1), w)) * deriv φ t := by
      simp only [F, hψd, add_sub_cancel_right, AddCircle.coe_add]
      rfl
    have heG (t : ℝ) : G (t + a) =
        dp (((t : Torus1), v) + ((a : Torus1), w)) * φ t := by
      simp only [G, ψ, add_sub_cancel_right, AddCircle.coe_add]
      rfl
    have hf := d_weak_shift_integral F hFp a
    have hg := d_weak_shift_integral G hGp a
    simp_rw [heF] at hf
    simp_rw [heG] at hg
    change (∫ t in Ioc (0 : ℝ) 1, F t) =
      -∫ t in Ioc (0 : ℝ) 1, G t at hw'
    unfold J
    rw [hf, hg]
    exact hw'
  apply integral_congr_ae
  filter_upwards [hsec] with y hy
  change K y * J p (deriv φ) y = -(K y * J dp φ y)
  rw [hy, mul_neg]

private lemma d_translation_L1_cont
    (g : DPlanar → ℝ) (hc : Continuous g) (hi : Integrable g) :
    Tendsto (fun y : DPlanar => ∫ x, |g (x + y) - g x|)
      (𝓝 0) (𝓝 0) := by
  let H (y x : DPlanar) := |g (x + y) - g x| - |g (x + y)|
  have hmp (y : DPlanar) :
      MeasurePreserving (fun x : DPlanar => x + y) volume volume :=
    d_translate_mp y.1 y.2
  have hgi (y : DPlanar) : Integrable (fun x => g (x + y)) :=
    (hmp y).integrable_comp_of_integrable hi
  have hHi (y : DPlanar) : Integrable (H y) :=
    ((hgi y).sub hi).abs.sub (hgi y).abs
  have hHb (y x : DPlanar) : ‖H y x‖ ≤ |g x| := by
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
  have he (y : DPlanar) :
      (∫ x, H y x) =
        (∫ x, |g (x + y) - g x|) - ∫ x, |g x| := by
    have hd : Integrable (fun x => |g (x + y) - g x|) :=
      ((hgi y).sub hi).abs
    have ha : Integrable (fun x => |g (x + y)|) := (hgi y).abs
    unfold H
    rw [integral_sub hd ha, d_add_integral y (fun x => |g x|) hi.abs]
  have h := hHt.add (tendsto_const_nhds (x := ∫ x, |g x|))
  simp_rw [he, sub_add_cancel] at h
  simpa using h

set_option maxHeartbeats 1600000 in
private lemma d_translation_L1
    (g : DPlanar → ℝ) (hi : Integrable g) :
    Tendsto (fun y : DPlanar => ∫ x, |g (x + y) - g x|)
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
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
  have ht := d_translation_L1_cont h hc hh
  filter_upwards [ht.eventually (gt_mem_nhds hε')] with y hy
  have hmp : MeasurePreserving (fun x : DPlanar => x + y) volume volume :=
    d_translate_mp y.1 y.2
  have hgi : Integrable (fun x => g (x + y)) :=
    hmp.integrable_comp_of_integrable hi
  have hhi : Integrable (fun x => h (x + y)) :=
    hmp.integrable_comp_of_integrable hh
  have h₁ := d_l1_triangle hgi hhi hi
  have h₂ := d_l1_triangle hhi hh hi
  have h₃ : (∫ x, |g (x + y) - h (x + y)|) ≤ ε / 4 := by
    have hi' : Integrable (fun x => |g x - h x|) := (hi.sub hh).abs
    exact (d_add_integral y (fun x => |g x - h x|) hi').trans_le he
  have h₄ : (∫ x, |h x - g x|) ≤ ε / 4 := by
    simpa only [abs_sub_comm] using he
  have hy' : (∫ x, |h (x + y) - h x|) < ε / 4 := hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg (fun _ => abs_nonneg _))]
  linarith only [h₁, h₂, h₃, h₄, hy', hε]

set_option maxHeartbeats 1600000 in
private lemma d_translation_weighted
    (p : DPlanar → ℝ) (hm : Measurable p)
    (hi : Integrable (fun x : DPlanar => ang x.2 ^ 2 * |p x|)) :
    Tendsto (fun y : DPlanar =>
      ∫ x : DPlanar, ang x.2 ^ 2 * |p (x + y) - p x|) (𝓝 0) (𝓝 0) := by
  let W (x : DPlanar) := ang x.2 ^ 2
  have hWc : Continuous W := by
    simp only [W, ang_sq]
    fun_prop
  have hW (x : DPlanar) : 0 ≤ W x := sq_nonneg _
  have hW1 (x : DPlanar) : 1 ≤ W x := one_le_pow₀ (one_le_ang _)
  let g (x : DPlanar) := W x * p x
  have hgi : Integrable g := by
    apply hi.mono' (hWc.measurable.mul hm).aestronglyMeasurable
    filter_upwards with x
    change ‖W x * p x‖ ≤ W x * |p x|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW x)]
  have ht := d_translation_L1 g hgi
  have hnear : ∀ᶠ y : DPlanar in 𝓝 0, ‖y.2‖ ≤ 1 := by
    have h : Continuous (fun y : DPlanar => ‖y.2‖) := continuous_snd.norm
    exact (h.tendsto 0).eventually
      (ge_mem_nhds (show ‖(0 : DPlanar).2‖ < (1 : ℝ) by simp))
  have hcmp (x y : DPlanar) (hy : ‖y.2‖ ≤ 1) :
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
  let R (y x : DPlanar) := |W (x + y) - W x| * |p x|
  have hRm (y : DPlanar) : Measurable (R y) := by
    have ha : Measurable (fun x => |p x|) := by
      simpa only [Real.norm_eq_abs] using hm.norm
    exact (((hWc.comp (continuous_id.add continuous_const)).sub
      hWc).abs.measurable).mul ha
  have hRb (y : DPlanar) (hy : ‖y.2‖ ≤ 1) (x : DPlanar) :
      ‖R y x‖ ≤ 4 * (W x * |p x|) := by
    have h := hcmp x y hy
    have ha : |W (x + y) - W x| ≤ 4 * W x := by
      rw [abs_le]
      constructor <;> linarith [hW x, hW (x + y)]
    unfold R
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hRi (y : DPlanar) (hy : ‖y.2‖ ≤ 1) : Integrable (R y) :=
    (hi.const_mul 4).mono' (hRm y).aestronglyMeasurable (ae_of_all _ (hRb y hy))
  have hRt : Tendsto (fun y => ∫ x, R y x) (𝓝 0) (𝓝 0) := by
    have hzero : (∫ _x : DPlanar, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 4 * (W x * |p x|))
      (Eventually.of_forall fun y => (hRm y).aestronglyMeasurable)
      ?_ (hi.const_mul 4) ?_
    · filter_upwards [hnear] with y hy
      exact ae_of_all _ (hRb y hy)
    · filter_upwards with x
      have hc : Continuous (fun y : DPlanar => R y x) :=
        (((hWc.comp (continuous_const.add continuous_id)).sub
          continuous_const).abs).mul continuous_const
      simpa [R] using hc.tendsto 0
  have hlim := (tendsto_const_nhds (x := (3 : ℝ))).mul (ht.add hRt)
  rw [zero_add, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) _ hlim
  filter_upwards [hnear] with y hy
  have hmp : MeasurePreserving (fun x : DPlanar => x + y) volume volume :=
    d_translate_mp y.1 y.2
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
private lemma d_smear_error
    {K p : DPlanar → ℝ} {δ ε A b : ℝ}
    (hK : DKernel K δ) (hKs : ∀ y, K y ≠ 0 → dist y 0 ≤ δ)
    (hpm : Measurable p) (hpn : ∀ x, 0 ≤ p x)
    (hpi : Integrable p)
    (hA : 0 < A) (hb : 0 < b) (hε : 0 < ε)
    (hpb : ∀ᵐ x ∂volume, p x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
    (hs : ∀ y : DPlanar, dist y 0 ≤ δ →
      (∫ x : DPlanar, ang x.2 ^ 2 * |p (x + y) - p x|) ≤ ε) :
    (∫ x : DPlanar, ang x.2 ^ 2 * |d_smear K p x - p x|) ≤ ε := by
  let F (z : DPlanar × DPlanar) :=
    K z.1 * (ang z.2.2 ^ 2 * |p (z.2 + z.1) - p z.2|)
  have hFm : Measurable F := by
    have hkc := hK.cont.measurable
    unfold F
    simp_rw [ang_sq]
    fun_prop
  have hFn (z : DPlanar × DPlanar) : 0 ≤ F z :=
    mul_nonneg (hK.nn _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hpi' : Integrable (fun x : DPlanar => ang x.2 ^ 2 * |p x|) := by
    apply d_weight_int hpm hA.le hb
    filter_upwards [hpb] with x hx
    rwa [abs_of_nonneg (hpn x)]
  have hsec (y : DPlanar) : Integrable (fun x => F (y, x)) := by
    have hm : Measurable (fun x : DPlanar => p (x + y)) :=
      hpm.comp (measurable_id.add measurable_const)
    have hg := d_gauss_translate hA.le hb y.1 y.2 hpb
    have hi : Integrable (fun x : DPlanar => ang x.2 ^ 2 * |p (x + y)|) := by
      apply d_weight_int hm
        (show 0 ≤ A * Real.exp (b * ‖y.2‖ ^ 2) by positivity)
        (show 0 < b / 2 by positivity)
      filter_upwards [hg] with x hx
      rw [abs_of_nonneg (hpn _)]
      exact hx
    have hh : Integrable (fun x : DPlanar =>
        ang x.2 ^ 2 * |p (x + y) - p x|) := by
      have hh' : Measurable (fun x : DPlanar =>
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
    change Integrable (fun x : DPlanar =>
      K y * (ang x.2 ^ 2 * |p (x + y) - p x|))
    exact hh.const_mul (K y)
  have hbound (y : DPlanar) :
      (∫ x, F (y, x)) ≤ ε * K y := by
    change (∫ x : DPlanar, K y * (ang x.2 ^ 2 * |p (x + y) - p x|)) ≤ ε * K y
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
      ((volume : Measure DPlanar).prod (volume : Measure DPlanar)) := by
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
      have he : d_smear K p x - p x = ∫ y, K y * (p (x + y) - p x) := by
        simp_rw [mul_sub]
        rw [integral_sub (d_smear_int hK hpi x)
          (hK.moments.int.mul_const (p x)), integral_mul_const]
        change d_smear K p x - p x = d_smear K p x - mass1D K * p x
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
      change ε * mass1D K = ε
      rw [hK.moments.mass, mul_one]

set_option maxHeartbeats 2400000 in
private lemma d_raw_mollify
    (K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 dn0 : DPlanar → ℝ)
    (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hdmeas : Measurable dn0)
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ᵐ v : Vec3 ∂volume,
        ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbound : ∀ᵐ xv : DPlanar ∂volume,
      n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (A b : ℝ) (p dp : ℕ → DPlanar → ℝ) (e : ℕ → ℝ),
      0 < A ∧ 0 < b ∧
      Tendsto e atTop (𝓝 0) ∧
      DConv (fun k x => ang x.2 ^ 2 * p k x)
        (fun x : DPlanar => ang x.2 ^ 2 * n0 x) ∧
      ∀ k, 0 ≤ e k ∧ DMom (p k) u (‖u‖ ^ 2 + 3 * temp + e k) ∧
        Continuous (p k) ∧ Continuous (dp k) ∧
        (∀ x : Torus1, ∀ v : Vec3,
          HasDerivAt (fun y : ℝ => p k (x + (y : Torus1), v)) (dp k (x, v)) 0) ∧
        ∀ x, p k x + |dp k x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2) := by
  classical
  have hn := d_mom_of_datum hdat
  have hnb : ∀ᵐ x ∂volume, |n0 x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2) := by
    filter_upwards [hbound] with x hx
    rw [abs_of_nonneg (hn.nn x)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hx
  have hdb : ∀ᵐ x ∂volume, |dn0 x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2) := by
    filter_upwards [hbound] with x hx
    exact (le_add_of_nonneg_left (hn.nn x)).trans hx
  have hdi : Integrable dn0 := by
    apply ((d_planar_gauss_int hβ0).const_mul K0).mono'
      hdmeas.aestronglyMeasurable
    filter_upwards [hdb] with x hx
    rwa [Real.norm_eq_abs]
  have hrough (g : DPlanar → ℝ)
      (hg : ∀ᵐ x ∂volume, |g x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2)) :
      ∀ᵐ x ∂volume, |g x| ≤ K0 := by
    filter_upwards [hg] with x hx
    exact hx.trans (mul_le_of_le_one_right hK0.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ0.le) (sq_nonneg _))))
  have hwi := d_weight_int hn.meas hK0.le hβ0 hnb
  have htrans := d_translation_weighted n0 hn.meas hwi
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have hε1 (k : ℕ) : ε k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex (k : ℕ) : ∃ (δ : ℝ) (K : DPlanar → ℝ),
      0 < δ ∧ δ ≤ ε k ∧ DKernel K δ ∧
      (∫ x : DPlanar, ang x.2 ^ 2 * |d_smear K n0 x - n0 x|) ≤ ε k := by
    have hev := htrans.eventually (gt_mem_nhds (hε k))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) (ε k)
    have hδ : 0 < δ := lt_min (by positivity) (hε k)
    obtain ⟨K, hK, hKs⟩ := d_small_kernel δ hδ
    refine ⟨δ, K, hδ, min_le_right _ _, hK, ?_⟩
    apply d_smear_error hK hKs hn.meas hn.nn hn.int hK0 hβ0 (hε k)
    · filter_upwards [hnb] with x hx
      exact (le_abs_self _).trans hx
    · intro y hy
      have hyr : dist y 0 < r :=
        hy.trans_lt ((min_le_left _ _).trans_lt (by linarith))
      exact le_of_lt (hr' (Metric.mem_ball.mpr hyr))
  choose δ K hδ hδε hk herr using hex
  let p (k : ℕ) := d_smear (K k) n0
  let dp (k : ℕ) := d_smear (K k) dn0
  let e (k : ℕ) := energy1D (K k)
  let A := K0 * Real.exp β0
  have hA : 0 < A := by unfold A; positivity
  have hb : 0 < β0 / 2 := by positivity
  have hpc (k : ℕ) : Continuous (p k) := d_smear_cont (hk k) hn.int
  have hdpc (k : ℕ) : Continuous (dp k) := d_smear_cont (hk k) hdi
  have hpb (k : ℕ) (x : DPlanar) :
      |p k x| ≤ A * Real.exp (-(β0 / 2) * ‖x.2‖ ^ 2) :=
    d_smear_gauss (hk k) ((hδε k).trans (hε1 k)) hK0 hβ0 hn.int hnb x
  have hdpb (k : ℕ) (x : DPlanar) :
      |dp k x| ≤ A * Real.exp (-(β0 / 2) * ‖x.2‖ ^ 2) :=
    d_smear_gauss (hk k) ((hδε k).trans (hε1 k)) hK0 hβ0 hdi hdb x
  have he0 (k : ℕ) : 0 ≤ e k :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) ((hk k).nn x)
  have helim : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero he0 _ hεlim
    intro k
    have hδ1 := (hδε k).trans (hε1 k)
    exact (hk k).energy_le.trans
      ((show δ k ^ 2 ≤ δ k by nlinarith [hδ k]).trans (hδε k))
  have hpm (k : ℕ) : DMom (p k) u (‖u‖ ^ 2 + 3 * temp + e k) :=
    d_smear_moments (hk k) hn
      (d_energy_integrable_gauss hA.le hb (hpc k).measurable
        (ae_of_all _ (hpb k)))
  refine ⟨2 * A, β0 / 2, p, dp, e, by positivity, hb, helim, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [abs_of_nonneg (hn.nn _)] using hwi
    · intro k
      have h := d_weight_int (hpc k).measurable hA.le hb (ae_of_all _ (hpb k))
      simpa only [abs_of_nonneg ((hpm k).nn _)] using h
    · apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ hεlim
      intro k
      have heq (x : DPlanar) :
          |ang x.2 ^ 2 * p k x - ang x.2 ^ 2 * n0 x| =
            ang x.2 ^ 2 * |p k x - n0 x| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ang x.2))]
      simp_rw [heq]
      exact herr k
  · intro k
    refine ⟨he0 k, hpm k, hpc k, hdpc k, ?_, ?_⟩
    · exact d_weak_classical (p k) (dp k) (hpc k) (hdpc k)
        (d_smear_weak (hk k) hn.meas hdmeas hn.int hdi hK0.le
          (hrough _ hnb) (hrough _ hdb) hderiv)
    · intro x
      have h := (le_abs_self _).trans (hpb k x)
      linarith only [h, hdpb k x]

set_option maxHeartbeats 2400000 in
private lemma d_mollify
    (K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 dn0 : DPlanar → ℝ)
    (hK0 : 0 < K0) (hβ0 : 0 < β0) (htemp : 0 < temp)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hdmeas : Measurable dn0)
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ᵐ v : Vec3 ∂volume,
        ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbound : ∀ᵐ xv : DPlanar ∂volume,
      n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (A b : ℝ) (r dr : ℕ → DPlanar → ℝ),
      0 < A ∧ 0 < b ∧
      Tendsto (fun k => ∫ x : DPlanar, ang x.2 ^ 2 * |r k x - n0 x|)
        atTop (𝓝 0) ∧
      ∀ k, PlanarDatum 12 (r k) 1 u temp ∧
        Continuous (r k) ∧ Continuous (dr k) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
          ∀ v : Vec3, ∫ y in Ioc (0 : ℝ) 1, r k ((y : Torus1), v) * deriv φ y =
            -∫ y in Ioc (0 : ℝ) 1, dr k ((y : Torus1), v) * φ y) ∧
        (∀ x : Torus1, ∀ v : Vec3,
          HasDerivAt (fun y : ℝ => r k (x + (y : Torus1), v)) (dr k (x, v)) 0) ∧
        (∀ x, r k x + |dr k x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) := by
  classical
  obtain ⟨A, b, p, dp, e, hA, hb, helim, hconv, hp⟩ :=
    d_raw_mollify K0 β0 u temp n0 dn0 hK0 hβ0 hdat hdmeas hderiv hbound
  obtain ⟨q, F, C, hq, hF, hqc, hC, hqb, hqd⟩ :=
    d_cold_profile u temp htemp
  let E := ‖u‖ ^ 2 + 3 * temp
  let D := E - F
  have hD : 0 < D := sub_pos.mpr hF
  let l (k : ℕ) := e k / (D + e k)
  have he (k : ℕ) : 0 ≤ e k := (hp k).1
  have hden (k : ℕ) : 0 < D + e k := add_pos_of_pos_of_nonneg hD (he k)
  have hl (k : ℕ) : 0 ≤ l k := div_nonneg (he k) (hden k).le
  have hlu (k : ℕ) : l k ≤ 1 :=
    (div_le_one (hden k)).mpr (le_add_of_nonneg_left hD.le)
  have hl' (k : ℕ) : 0 ≤ 1 - l k := sub_nonneg.mpr (hlu k)
  have hlim : Tendsto l atTop (𝓝 0) := by
    have h := helim.div ((tendsto_const_nhds (x := D)).add helim)
      (by simpa using hD.ne')
    rw [zero_div] at h
    change Tendsto (fun k => e k / (D + e k)) atTop (𝓝 0)
    exact h
  let r (k : ℕ) (x : DPlanar) := (1 - l k) * p k x + l k * q x
  let dr (k : ℕ) (x : DPlanar) := (1 - l k) * dp k x
  let M := max A C
  let d := min b 1
  have hM : 0 < M := hA.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min hb zero_lt_one
  have hrc (k : ℕ) : Continuous (r k) :=
    (continuous_const.mul (hp k).2.2.1).add (continuous_const.mul hqc)
  have hdrc (k : ℕ) : Continuous (dr k) :=
    continuous_const.mul (hp k).2.2.2.1
  have hrm (k : ℕ) : DMom (r k) u E := by
    have h := d_mom_mix (hp k).2.1 hq (hl k) (hlu k)
    have hfix : (1 - l k) * (E + e k) + l k * F = E := by
      have hn := (hden k).ne'
      unfold l
      field_simp
      unfold D
      ring
    change DMom (r k) u ((1 - l k) * (E + e k) + l k * F) at h
    rw [hfix] at h
    exact h
  have hrb (k : ℕ) (x : DPlanar) :
      r k x + |dr k x| ≤ M * Real.exp (-d * ‖x.2‖ ^ 2) := by
    let B := M * Real.exp (-d * ‖x.2‖ ^ 2)
    have h₁ : p k x + |dp k x| ≤ B :=
      ((hp k).2.2.2.2.2 x).trans
        (d_gauss_weaken hA.le (le_max_left _ _) (min_le_left _ _) _)
    have h₂ : q x ≤ B := (hqb x).trans
      (d_gauss_weaken hC.le (le_max_right _ _) (min_le_right _ _) _)
    unfold r dr
    rw [abs_mul, abs_of_nonneg (hl' k)]
    change _ ≤ B
    linarith only [mul_le_mul_of_nonneg_left h₁ (hl' k),
      mul_le_mul_of_nonneg_left h₂ (hl k)]
  have hrder (k : ℕ) (x : Torus1) (v : Vec3) :
      HasDerivAt (fun y : ℝ => r k (x + (y : Torus1), v)) (dr k (x, v)) 0 := by
    have h := (((hp k).2.2.2.2.1 x v).const_mul (1 - l k)).add
      ((hqd x v).const_mul (l k))
    rw [mul_zero, add_zero] at h
    exact h
  have hqi : Integrable (fun x : DPlanar => ang x.2 ^ 2 * q x) := by
    have h := d_weight_int hq.meas hC.le zero_lt_one
      (ae_of_all _ fun x => by
        rw [abs_of_nonneg (hq.nn x)]
        exact hqb x)
    simpa only [abs_of_nonneg (hq.nn _)] using h
  have hqconv : DConv (fun _ : ℕ => fun x : DPlanar => ang x.2 ^ 2 * q x)
      (fun x : DPlanar => ang x.2 ^ 2 * q x) := by
    refine ⟨hqi, fun _ => hqi, ?_⟩
    simp
  have hlim' : Tendsto (fun k => 1 - l k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hmixed := d_conv_add (d_conv_scale hlim' hconv)
    (d_conv_scale hlim hqconv)
  have hrconv : Tendsto (fun k => ∫ x : DPlanar,
      ang x.2 ^ 2 * |r k x - n0 x|) atTop (𝓝 0) := by
    refine hmixed.2.2.congr' ?_
    filter_upwards with k
    apply integral_congr_ae
    filter_upwards with x
    simp only [one_mul, zero_mul, add_zero]
    have h :
        (1 - l k) * (ang x.2 ^ 2 * p k x) + l k * (ang x.2 ^ 2 * q x) -
          ang x.2 ^ 2 * n0 x = ang x.2 ^ 2 * (r k x - n0 x) := by
      unfold r
      ring
    rw [h, abs_mul, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨L, _, hL⟩ := d_poly_gauss hd
  refine ⟨M, d, r, dr, hM, hd, hrconv, ?_⟩
  intro k
  refine ⟨?_, hrc k, hdrc k,
    d_classical_weak (r k) (dr k) (hrc k) (hdrc k) (hrder k),
    hrder k, hrb k⟩
  have hr := hrm k
  refine ⟨hdat.hp, hr.meas, hr.nn, zero_lt_one, htemp, ?_,
    hr.mass, ?_, ?_⟩
  · apply lt_of_le_of_lt
      (d_gauss_weighted_bound Prod.snd (r k) hM.le hL ?_)
      ENNReal.ofReal_lt_top
    filter_upwards with x
    rw [abs_of_nonneg (hr.nn x)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hrb k x)
  · rw [one_smul]
    exact hr.mom
  · rw [one_mul]
    exact hr.energy

set_option maxHeartbeats 1600000 in
private lemma d_planar_family
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (a K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 dn0 : DPlanar → ℝ)
    (ha : 0 < a) (hK0 : 0 < K0) (hβ0 : 0 < β0) (htemp : 0 < temp)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hdmeas : Measurable dn0)
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ᵐ v : Vec3 ∂volume,
        ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbound : ∀ᵐ xv : DPlanar ∂volume,
      n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (A b : ℝ) (r dr : ℕ → DPlanar → ℝ) (F : ℕ → DPath) (f : DPath),
      0 < A ∧ 0 < b ∧
      IsMildPlanarSol 12 f ∧ f 0 = (fun x => a * n0 x) ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
      Tendsto (fun k => ∫ x : DPlanar, ang x.2 ^ 2 * |r k x - n0 x|)
        atTop (𝓝 0) ∧
      ∀ k, PlanarDatum 12 (r k) 1 u temp ∧
        Continuous (r k) ∧ Continuous (dr k) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
          ∀ v : Vec3, ∫ y in Ioc (0 : ℝ) 1, r k ((y : Torus1), v) * deriv φ y =
            -∫ y in Ioc (0 : ℝ) 1, dr k ((y : Torus1), v) * φ y) ∧
        (∀ x : Torus1, ∀ v : Vec3,
          HasDerivAt (fun y : ℝ => r k (x + (y : Torus1), v)) (dr k (x, v)) 0) ∧
        (∀ x, r k x + |dr k x| ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
        IsMildPlanarSol 12 (F k) ∧ F k 0 = (fun x => a * r k x) ∧
        (∀ t ≥ 0, ∀ᵐ x ∂volume,
          F k t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2)) := by
  classical
  obtain ⟨L, c, r, dr, hL, hc, hconv, hr⟩ :=
    d_mollify K0 β0 u temp n0 dn0 hK0 hβ0 htemp hdat hdmeas hderiv hbound
  let D := max K0 L
  let d := min β0 c
  have hD : 0 < D := hK0.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min hβ0 hc
  have hn : ∀ᵐ x ∂volume, n0 x ≤ D * Real.exp (-d * ‖x.2‖ ^ 2) := by
    filter_upwards [hbound] with x hx
    exact (le_add_of_nonneg_right (abs_nonneg (dn0 x))).trans
      (hx.trans (d_gauss_weaken hK0.le (le_max_left _ _) (min_le_left _ _) x.2))
  have hrb (k : ℕ) (x : DPlanar) :
      r k x + |dr k x| ≤ D * Real.exp (-d * ‖x.2‖ ^ 2) := by
    exact ((hr k).2.2.2.2.2 x).trans
      (d_gauss_weaken hL.le (le_max_right _ _) (min_le_right _ _) x.2)
  have hrg (k : ℕ) :
      ∀ᵐ x ∂volume, r k x ≤ D * Real.exp (-d * ‖x.2‖ ^ 2) := by
    filter_upwards with x
    exact (le_add_of_nonneg_right (abs_nonneg (dr k x))).trans (hrb k x)
  obtain ⟨K, β, hK, hβ, hsolve⟩ :=
    d_family_solver hZ2 hZ4 hZ5 hZ6 a D d u temp ha hD hd htemp
  obtain ⟨f, hf, hf0, hfg⟩ := hsolve n0 hdat hn
  choose F hF using (fun k => hsolve (r k) (hr k).1 (hrg k))
  let A := max D (K / a)
  let b := min d β
  have hA : 0 < A := hD.trans_le (le_max_left _ _)
  have hb : 0 < b := lt_min hd hβ
  have hKA : K ≤ a * A := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  have hweak (v : Vec3) :
      K * Real.exp (-β * ‖v‖ ^ 2) ≤ a * A * Real.exp (-b * ‖v‖ ^ 2) :=
    d_gauss_weaken hK.le hKA (min_le_right _ _) v
  refine ⟨A, b, r, dr, F, f, hA, hb, hf, hf0, ?_, hconv, ?_⟩
  · intro t ht
    filter_upwards [hfg t ht] with x hx
    exact hx.trans (hweak x.2)
  · intro k
    obtain ⟨hrd, hrc, hdrc, hrw, hrder, _⟩ := hr k
    obtain ⟨hsol, hzero, hg⟩ := hF k
    refine ⟨hrd, hrc, hdrc, hrw, hrder, ?_, hsol, hzero, ?_⟩
    · intro x
      exact (hrb k x).trans
        (d_gauss_weaken hD.le (le_max_left _ _) (min_le_left _ _) x.2)
    · intro t ht
      filter_upwards [hg t ht] with x hx
      exact hx.trans (hweak x.2)

set_option maxHeartbeats 3200000 in
private lemma d_kinetic_approximation
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (α K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 dn0 : Torus1 × Vec3 → ℝ)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0) (htemp : 0 < temp)
    (hdat : PlanarDatum 12 n0 1 u temp)
    (hdmeas : Measurable dn0)
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
      ∀ᵐ v : Vec3 ∂volume,
        ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
          -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r)
    (hbound : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
      n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (A β C2 C lam : ℝ)
      (p : ℕ → DPhase → ℝ)
      (n : ℕ → ℝ → DPhase → ℝ)
      (dp : ℕ → DPhase → Vec3)
      (g : ℝ → DPhase → ℝ),
      0 < A ∧ 0 < β ∧ 0 ≤ C2 ∧ 0 < C ∧ 0 < lam ∧
      DConv p (liftPlanar n0) ∧
      (∫ x, liftPlanar n0 x) = 1 ∧
      (∀ k, mass3D (p k) = 1 ∧ n k 0 = p k ∧
        IsSmoothDHMSol α (n k) ∧
        HasSpatialGrad3D (p k) (dp k) ∧ Continuous (dp k) ∧
        (∀ t ≥ 0, ∀ x, n k t x ≤ A * Real.exp (-β * ‖x.2‖ ^ 2)) ∧
        (∀ x, ‖dp k x‖ ≤ A * Real.exp (-β * ‖x.2‖ ^ 2))) ∧
      (∀ t ≥ 0, DConv (fun k => n k t) (g t) ∧
        (∀ k, (∫ x, n k t x) = 1) ∧
        (∀ x, 0 ≤ g t x) ∧
        (∫ x, g t x) = 1 ∧ Measurable (g t) ∧
        (∀ x : Torus3, (∫ v : Vec3, g t (x, v)) ≤ C2) ∧
        (∫ x : DPhase, |g t x - maxwellian 1 u temp x.2|) ≤
          C * Real.exp (-lam * t)) ∧
      (∫ x : DPhase, maxwellian 1 u temp x.2) = 1 := by
  classical
  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  obtain ⟨A, b, r, dr, F, f, hA, hb, hf, hf0, hfg, hconv, hall⟩ :=
    d_planar_family hZ2 hZ4 hZ5 hZ6 a K0 β0 u temp n0 dn0
      ha hK0 hβ0 htemp hdat hdmeas hderiv hbound
  have haA := mul_pos ha hA
  have hd := d_scaled_datum ha haA hb hdat hf hf0 (hfg 0 le_rfl)
  have hF (k : ℕ) : IsMildPlanarSol 12 (F k) :=
    (hall k).2.2.2.2.2.2.1
  have hF0 (k : ℕ) : F k 0 = fun x => a * r k x :=
    (hall k).2.2.2.2.2.2.2.1
  have hFg (k : ℕ) : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      F k t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2) :=
    (hall k).2.2.2.2.2.2.2.2
  have hFd (k : ℕ) : PlanarDatum 12 (F k 0) a u temp :=
    d_scaled_datum ha haA hb (hall k).1 (hF k) (hF0 k) (hFg k 0 le_rfl)
  have hsmooth (k : ℕ) :
      ∃ n : ℝ → DPhase → ℝ, IsSmoothDHMSol α n ∧
        n 0 = liftPlanar (r k) ∧
        (∀ t ≥ 0, ∀ x, n t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
        (∀ t ≥ 0, n t =ᵐ[volume] fun x => a⁻¹ * liftPlanar (F k t) x) := by
    obtain ⟨hr, hrc, hdrc, hw, _, hrb, hsol, he, hg⟩ := hall k
    exact lem_smooth hZ2 hZ4 hZ5 hZ6 α A b A b u temp
      hα hA hb hA hb htemp (r k) (dr k) hr hrc hdrc hw hrb
      (F k) hsol he hg
  choose n hn using hsmooth
  let p (k : ℕ) := liftPlanar (r k)
  let dp (k : ℕ) (x : DPhase) := liftPlanar (dr k) x • stdBasis 0
  let G (v : Vec3) := A * Real.exp (-b * ‖v‖ ^ 2)
  let C2 := ∫ v : Vec3, G v
  have hGi : Integrable G := (d_gauss_int hb).const_mul A
  have hGp (v : Vec3) : 0 ≤ G v := mul_nonneg hA.le (Real.exp_pos _).le
  have hC2 : 0 ≤ C2 := integral_nonneg hGp
  let g (t : ℝ) (x : DPhase) := min (a⁻¹ * liftPlanar (f t) x) (G x.2)
  have hge (t : ℝ) (ht : 0 ≤ t) :
      g t =ᵐ[volume] fun x => a⁻¹ * liftPlanar (f t) x := by
    filter_upwards [d_proj_mp.quasiMeasurePreserving.ae (hfg t ht)] with x hx
    apply min_eq_left
    rw [inv_mul_le_iff₀ ha]
    simpa only [G, d_proj, liftPlanar, mul_assoc] using hx
  have hgp (t : ℝ) (ht : 0 ≤ t) (x : DPhase) : 0 ≤ g t x :=
    le_min (mul_nonneg (inv_nonneg.mpr ha.le) (hf.nonneg t ht (d_proj x)))
      (hGp x.2)
  have hgm (t : ℝ) (ht : 0 ≤ t) : (∫ x, g t x) = 1 :=
    d_scaled_mass ha (d_slice hf t) (((lem_H hZ4 hf hd).1 t ht).1) (hge t ht)
  have hnm (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : (∫ x, n k t x) = 1 :=
    d_scaled_mass ha (d_slice (hF k) t)
      (((lem_H hZ4 (hF k) (hFd k)).1 t ht).1) ((hn k).2.2.2 t ht)
  have hm0 : (∫ x, liftPlanar n0 x) = 1 := by
    rw [d_lift_integral n0 hdat.meas]
    exact hdat.eq_mass
  have hpm (k : ℕ) : mass3D (p k) = 1 := by
    unfold mass3D p
    rw [d_lift_integral _ (hall k).1.meas]
    exact (hall k).1.eq_mass
  obtain ⟨R, hstab⟩ := d_planar_stability hZ4 haA hb
  have hinit (k : ℕ) :
      (∫ x : DPlanar, ang x.2 ^ 2 * |F k 0 x - f 0 x|) =
        a * ∫ x : DPlanar, ang x.2 ^ 2 * |r k x - n0 x| := by
    rw [hF0 k, hf0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    ring
  have hcv (t : ℝ) (ht : 0 ≤ t) : DConv (fun k => n k t) (g t) := by
    refine ⟨d_int_of_mass (hgm t ht), fun k => d_int_of_mass (hnm t ht k), ?_⟩
    have hlim := (tendsto_const_nhds (x := a⁻¹)).mul
      ((tendsto_const_nhds (x := Real.exp (R * t))).mul
        ((tendsto_const_nhds (x := a)).mul hconv))
    simp only [mul_zero] at hlim
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro k
    rw [d_scaled_dist ha (d_slice (hF k) t) (d_slice hf t)
      ((hn k).2.2.2 t ht) (hge t ht)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    have h := hstab (F k) f (hF k) hf (hFg k) hfg t ht
    rw [hinit k] at h
    exact h
  have hg0 : g 0 =ᵐ[volume] liftPlanar n0 := by
    filter_upwards [hge 0 le_rfl] with x hx
    rw [hx, hf0]
    exact inv_mul_cancel_left₀ ha.ne' _
  have hpcv : DConv p (liftPlanar n0) := by
    refine ⟨d_int_of_mass hm0, fun k => d_int_of_mass (hpm k), ?_⟩
    have he (k : ℕ) :
        (∫ x, |p k x - liftPlanar n0 x|) = ∫ x, |n k 0 x - g 0 x| := by
      rw [(hn k).2.1]
      apply integral_congr_ae
      filter_upwards [hg0] with x hx
      rw [hx]
    simp_rw [he]
    exact (hcv 0 le_rfl).2.2
  let M (x : DPlanar) := maxwellian a u temp x.2
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  obtain ⟨hMmass, C, lam, hC, hlam, hrelax⟩ :=
    d_planar_decay hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 haA hb hf hd hfg
  have hMe : (fun x : DPhase => maxwellian 1 u temp x.2) =ᵐ[volume]
      fun x => a⁻¹ * liftPlanar M x := by
    filter_upwards with x
    simp only [M, liftPlanar, maxwellian, one_mul, mul_assoc,
      inv_mul_cancel_left₀ ha.ne']
  refine ⟨A, b, C2, a⁻¹ * C, lam, p, n, dp, g,
    hA, hb, hC2, mul_pos (inv_pos.mpr ha) hC, hlam, hpcv, hm0, ?_, ?_,
    d_scaled_mass ha hMm hMmass hMe⟩
  · intro k
    obtain ⟨hr, _, hdrc, _, hder, hrb, _, _, _⟩ := hall k
    refine ⟨hpm k, (hn k).2.1, (hn k).1, ?_, ?_, (hn k).2.2.1, ?_⟩
    · intro x v i
      by_cases hi : i = 0
      · subst i
        simpa [p, dp, liftPlanar, stdBasis_apply, smul_eq_mul] using
          hder (x 0) v
      · have hi' : (0 : Fin 3) ≠ i := Ne.symm hi
        simpa [p, dp, liftPlanar, stdBasis_apply, hi, hi',
          Function.update_of_ne, smul_eq_mul] using
          (hasDerivAt_const (0 : ℝ) (r k (x 0, v)))
    · have hp : Continuous d_proj := by
        unfold d_proj
        fun_prop
      exact (hdrc.comp hp).smul continuous_const
    · intro x
      change ‖dr k (d_proj x) • stdBasis 0‖ ≤ _
      rw [norm_smul, stdBasis_norm, mul_one, Real.norm_eq_abs]
      exact (le_add_of_nonneg_left (hr.nonneg (d_proj x))).trans (hrb (d_proj x))
  · intro t ht
    refine ⟨hcv t ht, hnm t ht, hgp t ht, hgm t ht, ?_, ?_, ?_⟩
    · have hm : Measurable (liftPlanar (f t)) :=
        (d_slice hf t).comp d_proj_mp.measurable
      have hG : Measurable (fun x : DPhase => G x.2) := by
        unfold G
        fun_prop
      exact (measurable_const.mul hm).min hG
    · intro x
      exact d_integral_mono_nonneg (fun v => hgp t ht (x, v)) hGi
        (fun _ => min_le_right _ _)
    · rw [d_scaled_dist ha (d_slice hf t) hMm (hge t ht) hMe, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrelax t ht) (inv_nonneg.mpr ha.le)

private lemma d_limit_comparison
    {X : Type*} [MeasureSpace X] {f p : ℕ → X → ℝ} {g q : X → ℝ}
    (hf : DConv f g) (hp : DConv p q) (B : ℝ)
    (hb : ∀ k, (∫ x, |f k x - p k x|) ≤ B) :
    (∫ x, |g x - q x|) ≤ B := by
  have hlim := (hf.2.2.add (tendsto_const_nhds (x := B))).add hp.2.2
  simp only [zero_add, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards with k
  calc
    _ ≤ (∫ x, |g x - f k x|) + ∫ x, |f k x - q x| :=
      d_l1_triangle hf.1 (hf.2.1 k) hp.1
    _ ≤ (∫ x, |g x - f k x|) +
        ((∫ x, |f k x - p k x|) + ∫ x, |p k x - q x|) :=
      add_le_add_right (d_l1_triangle (hf.2.1 k) (hp.2.1 k) hp.1) _
    _ ≤ _ := by
      simp_rw [abs_sub_comm (g _) (f k _)]
      rw [← add_assoc]
      exact add_le_add_left (add_le_add_right (hb k) _) _

/-- **Theorem 2.5 (`thm:D`, Relaxation for Newtonian hard spheres in the Boltzmann–Grad limit):**
Proved from `thm_B_proved`, `thm_G_proved`, `lem_smooth`, `lem_L1stab`,
`l1_admissible_complement_le`, `l1_tensorPow_sub_le`, and `dhm : DHMInput`. -/
theorem thm_D_proved
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (dhm : DHMInput) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (α K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
        (n0 : Torus1 × Vec3 → ℝ) (dn0 : Torus1 × Vec3 → ℝ),
        0 < α → 0 < K0 → 0 < β0 → 0 < temp →
        PlanarDatum 12 n0 1 u temp →
        Measurable dn0 →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
          ∀ᵐ v : Vec3 ∂volume,
            ∫ r in Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
              -∫ r in Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r) →
        (∀ᵐ xv : Torus1 × Vec3 ∂volume,
          n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) →
        ∃ (C lam : ℝ), 0 < C ∧ 0 < lam ∧
        ∀ T : ℝ → ℝ,
        Tendsto T (nhdsWithin 0 (Ioi 0)) atTop →
        Tendsto (fun ε => T ε / Real.sqrt (Real.log |Real.log ε|))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (∀ ε ∈ Ioo (0 : ℝ) ε0,
            ∀ t ∈ Icc (0 : ℝ) (T ε),
              ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                (∫ z : Fin s → Torus3 × Vec3,
                  |dhm.corr (liftPlanar n0) α ε t s z -
                    tensorPowVel (maxwellian 1 u temp) s z|)
                  ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t)) ∧
          (∀ s : ℕ, 1 ≤ s →
            Tendsto
              (fun ε => ∫ z : Fin s → Torus3 × Vec3,
                |dhm.corr (liftPlanar n0) α ε (T ε) s z -
                  tensorPowVel (maxwellian 1 u temp) s z|)
              (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  classical
  obtain ⟨θ₀, hθ₀, hdhm⟩ := dhm.thm1
  let θ := min (θ₀ / 2) 1
  have hθ : 0 < θ := lt_min (by linarith) zero_lt_one
  have hθlt : θ < θ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ1 : θ ≤ 1 := min_le_right _ _
  refine ⟨θ, hθ, ?_⟩
  intro α K0 β0 u temp n0 dn0 hα hK0 hβ0 htemp hdat hdmeas hderiv hbound
  obtain ⟨A, β, C2, C, lam, p, n, dp, g,
    hA, hβ, hC2, hC, hlam, hpconv, hm0, hfamily, hg, hMmass⟩ :=
    d_kinetic_approximation hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3
      α K0 β0 u temp n0 dn0 hα hK0 hβ0 htemp hdat hdmeas hderiv hbound
  refine ⟨C, lam, hC, hlam, fun T hT hslow => ?_⟩
  obtain ⟨r, hr, hBG⟩ := hdhm α β A T hα hβ hA hslow
  let D := C2 * (4 * Real.pi / 3)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨δ, hδ, habs⟩ := d_absorb θ₀ θ D hθ hθlt hθ1 hD
  let ε0 := min r (min δ (1 / 2))
  have hε0 : 0 < ε0 := lt_min hr (lt_min hδ (by norm_num))
  let M : DPhase → ℝ := fun x => maxwellian 1 u temp x.2
  have hM : ∀ x, 0 ≤ M x :=
    fun x => (maxwellian_pos zero_lt_one htemp u x.2).le
  have hMi : Integrable M := d_int_of_mass hMmass
  have hpnonneg : ∀ k x, 0 ≤ p k x := by
    intro k x
    have hk := hfamily k
    have hnn := hk.2.2.1.2.2.1 0 le_rfl x
    rw [hk.2.1] at hnn
    exact hnn
  have hpmass : ∀ k, (∫ x, p k x) = 1 := fun k => (hfamily k).1
  have hn0 : ∀ x, 0 ≤ liftPlanar n0 x :=
    fun x => hdat.nonneg (x.1 0, x.2)
  let E : ℝ → ℝ → ℕ → ℝ := fun ε t s =>
    ∫ z : Fin s → DPhase,
      |dhm.corr (liftPlanar n0) α ε t s z -
        tensorPowVel (maxwellian 1 u temp) s z|
  have hmain : ∀ ε ∈ Ioo (0 : ℝ) ε0,
      ∀ t ∈ Icc (0 : ℝ) (T ε),
        ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
          E ε t s ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t) := by
    intro ε hε t ht s hs hslog
    have he := hε.1
    have her : ε < r := (lt_min_iff.mp hε.2).1
    have hed : ε < δ := (lt_min_iff.mp (lt_min_iff.mp hε.2).2).1
    have hehalf : ε ≤ 1 / 2 :=
      (lt_min_iff.mp (lt_min_iff.mp hε.2).2).2.le
    obtain ⟨htconv, htmass, htpos, hgm, hgmeas, hgdens, hrelax⟩ :=
      hg t ht.1
    have hnt : ∀ k x, 0 ≤ n k t x :=
      fun k x => (hfamily k).2.2.1.2.2.1 t ht.1 x
    have hcorr := d_corr_conv dhm α ε t s hα he ht.1
      hpconv hpnonneg hn0 hpmass hm0
    have hten := d_conv_tensor htconv hnt htpos htmass hgm s
    have hind := d_conv_indicator hten (d_admissible_meas s ε)
    have hstep3 :
        (∫ z : Fin s → DPhase,
          |dhm.corr (liftPlanar n0) α ε t s z -
            (admissibleSet s ε).indicator (tensorPow3D (g t) s) z|) ≤
          ε ^ θ₀ := by
      apply d_limit_comparison hcorr hind
      intro k
      obtain ⟨hm, hnzero, hsol, hgrad, hcont, hng, hdg⟩ := hfamily k
      exact hBG (p k) (n k) (dp k) hm hnzero hsol hgrad hcont hng hdg
        ε ⟨he, her⟩ t ht s hs hslog
    have hstep4 := l1_admissible_complement_le s C2 ε hC2 he hehalf
      (g t) hgmeas htpos htconv.1 hgm hgdens
    have hstep5 := l1_tensorPow_sub_le s (g t) M htpos hM
      htconv.1 hMi hgm hMmass
    have hstep4' :
        (∫ z : Fin s → DPhase,
          |(admissibleSet s ε).indicator (tensorPow3D (g t) s) z -
            tensorPow3D (g t) s z|) ≤ D * (s : ℝ) ^ 2 * ε ^ 3 := by
      simpa only [D, abs_sub_comm] using hstep4
    have hstep5' :
        (∫ z : Fin s → DPhase,
          |tensorPow3D (g t) s z - tensorPow3D M s z|) ≤
          C * (s : ℝ) * Real.exp (-lam * t) := by
      calc
        _ ≤ (s : ℝ) * (∫ x, |g t x - M x|) := hstep5
        _ ≤ (s : ℝ) * (C * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_left hrelax (Nat.cast_nonneg s)
        _ = _ := by ring
    have hMten := d_tensor_int s (g := M) hMmass
    have htri₁ := d_l1_triangle hcorr.1 hind.1 hMten
    have htri₂ := d_l1_triangle hind.1 hten.1 hMten
    have ha := habs ε ⟨he, hed⟩ s hslog
    change (∫ z : Fin s → DPhase,
      |dhm.corr (liftPlanar n0) α ε t s z - tensorPow3D M s z|) ≤ _
    calc
      _ ≤ (∫ z : Fin s → DPhase,
          |dhm.corr (liftPlanar n0) α ε t s z -
            (admissibleSet s ε).indicator (tensorPow3D (g t) s) z|) +
          ∫ z : Fin s → DPhase,
            |(admissibleSet s ε).indicator (tensorPow3D (g t) s) z -
              tensorPow3D M s z| := htri₁
      _ ≤ ε ^ θ₀ + (D * (s : ℝ) ^ 2 * ε ^ 3 +
          C * (s : ℝ) * Real.exp (-lam * t)) :=
        add_le_add hstep3 (htri₂.trans (add_le_add hstep4' hstep5'))
      _ ≤ _ := by
        rw [← add_assoc]
        exact add_le_add_left ha _
  refine ⟨ε0, hε0, hmain, ?_⟩
  intro s hs
  exact d_fixed_limit θ C lam ε0 hθ hlam hε0 T hT E
    (fun ε t s => integral_nonneg (fun _ => abs_nonneg _)) hmain s hs

end BoltzmannRelaxation
