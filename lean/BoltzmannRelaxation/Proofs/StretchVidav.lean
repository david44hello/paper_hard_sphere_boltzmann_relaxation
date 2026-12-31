-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchMild
public import BoltzmannRelaxation.Proofs.StretchDrift
public import BoltzmannRelaxation.Proofs.PartB_LinearVidav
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

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_drift_cost (R : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ a : ℝ, a ≤ -κ →
      ∀ x : Torus3, ∀ f : Torus3 → ℝ≥0∞, Measurable f →
        (∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + v_cDrift a v)) ≤
          ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/κ))).toReal) * ∫⁻ y : Torus3, f y := by
  let U := Metric.closedBall (0 : Vec3) (R + 2 / κ)
  have hU : (volume : Measure Vec3) U ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) (R + 2 / κ)).measure_lt_top.ne

  intro a ha x f hf
  let J := ∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + v_cDrift a v)
  have hm : Measurable (Function.uncurry
      (fun (y : Torus3) (v : Vec3) => f (y + v_cDrift a v))) := by
    apply hf.comp
    unfold v_cDrift
    fun_prop
  have he : ∀ v : Vec3, (∫⁻ y : Torus3, f (y + v_cDrift a v)) =
      ∫⁻ y : Torus3, f y := by
    intro v
    have hmp : MeasurePreserving (fun y : Torus3 => y + v_cDrift a v)
        volume volume := measurePreserving_add_right volume _
    rw [← lintegral_map hf hmp.measurable, hmp.map_eq]
  calc
    J = ∫⁻ _y : Torus3, J := by
      rw [lintegral_const, c_torus_volume, mul_one]
    _ ≤ ∫⁻ y : Torus3, ∫⁻ v in U, f (y + v_cDrift a v) := by
      apply lintegral_mono
      intro y
      exact v_c_drift_translate hκ ha x y hf
    _ = ∫⁻ v in U, ∫⁻ y : Torus3, f (y + v_cDrift a v) :=
      c_swap_lintegral volume (volume.restrict U)
        (fun y v => f (y + v_cDrift a v)) hm
    _ = _ := by
      simp_rw [he]
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_toReal hU, mul_comm]

private lemma v_lin_char_joint_meas {E : ℝ → NearPhase → ℝ≥0∞} (hE : Measurable (Function.uncurry E))
    (s : ℝ) (y : Torus3) :
    Measurable (fun p : (ℝ × Vec3) × Vec3 => E p.1.1 ((v_shift3D (p.1.1 - s) (y, p.1.2)).1, p.2)) := by
  have h1 : Measurable (fun p : (ℝ × Vec3) × Vec3 => (v_shift3D (p.1.1 - s) (y, p.1.2)).1) :=
    measurable_fst.comp (v_near_shift3D_meas.comp
      ((measurable_fst.fst.sub measurable_const).prodMk (measurable_const.prodMk measurable_fst.snd)))
  exact hE.comp (measurable_fst.fst.prodMk (h1.prodMk measurable_snd))

private lemma v_lin_vidav_inner
    {E : ℝ → NearPhase → ℝ≥0∞} (hEm : Measurable (Function.uncurry E))
    {c lam T R δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hlc : lam ≤ c / 2) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A J b Cm : ℝ≥0∞}
    (hmass : ∀ r ∈ Icc (0 : ℝ) T, (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
      Cm * A * ENNReal.ofReal (Real.exp (-lam * r)))
    (hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, E s z ≤ J * ENNReal.ofReal (Real.exp (-lam * s)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (y : Torus3) :
    (∫⁻ w in Metric.closedBall (0 : Vec3) R, b * ∫⁻ r in Ioc (0 : ℝ) s,
        ENNReal.ofReal (Real.exp (-c * (s - r))) *
          (b * ∫⁻ w' in Metric.closedBall (0 : Vec3) R, E r ((v_shift3D (r - s) (y, w)).1, w'))) ≤
      (J * (b * b * volume (Metric.closedBall (0 : Vec3) R) * volume (Metric.closedBall (0 : Vec3) R) *
          ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) +
        A * (b * b * ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal) * Cm * ENNReal.ofReal (2 / c))) *
        ENNReal.ofReal (Real.exp (-lam * s)) := by
  let Bl := Metric.closedBall (0 : Vec3) R
  let V := volume Bl
  let Q := ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal)
  let e : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-lam * r))
  let ec : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-c * (s - r)))
  let Θ : ℝ → Torus3 → ℝ≥0∞ := fun r x => ∫⁻ w' in Bl, E r (x, w')
  have hecm : Measurable ec := by unfold ec; fun_prop
  have hem : Measurable e := by unfold e; fun_prop
  have hΘm : Measurable (fun p : ℝ × Vec3 => Θ p.1 (v_shift3D (p.1 - s) (y, p.2)).1) :=
    (v_lin_char_joint_meas hEm s y).lintegral_prod_right'
  have hΘs (r : ℝ) : Measurable (Θ r) := by
    have h1 : Measurable (fun p : Torus3 × Vec3 => E r (p.1, p.2)) :=
      hEm.comp (measurable_const.prodMk measurable_id)
    exact h1.lintegral_prod_right'
  have hswap : (∫⁻ w in Bl, b * ∫⁻ r in Ioc (0 : ℝ) s,
        ec r * (b * Θ r (v_shift3D (r - s) (y, w)).1)) =
      ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * b * ∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1) := by
    have hjm : Measurable (fun p : Vec3 × ℝ => b * (ec p.2 * (b * Θ p.2 (v_shift3D (p.2 - s) (y, p.1)).1))) :=
      ((hecm.comp measurable_snd).mul ((hΘm.comp measurable_swap).const_mul b)).const_mul b
    have h1 (w : Vec3) : b * ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * Θ r (v_shift3D (r - s) (y, w)).1) =
        ∫⁻ r in Ioc (0 : ℝ) s, b * (ec r * (b * Θ r (v_shift3D (r - s) (y, w)).1)) := by
      refine (lintegral_const_mul b ?_).symm
      exact hecm.mul ((hΘm.comp (measurable_id.prodMk measurable_const)).const_mul b)
    simp_rw [h1]
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    refine lintegral_congr fun r => ?_
    have h2 : Measurable (fun w : Vec3 => Θ r (v_shift3D (r - s) (y, w)).1) :=
      hΘm.comp (measurable_const.prodMk measurable_id)
    have h3 (w : Vec3) : b * (ec r * (b * Θ r (v_shift3D (r - s) (y, w)).1)) =
        (ec r * (b * b)) * Θ r (v_shift3D (r - s) (y, w)).1 := by ring
    simp_rw [h3]
    rw [lintegral_const_mul _ h2]
    ring
  have hinner (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
      (∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1) ≤
        (Ioc (s - δ) s).indicator (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r +
          Q * (Cm * A * e r) := by
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans hs.2⟩
    by_cases hd : s - δ < r
    · rw [Set.indicator_of_mem (show r ∈ Ioc (s - δ) s from ⟨hd, hr.2⟩)]
      refine le_add_right ?_
      have h1 (x : Torus3) : Θ r x ≤ V * (J * e r) := by
        calc Θ r x ≤ ∫⁻ _ in Bl, J * e r := lintegral_mono fun w => hJ r hrT (x, w)
          _ = V * (J * e r) := by rw [setLIntegral_const, mul_comm]
      have h2 : e r ≤ ENNReal.ofReal (Real.exp lam) * e s := by
        unfold e
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith
      calc (∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1)
          ≤ ∫⁻ _ in Bl, V * (J * e r) := lintegral_mono fun w => h1 _
        _ = V * V * J * e r := by rw [setLIntegral_const]; ring
        _ ≤ V * V * J * (ENNReal.ofReal (Real.exp lam) * e s) := by gcongr
    · push Not at hd
      refine le_add_left ?_
      have hτ : 0 < s - r := by linarith
      have h1 := v_drift_cost R hδ (r-s) (by linarith) y (Θ r) (hΘs r)
      exact h1.trans (mul_le_mul' le_rfl (hmass r hrT))
  have hbound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
      ec r * (b * b * ∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1) ≤
        (Ioc (s - δ) s).indicator (fun _ => b * b * (V * V * J * (ENNReal.ofReal (Real.exp lam) * e s))) r +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by
    have h1 : ec r ≤ 1 := by
      unfold ec
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
      nlinarith [hr.2]
    have h2 := hinner r hr
    calc ec r * (b * b * ∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1)
        ≤ ec r * (b * b * ((Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r + Q * (Cm * A * e r))) := by gcongr
      _ = ec r * (b * b * (Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r) +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by ring
      _ ≤ 1 * (b * b * (Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r) +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by gcongr
      _ = _ := by
          rw [one_mul]
          congr 1
          by_cases hm : r ∈ Ioc (s - δ) s
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  change (∫⁻ w in Bl, b * ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * Θ r (v_shift3D (r - s) (y, w)).1)) ≤
    (J * (b * b * V * V * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) +
      A * (b * b * Q * Cm * ENNReal.ofReal (2 / c))) * e s
  rw [hswap]
  let X : ℝ≥0∞ := b * b * (V * V * J * (ENNReal.ofReal (Real.exp lam) * e s))
  calc (∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * b * ∫⁻ w in Bl, Θ r (v_shift3D (r - s) (y, w)).1))
      ≤ ∫⁻ r in Ioc (0 : ℝ) s, ((Ioc (s - δ) s).indicator (fun _ => X) r +
          (b * b * Q * (Cm * A)) * (ec r * e r)) :=
        setLIntegral_mono' measurableSet_Ioc hbound
    _ = (∫⁻ r in Ioc (0 : ℝ) s, (Ioc (s - δ) s).indicator (fun _ => X) r) +
          (b * b * Q * (Cm * A)) * ∫⁻ r in Ioc (0 : ℝ) s, ec r * e r := by
        have hm : Measurable (fun r : ℝ => ec r * e r) := hecm.mul hem
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_const_mul _ hm]
    _ ≤ X * ENNReal.ofReal δ + (b * b * Q * (Cm * A)) * (ENNReal.ofReal (2 / c) * e s) := by
        gcongr
        · calc (∫⁻ r in Ioc (0 : ℝ) s, (Ioc (s - δ) s).indicator (fun _ => X) r)
              ≤ ∫⁻ r, (Ioc (s - δ) s).indicator (fun _ => X) r := setLIntegral_le_lintegral _ _
            _ = X * ENNReal.ofReal δ := by
                rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
                  sub_sub_cancel]
        · exact lin_exp_conv hc hlc hs.1
    _ = _ := by unfold X; ring

private lemma v_lin_vidav_core
    {E : ℝ → NearPhase → ℝ≥0∞} (hEm : Measurable (Function.uncurry E))
    {ρN ρR : Vec3 → Vec3 → ℝ≥0∞} (hNm : Measurable (Function.uncurry ρN))
    (hRm : Measurable (Function.uncurry ρR))
    {c lam T R δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hlc : lam ≤ c / 2) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A J ε C1 b Cm : ℝ≥0∞}
    (hC1 : ∀ v, (∫⁻ w, ρN v w) ≤ C1) (hε : ∀ v, (∫⁻ w, ρR v w) ≤ ε)
    (hbd : ∀ v w, ρN v w ≤ (Metric.closedBall (0 : Vec3) R).indicator (fun _ => b) w)
    (hDuh : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : NearPhase,
      E t z ≤ A * ENNReal.ofReal (Real.exp (-c * t)) +
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
          ∫⁻ w, (ρN z.2 w + ρR z.2 w) * E s ((v_shift3D (s - t) z).1, w))
    (hmass : ∀ r ∈ Icc (0 : ℝ) T, (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
      Cm * A * ENNReal.ofReal (Real.exp (-lam * r)))
    (hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, E s z ≤ J * ENNReal.ofReal (Real.exp (-lam * s))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, E t z ≤
      (A * (1 + ENNReal.ofReal (2 / c) * (C1 +
          b * b * ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal) * Cm * ENNReal.ofReal (2 / c))) +
        J * (ENNReal.ofReal (2 / c) * (ε + C1 * ε * ENNReal.ofReal (2 / c) +
          b * b * volume (Metric.closedBall (0 : Vec3) R) * volume (Metric.closedBall (0 : Vec3) R) *
            ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)))) *
        ENNReal.ofReal (Real.exp (-lam * t)) := by
  let Bl := Metric.closedBall (0 : Vec3) R
  let D := ENNReal.ofReal (2 / c)
  let e : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-lam * r))
  let KJ := b * b * volume Bl * volume Bl * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)
  let KA := b * b * ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal) * Cm * D
  have hem : Measurable e := by unfold e; fun_prop
  have hecm (t : ℝ) : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-c * (t - s)))) := by fun_prop
  have hce (t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal (Real.exp (-c * t)) ≤ e t :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hNs (v : Vec3) : Measurable (ρN v) := hNm.comp (measurable_const.prodMk measurable_id)
  have hRs (v : Vec3) : Measurable (ρR v) := hRm.comp (measurable_const.prodMk measurable_id)
  have hEs (s : ℝ) (x : Torus3) : Measurable (fun w => E s (x, w)) :=
    hEm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  -- the small kernel
  have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (v : Vec3) (x : Torus3) :
      (∫⁻ w, (ρN v w + ρR v w) * E s (x, w)) ≤ (∫⁻ w, ρN v w * E s (x, w)) + ε * J * e s := by
    simp_rw [add_mul]
    have hm : Measurable (fun w => ρN v w * E s (x, w)) := (hNs v).mul (hEs s x)
    rw [lintegral_add_left hm]
    gcongr
    calc (∫⁻ w, ρR v w * E s (x, w)) ≤ ∫⁻ w, ρR v w * (J * e s) :=
          lintegral_mono fun w => by dsimp only; gcongr; exact hJ s hs (x, w)
      _ = (∫⁻ w, ρR v w) * (J * e s) := lintegral_mul_const _ (hRs v)
      _ ≤ ε * (J * e s) := by gcongr; exact hε v
      _ = ε * J * e s := by ring
  -- the bounded kernel, estimated after a second use of Duhamel's formula
  have hmain (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (v : Vec3) (y : Torus3) :
      (∫⁻ w, ρN v w * E s (y, w)) ≤ (C1 * (A + ε * J * D) + (J * KJ + A * KA)) * e s := by
    let Z : Vec3 → ℝ≥0∞ := fun w => ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (Real.exp (-c * (s - r))) *
      (b * ∫⁻ w' in Bl, E r ((v_shift3D (r - s) (y, w)).1, w'))
    have hZm : Measurable Z := by
      have h1 : Measurable (fun p : ℝ × Vec3 => ∫⁻ w' in Bl, E p.1 ((v_shift3D (p.1 - s) (y, p.2)).1, w')) :=
        (v_lin_char_joint_meas hEm s y).lintegral_prod_right'
      have h2 : Measurable (fun p : Vec3 × ℝ => ENNReal.ofReal (Real.exp (-c * (s - p.2))) *
          (b * ∫⁻ w' in Bl, E p.2 ((v_shift3D (p.2 - s) (y, p.1)).1, w'))) :=
        ((hecm s).comp measurable_snd).mul ((h1.comp measurable_swap).const_mul b)
      exact h2.lintegral_prod_right'
    have hE (w : Vec3) : E s (y, w) ≤ (A + ε * J * D) * e s + Z w := by
      have h1 := hDuh s hs (y, w)
      have h2 (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
          ENNReal.ofReal (Real.exp (-c * (s - r))) *
            (∫⁻ w', (ρN w w' + ρR w w') * E r ((v_shift3D (r - s) (y, w)).1, w')) ≤
          (ε * J) * (ENNReal.ofReal (Real.exp (-c * (s - r))) * e r) +
            ENNReal.ofReal (Real.exp (-c * (s - r))) *
              (b * ∫⁻ w' in Bl, E r ((v_shift3D (r - s) (y, w)).1, w')) := by
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans hs.2⟩
        have h3 := hsmall r hrT w (v_shift3D (r - s) (y, w)).1
        have h4 : (∫⁻ w', ρN w w' * E r ((v_shift3D (r - s) (y, w)).1, w')) ≤
            b * ∫⁻ w' in Bl, E r ((v_shift3D (r - s) (y, w)).1, w') := by
          rw [← lintegral_const_mul _ (hEs r _), ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun w' => ?_
          have h5 := hbd w w'
          by_cases hw' : w' ∈ Bl
          · rw [Set.indicator_of_mem hw'] at h5 ⊢
            gcongr
          · rw [Set.indicator_of_notMem hw'] at h5 ⊢
            rw [le_antisymm h5 bot_le, zero_mul]
        calc _ ≤ ENNReal.ofReal (Real.exp (-c * (s - r))) *
              ((b * ∫⁻ w' in Bl, E r ((v_shift3D (r - s) (y, w)).1, w')) + ε * J * e r) := by
              gcongr; exact h3.trans (by gcongr)
          _ = _ := by ring
      have h6 : (∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (Real.exp (-c * (s - r))) *
            (∫⁻ w', (ρN w w' + ρR w w') * E r ((v_shift3D (r - s) (y, w)).1, w'))) ≤
          (ε * J) * (D * e s) + Z w := by
        refine (setLIntegral_mono' measurableSet_Ioc h2).trans ?_
        have hm : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-c * (s - r))) * e r) :=
          (hecm s).mul hem
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
        gcongr
        exact lin_exp_conv hc hlc hs.1
      calc E s (y, w) ≤ A * ENNReal.ofReal (Real.exp (-c * s)) + ((ε * J) * (D * e s) + Z w) :=
            h1.trans (by gcongr)
        _ ≤ A * e s + ((ε * J) * (D * e s) + Z w) := by gcongr; exact hce s hs.1
        _ = _ := by ring
    calc (∫⁻ w, ρN v w * E s (y, w))
        ≤ ∫⁻ w, (ρN v w * ((A + ε * J * D) * e s) + ρN v w * Z w) :=
          lintegral_mono fun w => by
            dsimp only
            rw [← mul_add]
            gcongr
            exact hE w
      _ = (∫⁻ w, ρN v w) * ((A + ε * J * D) * e s) + ∫⁻ w, ρN v w * Z w := by
          rw [lintegral_add_left ((hNs v).mul_const _), lintegral_mul_const _ (hNs v)]
      _ ≤ C1 * ((A + ε * J * D) * e s) + (J * KJ + A * KA) * e s := by
          gcongr
          · exact hC1 v
          · calc (∫⁻ w, ρN v w * Z w) ≤ ∫⁻ w in Bl, b * Z w := by
                  rw [← lintegral_indicator measurableSet_closedBall]
                  refine lintegral_mono fun w => ?_
                  have h5 := hbd v w
                  by_cases hw : w ∈ Bl
                  · rw [Set.indicator_of_mem hw] at h5 ⊢
                    gcongr
                  · rw [Set.indicator_of_notMem hw] at h5 ⊢
                    rw [le_antisymm h5 bot_le, zero_mul]
              _ ≤ _ := v_lin_vidav_inner hEm hc hlam hlc hR hδ hδ1 hmass hJ hs y
      _ = _ := by ring
  intro t ht z
  let K0 := C1 * (A + ε * J * D) + (J * KJ + A * KA) + ε * J
  have h1 : (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
      ∫⁻ w, (ρN z.2 w + ρR z.2 w) * E s ((v_shift3D (s - t) z).1, w)) ≤ K0 * (D * e t) := by
    calc _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, K0 * (ENNReal.ofReal (Real.exp (-c * (t - s))) * e s) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
          have h2 := (hsmall s hsT z.2 (v_shift3D (s - t) z).1).trans
            (add_le_add_left (hmain s hsT z.2 (v_shift3D (s - t) z).1) _)
          calc _ ≤ ENNReal.ofReal (Real.exp (-c * (t - s))) *
                ((C1 * (A + ε * J * D) + (J * KJ + A * KA)) * e s + ε * J * e s) := by gcongr
            _ = _ := by unfold K0; ring
      _ = K0 * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) * e s :=
          lintegral_const_mul _ ((hecm t).mul hem)
      _ ≤ K0 * (D * e t) := by gcongr; exact lin_exp_conv hc hlc ht.1
  calc E t z ≤ A * ENNReal.ofReal (Real.exp (-c * t)) + K0 * (D * e t) := (hDuh t ht z).trans (by gcongr)
    _ ≤ A * e t + K0 * (D * e t) := by gcongr; exact hce t ht.1
    _ = (A * (1 + D * (C1 + KA)) + J * (D * (ε + C1 * ε * D + KJ))) * e t := by unfold K0; ring

private lemma v_lin_X_exp_decay
    (hZ5 : ZhuCarlemanZ5) {m0 temp Llin CY lam1 : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin) (hCY : 0 < CY) (hlam1 : 0 < lam1)
 :
    let M := maxwellian m0 u temp
    ∃ CX lam0 : ℝ, 0 < CX ∧ 0 < lam0 ∧ ∀ [sv : Stretch], ∀
    (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ)
    (hS : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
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
            (fun w => S g0 s ((v_shift3D s z).1, w)) z.2))
    (hY : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g0 z| ≤ A) →
      NearZeroMoments g0 →
      ∀ t ≥ 0, (∫ z : NearPhase, S g0 t z ^ 2 / maxwellian m0 u temp z.2) ≤
        (CY * Real.exp (-lam1 * t)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / maxwellian m0 u temp z.2),
      ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        NearZeroMoments g0 →
        ∀ t ≥ 0, ∀ z : NearPhase,
          linXWeight M z.2 * |S g0 t z| ≤ CX * Real.exp (-lam0 * t) * A := by
  intro M
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  obtain ⟨c, hc, hν_ang⟩ := near_nu_M_ang_lower m0 temp u hm0 htemp
  have hν (v : Vec3) : c ≤ nu M v :=
    (le_mul_of_one_le_right hc.le (one_le_ang v)).trans (hν_ang v)
  obtain ⟨Ck, hCk, hcut⟩ := lin_row_cutoffs m0 temp u hm0 htemp
  let lam : ℝ := min (c / 2) lam1
  have hlam : 0 < lam := lt_min (by positivity) hlam1
  have hlc : lam ≤ c / 2 := min_le_left _ _
  have hl1 : lam ≤ lam1 := min_le_right _ _
  -- the cutoff level
  let X1 : ℝ := 2 / c * (1 + (Ck + 1) * (2 / c))
  have hX1 : 0 < X1 := by unfold X1; positivity
  let N : ℕ := Nat.ceil (4 * X1) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNX : X1 * (N : ℝ)⁻¹ ≤ 1 / 4 := by
    have h1 : 4 * X1 ≤ (N : ℝ) := by
      unfold N; push_cast; linarith [Nat.le_ceil (4 * X1)]
    rw [mul_inv_le_iff₀ (Nat.cast_pos.mpr hN)]
    linarith
  obtain ⟨kN, kR, R, b, hR, hb, hkNm, hkRm, hsplit, hC1, hε, hbd⟩ := hcut N hN
  let Vr : ℝ := (volume (Metric.closedBall (0 : Vec3) R)).toReal
  have hVr : 0 ≤ Vr := ENNReal.toReal_nonneg
  have hV : volume (Metric.closedBall (0 : Vec3) R) = ENNReal.ofReal Vr :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  let X2 : ℝ := 2 / c * (b * b * Vr * Vr * Real.exp lam)
  have hX2 : 0 ≤ X2 := by unfold X2; positivity
  let δ : ℝ := min 1 (1 / (4 * (X2 + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδX : X2 * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (X2 + 1)) := min_le_right _ _
    calc X2 * δ ≤ X2 * (1 / (4 * (X2 + 1))) := mul_le_mul_of_nonneg_left h1 hX2
      _ = (1 / 4) * (X2 / (X2 + 1)) := by field_simp
      _ ≤ (1 / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_one (by positivity)]; linarith
      _ = 1 / 4 := mul_one _
  -- the mass constant
  let Jw : ℝ := ∫ v : Vec3, nearWeight v
  have hJw : 0 ≤ Jw := integral_nonneg fun _ => by unfold nearWeight; positivity
  let Cm : ℝ := (Vr + (1 + R ^ 2) ^ 2) * (CY * (Jw + 1))
  have hCm : 0 ≤ Cm := by unfold Cm; positivity
  let CC : ℝ := 1 + 2 / c * ((Ck + 1) + b * b * (volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal * Cm * (2 / c))
  have hCC : 0 < CC := by unfold CC; positivity
  have hCC_eq : (1 + ENNReal.ofReal (2 / c) * (ENNReal.ofReal (Ck + 1) +
      ENNReal.ofReal b * ENNReal.ofReal b * ENNReal.ofReal ((volume (Metric.closedBall (0 : Vec3) (R+2/δ))).toReal) *
        ENNReal.ofReal Cm * ENNReal.ofReal (2 / c))) = ENNReal.ofReal CC := by
    unfold CC
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hκ : ENNReal.ofReal (2 / c) * (ENNReal.ofReal (N : ℝ)⁻¹ +
      ENNReal.ofReal (Ck + 1) * ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (2 / c) +
      ENNReal.ofReal b * ENNReal.ofReal b * volume (Metric.closedBall (0 : Vec3) R) *
        volume (Metric.closedBall (0 : Vec3) R) * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) ≤
      ENNReal.ofReal (1 / 2) := by
    have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
    rw [hV, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 / c * ((N : ℝ)⁻¹ + (Ck + 1) * (N : ℝ)⁻¹ * (2 / c) +
        b * b * Vr * Vr * δ * Real.exp lam) = X1 * (N : ℝ)⁻¹ + X2 * δ := by
      unfold X1 X2; ring
    rw [h1]; linarith
  refine ⟨2 * CC, lam, by positivity, hlam, ?_⟩
  intro sv S hS hY g0 A hA hg0m hg0b hg0z t ht z
  obtain ⟨hSm, _, hSb, hSd, _⟩ := hS g0 A hA hg0m hg0b
  rcases hA.eq_or_lt with hA0 | hApos
  · have h1 := hSb t ht z
    rw [← hA0] at h1 ⊢
    simpa only [mul_zero, zero_mul] using h1
  let E : ℝ → NearPhase → ℝ≥0∞ := fun s z => ENNReal.ofReal (linXWeight M z.2 * |S g0 s z|)
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hEm : Measurable (Function.uncurry E) :=
    ENNReal.measurable_ofReal.comp (((linXWeight_meas hMm).comp measurable_snd.snd).mul
      (continuous_abs.measurable.comp hSm))
  have hDuh : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : NearPhase,
      E r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-c * r)) +
        ∫⁻ s in Ioc (0 : ℝ) r, ENNReal.ofReal (Real.exp (-c * (r - s))) *
          ∫⁻ w, (linRowENN kN z.2 w + linRowENN kR z.2 w) * E s ((v_shift3D (s - r) z).1, w) := by
    intro r hr z
    have h1 := lin_duh_lintegral (hν z.2) (linXWeight_pos (hMp z.2)).le hr.1
      (hg0b (v_shift3D (-r) z)) (fun s => linOpK M (fun w => S g0 s ((v_shift3D (s - r) z).1, w)) z.2)
    change ENNReal.ofReal (linXWeight M z.2 * |S g0 r z|) ≤ _
    rw [hSd r hr.1 z]
    refine h1.trans (add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_))
    gcongr
    have hAs : 0 ≤ 2 * A * Real.exp (Llin * s) := by positivity
    have hsl : LinXBound M (2 * A * Real.exp (Llin * s)) (fun w => S g0 s ((v_shift3D (s - r) z).1, w)) :=
      ⟨hSm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hSb s hs.1.le ((v_shift3D (s - r) z).1, w)⟩
    refine (lin_K_row_bound hZ5 hm0 htemp hAs hsl z.2).trans (lintegral_mono fun w => ?_)
    dsimp only
    gcongr
    unfold linRowENN
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsplit z.2 w) (by positivity))
  have hmass : ∀ r ∈ Icc (0 : ℝ) t,
      (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
        ENNReal.ofReal Cm * ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-lam * r)) := by
    intro r hr
    have hrm : Measurable (S g0 r) := hSm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hri, _⟩ := lin_phase_sq hm0 htemp (by positivity) hrm (hSb r hr.1)
    obtain ⟨_, h0⟩ := lin_phase_sq hm0 htemp hA hg0m hg0b
    let Kc : ℝ := CY * (Jw + 1) * A * Real.exp (-lam1 * r)
    have hKc : 0 < Kc := by unfold Kc; positivity
    have h1 := hY g0 A hA hg0m hg0b hg0z r hr.1
    have h2 : (∫ z : NearPhase, S g0 r z ^ 2 / M z.2) ≤ Kc ^ 2 := by
      refine h1.trans ?_
      calc (CY * Real.exp (-lam1 * r)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / M z.2
          ≤ (CY * Real.exp (-lam1 * r)) ^ 2 * (A ^ 2 * Jw) := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
        _ = ((CY * Real.exp (-lam1 * r)) * A) ^ 2 * Jw := by ring
        _ ≤ ((CY * Real.exp (-lam1 * r)) * A) ^ 2 * (Jw + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = Kc ^ 2 := by unfold Kc; ring
    refine (lin_mass_bound (R := R) hm0 htemp hKc hrm hri h2).trans ?_
    rw [← ENNReal.ofReal_mul hCm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-lam1 * r) ≤ Real.exp (-lam * r) :=
      Real.exp_le_exp.mpr (by nlinarith [hr.1])
    calc (Vr + (1 + R ^ 2) ^ 2) * Kc
        = Cm * A * Real.exp (-lam1 * r) := by unfold Cm Kc; ring
      _ ≤ Cm * A * Real.exp (-lam * r) := mul_le_mul_of_nonneg_left h3 (by positivity)
  let J0 : ℝ := 2 * A * Real.exp ((Llin + lam) * t)
  have hJ0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, E s z ≤
      ENNReal.ofReal J0 * ENNReal.ofReal (Real.exp (-lam * s)) := by
    intro s hs z
    rw [← ENNReal.ofReal_mul (by unfold J0; positivity)]
    refine ENNReal.ofReal_le_ofReal ((hSb s hs.1 z).trans ?_)
    unfold J0
    rw [mul_assoc (2 * A), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs.2 (add_pos hLlin hlam).le]
  have hiter : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z, E s z ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * ENNReal.ofReal (Real.exp (-lam * s)) := by
    intro n
    induction n with
    | zero =>
      intro s hs z
      refine (hJ0 s hs z).trans ?_
      gcongr
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ n ih =>
      intro s hs z
      have hJn : 0 ≤ (1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC) := by unfold J0; positivity
      have h1 := v_lin_vidav_core hEm (linRowENN_meas hkNm) (linRowENN_meas hkRm) hc hlam hlc hR hδ hδ1
        hC1 hε hbd hDuh hmass ih s hs z
      rw [hCC_eq] at h1
      refine h1.trans ?_
      gcongr
      calc _ ≤ ENNReal.ofReal A * ENNReal.ofReal CC +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * ENNReal.ofReal (1 / 2) := by gcongr
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * J0 + 2 * (A * CC)) := by
            rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hJn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            rw [pow_succ]; ring
  have hreal (n : ℕ) : linXWeight M z.2 * |S g0 t z| ≤
      ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * Real.exp (-lam * t) := by
    have hJn : 0 ≤ (1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC) := by unfold J0; positivity
    have h1 := hiter n t ⟨ht, le_rfl⟩ z
    rw [← ENNReal.ofReal_mul hJn] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hJn (Real.exp_pos _).le)).mp h1
  have hlim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * Real.exp (-lam * t)) atTop
      (𝓝 ((0 * J0 + 2 * (A * CC)) * Real.exp (-lam * t))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const J0).add_const _).mul_const _
  have h2 := ge_of_tendsto hlim (Eventually.of_forall hreal)
  calc linXWeight M z.2 * |S g0 t z| ≤ (0 * J0 + 2 * (A * CC)) * Real.exp (-lam * t) := h2
    _ = 2 * CC * Real.exp (-lam * t) * A := by ring

end BoltzmannRelaxation.PartII
