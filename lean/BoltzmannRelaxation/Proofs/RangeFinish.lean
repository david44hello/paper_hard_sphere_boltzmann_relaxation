-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.RangeNear
public import BoltzmannRelaxation.Proofs.StretchContinuation
public import BoltzmannRelaxation.Proofs.NearFinish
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
import all BoltzmannRelaxation.Proofs.PartB_LinearDecay
import all BoltzmannRelaxation.Proofs.RangeDecay
import all BoltzmannRelaxation.Proofs.PartB_Near
import all BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.RangeNear

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_near_finish (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    {p m θ : ℝ} (u : Vec3) (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ) :
    ∃ δ r : ℝ, 1 ≤ δ ∧ 0 < r ∧ ∀ T P : ℝ, 0 < T → 0 ≤ P →
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ [sv : Stretch], sv.factor ≤ 1+δ →
      ∀ h : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSolOn p T h →
      (∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) →
      weightedSupENN3D p (fun z => h T z - maxwellian m u θ z.2) ≤ ENNReal.ofReal r →
      v_Relaxes p C rate (h 0) := by
  obtain ⟨δ, r₁, rate, D, hδ, hr₁, hrate, hD, hnear⟩ :=
    v_prop_near hZ4 hZ5 hCIP hGLPS3 p m θ u hp hm hθ
  obtain ⟨r₂, hr₂, hprepare⟩ :=
    near_prepare_data p m θ u hp hm hθ 1 zero_lt_one
  refine ⟨δ, min r₁ r₂, hδ, lt_min hr₁ hr₂, ?_⟩
  intro T P hT hP
  let A := D + 2 * P + 1
  have hA : 0 < A := by
    dsimp only [A]
    linarith only [hD, hP]
  have hpre : P + P + 1 ≤ A := by
    dsimp only [A]
    linarith only [hD]
  have hpost : D ≤ A := by
    dsimp only [A]
    linarith only [hP]
  refine ⟨A * Real.exp (rate * T), rate, mul_pos hA (Real.exp_pos _), hrate, ?_⟩
  intro sv hsv h hh hb hsmall
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hmeas : Measurable (h T) := c_slice_meas hh.meas T
  have hsmall₁ :
      weightedSupENN3D p (fun z => h T z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal r₁ :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left r₁ r₂))
  have hsmall₂ :
      weightedSupENN3D p (fun z => h T z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal r₂ :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_right r₁ r₂))
  obtain ⟨k, m', u', θ', hk, hk0, _, hmom, hdec⟩ :=
    hnear hsv (h T) hmeas (hh.nonneg T hTT) hsmall₁
  obtain ⟨m₂, u₂, θ₂, hmom₂, _, hentry⟩ :=
    hprepare (h T) hmeas hsmall₂
  obtain ⟨em, eu, eθ⟩ := c_moments_unique hmom hmom₂
  subst m₂
  subst u₂
  subst θ₂
  have hsol : v_IsMild3DSol p (cJoin T h k) :=
    v_c_join_global hT.le hh hk hk0
  have he0 : cJoin T h k 0 = h 0 := c_join_left hT.le
  have heT : cJoin T h k T = h T := c_join_left le_rfl
  have hmjoined : HasMoments3D (cJoin T h k T) m' u' θ' := by
    rw [heT]
    exact hmom
  have hmstart := (v_c_moments hZ4 hp hsol hT.le).mp hmjoined
  rw [he0] at hmstart
  refine ⟨cJoin T h k, m', u', θ', hsol, he0, hmstart, ?_, ?_⟩
  · intro g hg hg0
    exact v_c_global_unique hZ4 hp hg hsol (hg0.trans he0.symm)
  · intro t ht
    have hfactor :
        A * Real.exp (rate * T) * Real.exp (-rate * t) =
          A * Real.exp (-rate * (t - T)) := by
      rw [mul_assoc, ← Real.exp_add,
        show rate * T + -rate * t = -rate * (t - T) by ring]
    rw [hfactor]
    rcases le_total t T with htT | hTt
    · rw [c_join_left (h := h) (k := k) htT]
      have hdiff :=
        c_sub_bound hP hP (hb t ⟨ht, htT⟩) (hb T hTT)
      have htri :=
        c_triangle (g := h t) (k := h T)
          (l := fun z => maxwellian m' u' θ' z.2)
          (add_nonneg hP hP) (zero_le_one : (0 : ℝ) ≤ 1) hdiff hentry
      have hex : 1 ≤ Real.exp (-rate * (t - T)) := by
        calc
          (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (-rate * (t - T)) :=
            Real.exp_le_exp.mpr
              (mul_nonneg_of_nonpos_of_nonpos
                (neg_nonpos.mpr hrate.le) (sub_nonpos.mpr htT))
      refine htri.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        P + P + 1 ≤ A := hpre
        _ = A * 1 := (mul_one A).symm
        _ ≤ A * Real.exp (-rate * (t - T)) :=
          mul_le_mul_of_nonneg_left hex hA.le
    · rw [c_join_right hk0 hTt]
      have hs : 0 ≤ t - T := sub_nonneg.mpr hTt
      have hfin : weightedSupENN3D p (k (t - T)) ≠ ⊤ :=
        v_c_finite (v_c_global_on hk hs) ⟨hs, le_rfl⟩
      have hp0 : 0 ≤ p := by linarith only [hp]
      have hdfin :
          weightedSupENN3D p
            (fun z => k (t - T) z - maxwellian m' u' θ' z.2) ≠ ⊤ :=
        c_diff_finite (u := u') hp0 hmom.hm0 hmom.htemp hfin
      have hn :
          weightedNorm3D p (fun z => h T z - maxwellian m' u' θ' z.2) ≤ 1 :=
        c_norm_le zero_le_one hentry
      refine c_sup_le hdfin ?_
      calc
        weightedNorm3D p
            (fun z => k (t - T) z - maxwellian m' u' θ' z.2) ≤
            D * Real.exp (-rate * (t - T)) *
              weightedNorm3D p (fun z => h T z - maxwellian m' u' θ' z.2) :=
          hdec (t - T) hs
        _ ≤ D * Real.exp (-rate * (t - T)) * 1 :=
          mul_le_mul_of_nonneg_left hn (mul_nonneg hD.le (Real.exp_pos _).le)
        _ = D * Real.exp (-rate * (t - T)) := mul_one _
        _ ≤ A * Real.exp (-rate * (t - T)) :=
          mul_le_mul_of_nonneg_right hpost (Real.exp_pos _).le

end BoltzmannRelaxation.PartII
