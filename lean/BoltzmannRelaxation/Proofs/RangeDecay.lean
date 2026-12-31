-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchVidav
public import BoltzmannRelaxation.Proofs.PartB_LinearDecay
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
import all BoltzmannRelaxation.Proofs.PartB_LinearDecay

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private def UniformY : Prop :=
  ∀ {m0 temp Llin : ℝ} {u : Vec3}, 0 < m0 → 0 < temp → 0 < Llin →
    let M := maxwellian m0 u temp
    ∃ d θ : ℝ, 1 ≤ d ∧ 0 < θ ∧ θ < 1 ∧
      ∀ [sv : Stretch], sv.factor ≤ 1+d → ∀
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
            (fun w => S g0 s ((v_shift3D s z).1, w)) z.2)),
      ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        NearZeroMoments g0 →
        (∫ z : NearPhase, S g0 1 z ^ 2 / M z.2) ≤ θ * ∫ z : NearPhase, g0 z ^ 2 / M z.2

private lemma v_lin_Y_exp_decay
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    {m0 temp Llin : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin)
 :
    let M := maxwellian m0 u temp
    ∃ d CY lam1 : ℝ, 1 ≤ d ∧ 0 < CY ∧ 0 < lam1 ∧
      ∀ [sv : Stretch], sv.factor ≤ 1+d → ∀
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
            (fun w => S g0 s ((v_shift3D s z).1, w)) z.2)),
      ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        NearZeroMoments g0 →
        ∀ t ≥ 0, (∫ z : NearPhase, S g0 t z ^ 2 / M z.2) ≤
          (CY * Real.exp (-lam1 * t)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := by
  intro M
  obtain ⟨d, θ, hd, hθ0, hθ1, hcontr⟩ := hGLPS3 (u := u) hm0 htemp hLlin
  let lam1 : ℝ := -(Real.log θ) / 2
  have hlam1 : 0 < lam1 := by
    unfold lam1
    have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
    linarith
  let CY : ℝ := Real.exp lam1
  have hCY : 0 < CY := Real.exp_pos _
  refine ⟨d, CY, lam1, hd, hCY, hlam1, ?_⟩
  intro sv hsv S hS g0 A hA hg0m hg0b hg0zm t ht
  have hcont := hcontr hsv S hS
  obtain ⟨_, hcomp, hmono⟩ := v_lin_semigroup_alg hZ5 hCIP hm0 htemp hLlin S hS
  -- Induction on `n = Nat.floor t`
  have hind : ∀ n : ℕ, (∫ z : NearPhase, S g0 (n : ℝ) z ^ 2 / M z.2) ≤
      θ ^ n * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, one_mul, (hS g0 A hA hg0m hg0b).2.1, le_refl]
    | succ n ih =>
      have hnat_add : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hnat_add, hcomp g0 A hA hg0m hg0b (n : ℝ) (Nat.cast_nonneg n) 1 zero_le_one]
      obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS g0 A hA hg0m hg0b
      let An := 2 * A * Real.exp (Llin * (n : ℝ))
      have hzm_n : NearZeroMoments (S g0 (n : ℝ)) :=
        v_lin_zero_moments_all hZ5 hm0 htemp (A := An) (by positivity) (Nat.cast_nonneg n) h1m
          (fun r hr z => (h1b r hr.1 z).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
          (fun z r hr => by simpa only [h10] using h1c z r hr.1)
          (by rw [h10]; exact hg0zm) (n : ℝ) ⟨Nat.cast_nonneg n, le_rfl⟩
      have hstep := hcont (S g0 (n : ℝ)) An (by positivity)
        (h1m.comp (measurable_const.prodMk measurable_id)) (h1b (n : ℝ) (Nat.cast_nonneg n)) hzm_n
      calc (∫ z : NearPhase, S (S g0 (n : ℝ)) 1 z ^ 2 / M z.2)
          ≤ θ * ∫ z : NearPhase, S g0 (n : ℝ) z ^ 2 / M z.2 := hstep
        _ ≤ θ * (θ ^ n * ∫ z : NearPhase, g0 z ^ 2 / M z.2) := mul_le_mul_of_nonneg_left ih hθ0.le
        _ = θ ^ (n + 1) * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := by rw [pow_succ']; ring
  let n : ℕ := Nat.floor t
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmono_t := hmono g0 A hA hg0m hg0b (n : ℝ) t (Nat.cast_nonneg n) hn_le
  have hθ_eq : θ ^ n = Real.exp (-2 * lam1 * (n : ℝ)) := by
    have h1 : θ = Real.exp (-2 * lam1) := by
      unfold lam1
      have h2 : -2 * (-Real.log θ / 2) = Real.log θ := by ring
      rw [h2, Real.exp_log hθ0]
    rw [h1, ← Real.exp_nat_mul]
    congr 1; ring
  have hexp_le : Real.exp (-2 * lam1 * (n : ℝ)) ≤ (CY * Real.exp (-lam1 * t)) ^ 2 := by
    unfold CY
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : lam1 * t ≤ lam1 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left ht_lt.le hlam1.le
    push_cast
    linarith
  have hnn : 0 ≤ ∫ z : NearPhase, g0 z ^ 2 / M z.2 :=
    integral_nonneg fun z => div_nonneg (sq_nonneg _) (maxwellian_pos hm0 htemp u z.2).le
  calc (∫ z : NearPhase, S g0 t z ^ 2 / M z.2)
      ≤ ∫ z : NearPhase, S g0 (n : ℝ) z ^ 2 / M z.2 := hmono_t
    _ ≤ θ ^ n * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := hind n
    _ = Real.exp (-2 * lam1 * (n : ℝ)) * ∫ z : NearPhase, g0 z ^ 2 / M z.2 := by rw [hθ_eq]
    _ ≤ (CY * Real.exp (-lam1 * t)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / M z.2 :=
        mul_le_mul_of_nonneg_right hexp_le hnn

private lemma v_lin_mild_eq {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {F1 F2 f1 f2 : ℝ → NearPhase → ℝ}
    (hf1m : Measurable (Function.uncurry f1)) (hf2m : Measurable (Function.uncurry f2))
    (hl1 : LinLoc w f1) (hl2 : LinLoc w f2) (h1 : v_LinMild ν G F1 f1) (h2 : v_LinMild ν G F2 f2)
    (hF : ∀ s z, F1 s z = F2 s z) (h0 : ∀ z, f1 0 z = f2 0 z) :
    ∀ t ≥ 0, ∀ z, f1 t z = f2 t z := by
  intro t ht z
  obtain ⟨B, hB, hb⟩ := (hl1.sub hG.w_pos hl2) t ht
  have hdm : Measurable (Function.uncurry fun t z => f1 t z - f2 t z) := hf1m.sub hf2m
  have h3 := v_lin_mild_bound hG ht hdm
    (v_lin_mild_sub hG hf1m hf2m hl1.slice hl2.slice h1 h2) hB hb le_rfl
    (fun z => by simp only [h0 z, sub_self, abs_zero, mul_zero, le_refl]) le_rfl
    (fun s _ z => by simp only [hF s z, sub_self, abs_zero, mul_zero, zero_mul, le_refl])
    t ⟨ht, le_rfl⟩ z
  rw [zero_div, add_zero, zero_mul] at h3
  have h4 : |f1 t z - f2 t z| ≤ 0 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact h3) (hG.w_pos z.2)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h4 (abs_nonneg _)))

private structure v_LinFlow (m0 temp : ℝ) (u : Vec3) (Llin CX lam : ℝ)
    (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ) : Prop where
  meas : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) → Measurable (Function.uncurry (S g))
  zero : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) → S g 0 = g
  bound : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) →
    ∀ t ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S g t z| ≤ (2 * A) * Real.exp (Llin * t)
  mild : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) →
    v_LinMild (nu (maxwellian m0 u temp)) (linOpK (maxwellian m0 u temp)) (fun _ _ => 0) (S g)
  comp : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) →
    ∀ s ≥ 0, ∀ t ≥ 0, S g (s + t) = S (S g s) t
  moments : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) → NearZeroMoments g →
    ∀ t ≥ 0, NearZeroMoments (S g t)
  CX_pos : 0 < CX
  lam_pos : 0 < lam
  decay : ∀ (g : NearPhase → ℝ) (A : ℝ), 0 ≤ A → Measurable g →
    (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) → NearZeroMoments g →
    ∀ t ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S g t z| ≤ CX * Real.exp (-lam * t) * A

private lemma v_lin_flow_exists
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ d Llin CX lam : ℝ, 1 ≤ d ∧ 0 < CX ∧ 0 < lam ∧
      ∀ [sv : Stretch], sv.factor ≤ 1+d → ∃ S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ,
      v_LinFlow m0 temp u Llin CX lam S := by
  obtain ⟨Llin, hLlin, hsem⟩ := v_lin_semigroup_exists hZ5 hm0 htemp (u := u)
  obtain ⟨d, CY, lam1, hd, hCY, hlam1, hY⟩ := v_lin_Y_exp_decay hZ5 hCIP hGLPS3 hm0 htemp hLlin (u := u)
  obtain ⟨CX, lam, hCX, hlam, hX⟩ := v_lin_X_exp_decay hZ5 hm0 htemp hLlin hCY hlam1 (u := u)
  refine ⟨d, Llin, CX, lam, hd, hCX, hlam, ?_⟩
  intro sv hsv
  obtain ⟨S, hS⟩ := @hsem sv
  obtain ⟨_, hcomp, _⟩ := v_lin_semigroup_alg hZ5 hCIP hm0 htemp hLlin S hS
  refine ⟨S, fun g A hA hgm hgb => (hS g A hA hgm hgb).1,
    fun g A hA hgm hgb => (hS g A hA hgm hgb).2.1,
    fun g A hA hgm hgb => (hS g A hA hgm hgb).2.2.1, fun g A hA hgm hgb z t ht => ?_,
    hcomp, fun g A hA hgm hgb hgz t ht => ?_, hCX, hlam, hX S hS (hY hsv S hS)⟩
  · obtain ⟨_, h0, _, _, hc⟩ := hS g A hA hgm hgb
    obtain ⟨hi, he⟩ := hc z t ht
    have hrw (s : ℝ) : linOpL (maxwellian m0 u temp) (fun w => S g s ((v_shift3D s z).1, w)) z.2 =
        linRhs (nu (maxwellian m0 u temp)) (linOpK (maxwellian m0 u temp)) (fun _ _ => 0) (S g)
          (s, v_shift3D s z) := by
      change -nu (maxwellian m0 u temp) z.2 * S g s (v_shift3D s z) +
          linOpK (maxwellian m0 u temp) (fun w => S g s ((v_shift3D s z).1, w)) z.2 =
        linOpK (maxwellian m0 u temp) (fun w => S g s ((v_shift3D s z).1, w)) z.2 + 0 -
          nu (maxwellian m0 u temp) z.2 * S g s (v_shift3D s z)
      ring
    simp_rw [hrw] at hi he
    rw [h0]
    exact ⟨hi, he⟩
  · obtain ⟨hm, h0, hb, _, hc⟩ := hS g A hA hgm hgb
    exact v_lin_zero_moments_all hZ5 hm0 htemp (A := 2 * A * Real.exp (Llin * t)) (by positivity) ht hm
      (fun r hr z => (hb r hr.1 z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
      (fun z r hr => by simpa only [h0] using hc z r hr.1)
      (by rw [h0]; exact hgz) t ⟨ht, le_rfl⟩

private lemma v_LinFlow.loc {m0 temp : ℝ} {u : Vec3} {Llin CX lam : ℝ}
    {S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ}
    (hS : v_LinFlow m0 temp u Llin CX lam S) {g : NearPhase → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hgm : Measurable g)
    (hgb : ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) :
    LinLoc (linXWeight (maxwellian m0 u temp)) (S g) :=
  lin_loc_of_exp (by positivity) (hS.bound g A hA hgm hgb)

private lemma v_LinFlow.add {m0 temp : ℝ} {u : Vec3} {Llin CX lam : ℝ}
    {S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ}
    (hZ5 : ZhuCarlemanZ5) (hm0 : 0 < m0) (htemp : 0 < temp)
    (hS : v_LinFlow m0 temp u Llin CX lam S) {g a b : NearPhase → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ham : Measurable a) (hbm : Measurable b)
    (hab : ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |a z| ≤ A)
    (hbb : ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |b z| ≤ B)
    (hg : ∀ z, g z = a z + b z) :
    ∀ t ≥ 0, ∀ z, S g t z = S a t z + S b t z := by
  obtain ⟨Λ, _, hG⟩ := lin_gain_X hZ5 hm0 htemp (u := u)
  have hgm : Measurable g := by rw [funext hg]; exact ham.add hbm
  have hgb (z : NearPhase) : linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A + B := by
    rw [hg z]
    calc _ ≤ linXWeight (maxwellian m0 u temp) z.2 * (|a z| + |b z|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hG.w_pos _).le
      _ = _ := mul_add _ _ _
      _ ≤ A + B := add_le_add (hab z) (hbb z)
  have hAB := add_nonneg hA hB
  have hlg := hS.loc hAB hgm hgb
  have hla := hS.loc hA ham hab
  have hlb := hS.loc hB hbm hbb
  have h1 := v_lin_mild_sub hG (hS.meas g _ hAB hgm hgb) (hS.meas a _ hA ham hab) hlg.slice hla.slice
    (hS.mild g _ hAB hgm hgb) (hS.mild a _ hA ham hab)
  intro t ht z
  have hdm : Measurable (Function.uncurry fun t z => S g t z - S a t z) :=
    (hS.meas g _ hAB hgm hgb).sub (hS.meas a _ hA ham hab)
  have h00 (z : NearPhase) : S g 0 z - S a 0 z = S b 0 z := by
    rw [hS.zero g _ hAB hgm hgb, hS.zero a _ hA ham hab, hS.zero b _ hB hbm hbb, hg z]; ring
  have h2 := v_lin_mild_eq hG hdm (hS.meas b _ hB hbm hbb) (hlg.sub hG.w_pos hla) hlb h1
    (hS.mild b _ hB hbm hbb) (fun _ _ => sub_self _) h00 t ht z
  linarith

private lemma v_LinFlow.hyd {m0 temp : ℝ} {u : Vec3} {Llin CX lam : ℝ}
    {S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ}
    (hZ5 : ZhuCarlemanZ5) (hm0 : 0 < m0) (htemp : 0 < temp)
    (hS : v_LinFlow m0 temp u Llin CX lam S) (c : Fin 5 → ℝ) :
    ∀ t ≥ 0, ∀ z, S (linHyd m0 temp u c) t z = linHyd m0 temp u c z := by
  obtain ⟨Λ, _, hG⟩ := lin_gain_X hZ5 hm0 htemp (u := u)
  obtain ⟨Cx, hCx, hb0⟩ := lin_hyd_xBound hm0 htemp (u := u)
  let B : ℝ := ∑ i : Fin 5, |c i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb := hb0 c B hB fun i =>
    Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hm := lin_hyd_meas m0 temp u c
  have hCB : 0 ≤ Cx * B := by positivity
  have hstat : v_LinMild (nu (maxwellian m0 u temp)) (linOpK (maxwellian m0 u temp)) (fun _ _ => 0)
      (fun _ => linHyd m0 temp u c) := by
    intro z t _
    have h1 (s : ℝ) : linRhs (nu (maxwellian m0 u temp)) (linOpK (maxwellian m0 u temp))
        (fun _ _ => 0) (fun _ => linHyd m0 temp u c) (s, v_shift3D s z) = 0 := by
      have h2 := lin_hyd_L_zero hm0 htemp (u := u) c (v_shift3D s z).1 z.2
      unfold linOpL at h2
      change linOpK (maxwellian m0 u temp) (fun w => linHyd m0 temp u c ((v_shift3D s z).1, w)) z.2 + 0 -
        nu (maxwellian m0 u temp) z.2 * linHyd m0 temp u c ((v_shift3D s z).1, z.2) = 0
      linarith
    simp_rw [h1]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_zero, add_zero]
    rfl
  exact v_lin_mild_eq hG (hS.meas _ _ hCB hm hb) (hm.comp measurable_snd) (hS.loc hCB hm hb)
    (fun T _ => ⟨Cx * B, hCB, fun _ _ z => hb z⟩) (hS.mild _ _ hCB hm hb) hstat (fun _ _ => rfl)
    (fun z => congrFun (hS.zero _ _ hCB hm hb) z)

private lemma v_LinFlow.source_decay {m0 temp : ℝ} {u : Vec3} {Llin CX lam : ℝ}
    (hZ5 : ZhuCarlemanZ5) (hm0 : 0 < m0) (htemp : 0 < temp)
    (hCX : 0 < CX) (hlam : 0 < lam) {ls CF : ℝ} (hls : 0 < ls) (hCF : 0 ≤ CF) :
    ∃ K μ : ℝ, 0 ≤ K ∧ 0 < μ ∧ ∀ [sv : Stretch], ∀ {S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ},
      v_LinFlow m0 temp u Llin CX lam S → ∀ F f : ℝ → NearPhase → ℝ,
      Measurable (Function.uncurry f) → LinLoc (linXWeight (maxwellian m0 u temp)) f →
      v_LinMild (nu (maxwellian m0 u temp)) (linOpK (maxwellian m0 u temp)) F f →
      (∀ z, f 0 z = 0) →
      (∀ s ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |F s z| ≤ CF * Real.exp (-ls * s)) →
      ∀ n : ℕ, ∃ (a : NearPhase → ℝ) (c : Fin 5 → ℝ) (A : ℝ), 0 ≤ A ∧ Measurable a ∧
        (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |a z| ≤ A) ∧ NearZeroMoments a ∧
        (∀ z, f n z = a z + linHyd m0 temp u c z) ∧
        ∀ m ≥ (0 : ℝ), ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S a m z| ≤
          K * n * Real.exp (-μ * (n - 1 + m)) := by
  let M := maxwellian m0 u temp
  obtain ⟨Λ, hΛ, hG⟩ := lin_gain_X hZ5 hm0 htemp (u := u)
  obtain ⟨Cq, hCq, hsplit⟩ := lin_hyd_split hm0 htemp (u := u)
  have hν (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (maxwellian_pos hm0 htemp u w).le
  let CD : ℝ := CF / (1 - 1 / 2) * Real.exp Λ
  have hCD : 0 ≤ CD := by unfold CD; positivity
  let K : ℝ := CX * (Cq * CD)
  have hK : 0 ≤ K := by unfold K; positivity
  let μ : ℝ := min lam ls
  have hμ : 0 < μ := lt_min hlam hls
  refine ⟨K, μ, hK, hμ, ?_⟩
  intro sv S hS F f hfm hfl hf hf0 hF n
  induction n with
  | zero =>
    have h0b (z : NearPhase) : linXWeight M z.2 * |(0 : ℝ)| ≤ 0 := by rw [abs_zero, mul_zero]
    refine ⟨fun _ => 0, fun _ => 0, 0, le_rfl, measurable_const, h0b, ?_, fun z => ?_, fun m hm z => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [mass3D]
      · simp [momentum3D]
      · simp [energy3D]
    · rw [Nat.cast_zero, hf0 z]; simp [linHyd]
    · refine (hS.bound (fun _ => 0) 0 le_rfl measurable_const h0b m hm z).trans_eq ?_
      simp
  | succ n ih =>
    obtain ⟨a, c, A, hA, ham, hab, haz, hfa, hdec⟩ := ih
    obtain ⟨B, hB, hfb⟩ := hfl.slice (n : ℝ) (Nat.cast_nonneg n)
    have hfnm : Measurable (f n) := hfm.comp (measurable_const.prodMk measurable_id)
    -- the increment over one unit of time
    let D : ℝ → NearPhase → ℝ := fun t z => f (n + t) z - S (f n) t z
    have hDm : Measurable (Function.uncurry D) :=
      (lin_time_shift_meas hfm n).sub (hS.meas _ _ hB hfnm hfb)
    have hlS := hS.loc hB hfnm hfb
    have hlf := hfl.translate (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hDmild := v_lin_mild_sub hG (lin_time_shift_meas hfm n) (hS.meas _ _ hB hfnm hfb)
      hlf.slice hlS.slice (v_lin_mild_translate hf (Nat.cast_nonneg n)) (hS.mild _ _ hB hfnm hfb)
    obtain ⟨BD, hBD, hDb⟩ := (hlf.sub hG.w_pos hlS) 1 zero_le_one
    have hDn (z : NearPhase) : linXWeight M z.2 * |D 1 z| ≤ CD * Real.exp (-ls * n) := by
      have hD0 (z : NearPhase) : linXWeight M z.2 * |D 0 z| ≤ 0 := by
        have h2 : D 0 z = 0 := by
          unfold D
          rw [hS.zero _ _ hB hfnm hfb, add_zero, sub_self]
        rw [h2, abs_zero, mul_zero]
      have hDF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : NearPhase,
          linXWeight M z.2 * |(fun t z => F (n + t) z - (fun _ _ => (0 : ℝ)) t z) s z| ≤
            CF * Real.exp (-ls * n) * Real.exp (Λ * s) * (nu M z.2 + Λ) := by
        intro s hs z
        dsimp only
        rw [sub_zero]
        refine (hF (n + s) (add_nonneg (Nat.cast_nonneg n) hs.1) z).trans ?_
        have h2 : Real.exp (-ls * (n + s)) ≤ Real.exp (-ls * n) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.1])
        have h3 : 1 ≤ Real.exp (Λ * s) * (nu M z.2 + Λ) :=
          one_le_mul_of_one_le_of_one_le
            (Real.one_le_exp (mul_nonneg (by linarith) hs.1)) (by linarith [hν z.2])
        calc CF * Real.exp (-ls * (n + s)) ≤ CF * Real.exp (-ls * n) :=
              mul_le_mul_of_nonneg_left h2 hCF
          _ ≤ CF * Real.exp (-ls * n) * (Real.exp (Λ * s) * (nu M z.2 + Λ)) :=
              le_mul_of_one_le_right (by positivity) h3
          _ = CF * Real.exp (-ls * n) * Real.exp (Λ * s) * (nu M z.2 + Λ) := by ring
      have h1 := v_lin_mild_bound hG zero_le_one hDm hDmild hBD hDb le_rfl hD0
        (CF := CF * Real.exp (-ls * n)) (by positivity) hDF 1 ⟨zero_le_one, le_rfl⟩ z
      refine h1.trans_eq ?_
      unfold CD
      rw [mul_one]; ring
    have hD1m : Measurable (D 1) := hDm.comp (measurable_const.prodMk measurable_id)
    have hCDn : 0 ≤ CD * Real.exp (-ls * n) := by positivity
    obtain ⟨c', a', ha'm, ha'z, ha'b, hD⟩ := hsplit (D 1) _ hCDn hD1m hDn
    have hA' : 0 ≤ Cq * (CD * Real.exp (-ls * n)) := by positivity
    -- the new zero-moment part
    have hSam : Measurable (S a 1) :=
      (hS.meas a A hA ham hab).comp (measurable_const.prodMk measurable_id)
    have hSab := hS.bound a A hA ham hab 1 zero_le_one
    have hSA : 0 ≤ 2 * A * Real.exp (Llin * 1) := by positivity
    have hSaz := hS.moments a A hA ham hab haz 1 zero_le_one
    let b : NearPhase → ℝ := fun z => S a 1 z + a' z
    have hbm : Measurable b := hSam.add ha'm
    have hbb (z : NearPhase) : linXWeight M z.2 * |b z| ≤
        2 * A * Real.exp (Llin * 1) + Cq * (CD * Real.exp (-ls * n)) := by
      calc _ ≤ linXWeight M z.2 * (|S a 1 z| + |a' z|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (hG.w_pos _).le
        _ = _ := mul_add _ _ _
        _ ≤ _ := add_le_add (hSab z) (ha'b z)
    have hbz : NearZeroMoments b := by
      let C7 : ℝ := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
      have hC7 : 0 ≤ C7 := Real.sqrt_nonneg _
      have h7 {f : NearPhase → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfm : Measurable f)
          (hfb : ∀ z, linXWeight M z.2 * |f z| ≤ B) (z : NearPhase) :
          ang z.2 ^ (7 : ℝ) * |f z| ≤ C7 * B :=
        (lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hB
          (g := fun w => f (z.1, w))
          ⟨hfm.comp (measurable_const.prodMk measurable_id), fun w => hfb (z.1, w)⟩).2 z.2
      have h6 : (6 : ℝ) < 7 := by norm_num
      rw [lin_zero_moments_iff hm0 htemp h6 (mul_nonneg hC7 (add_nonneg hSA hA')) hbm
        (h7 (add_nonneg hSA hA') hbm hbb) (u := u)]
      intro k
      obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
      have hem : Measurable (linBasis m0 temp u k) :=
        measurable_const.mul (linRawBasis_cont u temp k).measurable
      have i1 := (lin_moment_bound h6 (mul_nonneg hC7 hSA) hCe.le hSam (h7 hSA hSam hSab) hem (hbd k)).1
      have i2 := (lin_moment_bound h6 (mul_nonneg hC7 hA') hCe.le ha'm (h7 hA' ha'm ha'b) hem (hbd k)).1
      have e1 := (lin_zero_moments_iff hm0 htemp h6 (mul_nonneg hC7 hSA) hSam (h7 hSA hSam hSab)
        (u := u)).mp hSaz k
      have e2 := (lin_zero_moments_iff hm0 htemp h6 (mul_nonneg hC7 hA') ha'm (h7 hA' ha'm ha'b)
        (u := u)).mp ha'z k
      unfold linCoef at e1 e2 ⊢
      have h8 : (fun y : NearPhase => b y * linBasis m0 temp u k y.2) =
          fun y => S a 1 y * linBasis m0 temp u k y.2 + a' y * linBasis m0 temp u k y.2 := by
        funext y; unfold b; ring
      rw [h8, integral_add i1 i2, e1, e2, add_zero]
    refine ⟨b, fun i => c i + c' i, _, add_nonneg hSA hA', hbm, hbb, hbz, fun z => ?_, fun m hm z => ?_⟩
    · -- decomposition at time `n + 1`
      obtain ⟨Cx, hCx, hb0⟩ := lin_hyd_xBound hm0 htemp (u := u)
      let Bc : ℝ := ∑ i : Fin 5, |c i|
      have hBc : 0 ≤ Bc := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hcb := hb0 c Bc hBc fun i =>
        Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h1 := hS.add hZ5 hm0 htemp hA (mul_nonneg hCx.le hBc) ham (lin_hyd_meas m0 temp u c)
        hab hcb hfa 1 zero_le_one z
      rw [hS.hyd hZ5 hm0 htemp c 1 zero_le_one z] at h1
      have h2 := hD z
      change f (n + 1) z - S (f n) 1 z = _ at h2
      have h3 : linHyd m0 temp u (fun i => c i + c' i) z =
          linHyd m0 temp u c z + linHyd m0 temp u c' z := by
        unfold linHyd
        rw [← add_mul, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Nat.cast_succ, h3]
      change _ = S a 1 z + a' z + _
      linarith
    · -- decay
      have h1 := hS.add hZ5 hm0 htemp hSA hA' hSam ha'm hSab ha'b (g := b) (fun _ => rfl) m hm z
      have h2 : S (S a 1) m z = S a (1 + m) z := by
        rw [hS.comp a A hA ham hab 1 zero_le_one m hm]
      have h3 := hdec (1 + m) (by linarith) z
      have h4 := hS.decay a' _ hA' ha'm ha'b ha'z m hm z
      have hexp1 : (n : ℝ) - 1 + (1 + m) = n + m := by ring
      have hexp2 : ((n + 1 : ℕ) : ℝ) - 1 + m = n + m := by push_cast; ring
      rw [hexp1] at h3
      rw [hexp2, h1, h2]
      have h5 : CX * Real.exp (-lam * m) * (Cq * (CD * Real.exp (-ls * n))) ≤
          K * Real.exp (-μ * (n + m)) := by
        have h6 : Real.exp (-lam * m) * Real.exp (-ls * n) ≤ Real.exp (-μ * (n + m)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h7 : μ * m ≤ lam * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm
          have h8 : μ * n ≤ ls * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
          linarith
        calc _ = K * (Real.exp (-lam * m) * Real.exp (-ls * n)) := by unfold K; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 hK
      calc linXWeight M z.2 * |S a (1 + m) z + S a' m z|
          ≤ linXWeight M z.2 * (|S a (1 + m) z| + |S a' m z|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (hG.w_pos _).le
        _ = linXWeight M z.2 * |S a (1 + m) z| + linXWeight M z.2 * |S a' m z| := mul_add _ _ _
        _ ≤ K * n * Real.exp (-μ * (n + m)) + K * Real.exp (-μ * (n + m)) :=
            add_le_add h3 (h4.trans h5)
        _ = K * ((n + 1 : ℕ) : ℝ) * Real.exp (-μ * (n + m)) := by push_cast; ring

private def v_NearLinearWindow (d q T : ℝ) (M : Vec3 → ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ ε : ℝ, 0 < ε ∧
    ∀ [sv : Stretch], sv.factor ≤ 1+d → ∀ h : ℝ → NearPhase → ℝ,
      Measurable (Function.uncurry h) →
      NearZeroMoments (h T) →
      (∀ z, ang z.2 ^ q * |h 0 z| ≤ 1) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ z, ang z.2 ^ q * |h s z| ≤ B) →
      (∀ z : NearPhase, ∃ S : ℝ → ℝ,
        (∀ s ∈ Icc (0 : ℝ) T,
          IntervalIntegrable S volume 0 s ∧
          h s (v_shift3D s z) = h 0 z + ∫ r in (0 : ℝ)..s, S r) ∧
        (∀ s ∈ Icc (0 : ℝ) T,
          ang z.2 ^ q *
            |S s - 2 * Qbilin M (fun w => h s ((v_shift3D s z).1, w)) z.2| ≤
            ε * ang z.2)) →
      ∀ z, ang z.2 ^ q * |h T z| ≤ 1 / 2

private lemma v_near_linear_window
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : UniformY)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ d T : ℝ, 1 ≤ d ∧ 0 < T ∧ v_NearLinearWindow d q T (maxwellian m0 u temp) := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hν0 (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  obtain ⟨hKM, hMq⟩ := lin_maxwellian_near (u := u) (by linarith : 0 ≤ q) hm0 htemp
  -- the three gain operators and the flow
  obtain ⟨α1, ls, R, hls, hR, hGs⟩ := lin_gain_large hZ5 hq hm0 htemp (u := u)
  obtain ⟨Λx, hΛx, hGx⟩ := lin_gain_X hZ5 hm0 htemp (u := u)
  obtain ⟨α2, Λ2, hΛ2, hGq⟩ := lin_gain_near hZ5 hq hm0 htemp (u := u)
  obtain ⟨cν, hcν, hν_ang⟩ := near_nu_M_ang_lower m0 temp u hm0 htemp
  obtain ⟨CR, hCR, hball⟩ := lin_K_ball_bound hZ5 hq hm0 htemp hR (u := u)
  obtain ⟨d, Llin, CX, lam, hd, hCX, hlam, hflow⟩ := v_lin_flow_exists hZ5 hCIP hGLPS3 hm0 htemp (u := u)
  obtain ⟨K, μ, hK, hμ, hsource⟩ := v_LinFlow.source_decay (u := u) (Llin := Llin) hZ5 hm0 htemp hCX hlam hls hCR
  obtain ⟨Ce, hCe, hbd⟩ := linBasis_bound hm0 htemp (u := u)
  obtain ⟨Cx, hCx, hhyd⟩ := lin_hyd_xBound hm0 htemp (u := u)
  let Jw : ℝ := ∫ v : Vec3, nearWeight v
  have hJw : 0 ≤ Jw := integral_nonneg fun _ => by unfold nearWeight; positivity
  let Cq : ℝ := Real.sqrt (nearEnvelope (2 * q) (m0, u, temp))
  have hCq : 0 ≤ Cq := Real.sqrt_nonneg _
  have hXq {f : NearPhase → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfm : Measurable f)
      (hfb : ∀ z, linXWeight M z.2 * |f z| ≤ B) (z : NearPhase) : ang z.2 ^ q * |f z| ≤ Cq * B :=
    (lin_xBound_to_nearVBound hm0 htemp (by linarith : (0 : ℝ) ≤ q) hB
      (g := fun w => f (z.1, w))
      ⟨hfm.comp (measurable_const.prodMk measurable_id), fun w => hfb (z.1, w)⟩).2 z.2
  let H0 : ℝ := Cq * (Cx * (Ce * Jw))
  have hH0 : 0 ≤ H0 := by unfold H0; positivity
  obtain ⟨n, hn, hpick⟩ := lin_pick_time (H1 := 1 + H0) (H2 := Cq * K) hls hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨d, n, hd, hn', fun B hB => ?_⟩
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hα2 : 0 < 1 - α2 := by linarith [hGq.α_lt]
  let Er : ℝ := 1 / cν / (1 - α2) * Real.exp (Λ2 * n)
  have hEr : 0 < Er := by unfold Er; positivity
  let ε : ℝ := 1 / (4 * ((1 + H0) * Er))
  have hε : 0 < ε := by unfold ε; positivity
  have hεE : (1 + H0) * (ε * Er) = 1 / 4 := by
    unfold ε
    have h1 : 1 + H0 ≠ 0 := by positivity
    have h2 := hEr.ne'
    field_simp
  refine ⟨ε, hε, ?_⟩
  intro sv hsv h hhm hhT hh0 hhb hchar
  obtain ⟨S,hS⟩ := hflow hsv
  have hslice {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f)) (t : ℝ) :
      Measurable (f t) := hf.comp (measurable_const.prodMk measurable_id)
  have hang (v : Vec3) : 0 < ang v ^ q := Real.rpow_pos_of_pos (ang_pos v) _
  -- the part driven by large velocities
  obtain ⟨e1, he1m, he10, he1b0, he1⟩ := v_lin_inhom_exists hGs (F := fun _ _ => 0) measurable_const
    (CF := 0) le_rfl (fun s _ z => by simp) (hslice hhm 0) zero_le_one hh0
  have he1b (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      ang z.2 ^ q * |e1 t z| ≤ Real.exp (-ls * t) := by
    have h1 := he1b0 t ht z
    rwa [zero_div, add_zero, one_mul] at h1
  -- the source that it leaves on the ball
  let Fc : ℝ → NearPhase → ℝ := fun t z =>
    if R ≤ ‖z.2‖ then 0 else linOpK M (fun w => e1 t (z.1, w)) z.2
  have hFcm : Measurable (Function.uncurry Fc) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd.snd.norm) measurable_const
      (lin_K_meas_all hMm he1m)
  have hFcb (s : ℝ) (hs : 0 ≤ s) (z : NearPhase) :
      linXWeight M z.2 * |Fc s z| ≤ CR * Real.exp (-ls * s) := by
    by_cases hz : R ≤ ‖z.2‖
    · simp only [Fc, if_pos hz, abs_zero, mul_zero]; positivity
    · simp only [Fc, if_neg hz]
      push Not at hz
      exact hball _ _ (Real.exp_pos _).le
        ⟨he1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => he1b s hs (z.1, w)⟩ z.2 hz.le
  obtain ⟨e2, he2m, he20, he2b0, he2⟩ := v_lin_inhom_exists hGx hFcm hCR (fun s hs z => by
      refine (hFcb s hs z).trans ?_
      have h1 : Real.exp (-ls * s) ≤ Real.exp (Λx * s) * (nu M z.2 + Λx) := by
        have h2 : Real.exp (-ls * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h3 : 1 ≤ Real.exp (Λx * s) * (nu M z.2 + Λx) :=
          one_le_mul_of_one_le_of_one_le
            (Real.one_le_exp (mul_nonneg (by linarith) hs)) (by linarith [hν0 z.2])
        exact h2.trans h3
      calc CR * Real.exp (-ls * s) ≤ CR * (Real.exp (Λx * s) * (nu M z.2 + Λx)) :=
            mul_le_mul_of_nonneg_left h1 hCR
        _ = CR * Real.exp (Λx * s) * (nu M z.2 + Λx) := by ring)
    (g0 := fun _ => 0) measurable_const le_rfl (fun z => by rw [abs_zero, mul_zero])
  have he2loc : LinLoc (linXWeight M) e2 := lin_loc_of_exp (by positivity) he2b0
  obtain ⟨a, c, A, hA, ham, hab, haz, he2a, hdec⟩ := hsource hS Fc e2 he2m he2loc he2
    (fun z => by rw [he20]) hFcb n
  -- the remainder
  let r : ℝ → NearPhase → ℝ := fun t z => h t z - e1 t z - e2 t z
  have hrm : Measurable (Function.uncurry r) := (hhm.sub he1m).sub he2m
  obtain ⟨B2, hB2, he2B⟩ := he2loc n hn'.le
  have he2q (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) (z : NearPhase) : ang z.2 ^ q * |e2 t z| ≤ Cq * B2 :=
    hXq hB2 (hslice he2m t) (he2B t ht) z
  have he1q (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) : ang z.2 ^ q * |e1 t z| ≤ 1 :=
    (he1b t ht z).trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have hBt : 0 ≤ B + 1 := by linarith
  have hd1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) (z : NearPhase) :
      ang z.2 ^ q * |h t z - e1 t z| ≤ B + 1 := by
    calc _ ≤ ang z.2 ^ q * (|h t z| + |e1 t z|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (hang _).le
      _ = _ := mul_add _ _ _
      _ ≤ B + 1 := add_le_add (hhb t ht z) (he1q t ht.1 z)
  have hrb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) (z : NearPhase) :
      ang z.2 ^ q * |r t z| ≤ (B + 1) + Cq * B2 := by
    calc _ ≤ ang z.2 ^ q * (|h t z - e1 t z| + |e2 t z|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (hang _).le
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add (hd1 t ht z) (he2q t ht z)
  have hr0 (z : NearPhase) : ang z.2 ^ q * |r 0 z| ≤ 0 := by
    have h1 : r 0 z = 0 := by unfold r; rw [he10, he20]; ring
    rw [h1, abs_zero, mul_zero]
  have hrn := v_lin_inhom_bound hGq hn'.le hrm (by positivity) hrb le_rfl hr0
    (CF := ε * (1 / cν)) (by positivity) (fun z => by
      obtain ⟨Sz, hSz, hSb⟩ := hchar z
      let KH : ℝ → ℝ := fun s => linOpK M (fun w => h s ((v_shift3D s z).1, w)) z.2
      let Rz : ℝ → ℝ := fun s => Sz s - (KH s - nu M z.2 * h s (v_shift3D s z))
      have hrhs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) n) :
          Sz s - linRhs (nu M) (fun g v => if R ≤ ‖v‖ then linOpK M g v else 0) (fun _ _ => 0) e1
              (s, v_shift3D s z) - linRhs (nu M) (linOpK M) Fc e2 (s, v_shift3D s z) =
            linOpK M (fun y => r s ((v_shift3D s z).1, y)) z.2 + Rz s - nu M z.2 * r s (v_shift3D s z) := by
        let x := (v_shift3D s z).1
        have hsl {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f)) {C : ℝ}
            (hb : ∀ z : NearPhase, ang z.2 ^ q * |f s z| ≤ C) : NearVBound q C (fun w => f s (x, w)) :=
          ⟨hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun w => hb (x, w)⟩
        have hV1 := hsl hhm (hhb s hs)
        have hV2 := hsl he1m (he1q s hs.1)
        have hV3 := hsl he2m (he2q s hs)
        have hdm : Measurable (Function.uncurry fun t z => h t z - e1 t z) := hhm.sub he1m
        have hV4 : NearVBound q (B + 1) (fun w => h s (x, w) - e1 s (x, w)) := hsl hdm (hd1 s hs)
        have k1 := lin_K_sub_near hq hKM hB0 zero_le_one hMq hV1 hV2 z.2
        have k2 := lin_K_sub_near hq hKM hBt (mul_nonneg hCq hB2) hMq hV4 hV3 z.2
        have k3 : linOpK M (fun y => r s (x, y)) z.2 =
            KH s - linOpK M (fun w => e1 s (x, w)) z.2 - linOpK M (fun w => e2 s (x, w)) z.2 :=
          k2.trans (by rw [k1])
        have k4 : linRhs (nu M) (fun g v => if R ≤ ‖v‖ then linOpK M g v else 0) (fun _ _ => 0) e1
            (s, v_shift3D s z) =
            (if R ≤ ‖z.2‖ then linOpK M (fun w => e1 s (x, w)) z.2 else 0) + 0 -
              nu M z.2 * e1 s (v_shift3D s z) := rfl
        have k5 : linRhs (nu M) (linOpK M) Fc e2 (s, v_shift3D s z) =
            linOpK M (fun w => e2 s (x, w)) z.2 +
              (if R ≤ ‖z.2‖ then 0 else linOpK M (fun w => e1 s (x, w)) z.2) -
              nu M z.2 * e2 s (v_shift3D s z) := rfl
        have k6 : r s (v_shift3D s z) = h s (v_shift3D s z) - e1 s (v_shift3D s z) - e2 s (v_shift3D s z) := rfl
        rw [k4, k5]
        change _ = linOpK M (fun y => r s (x, y)) z.2 + Rz s - _
        rw [k3, k6]
        unfold Rz
        by_cases hz : R ≤ ‖z.2‖
        · rw [if_pos hz, if_pos hz]; ring
        · rw [if_neg hz, if_neg hz]; ring
      refine ⟨Rz, fun s hs => ?_, fun t ht => ?_⟩
      · have h1 := hSb s hs
        rw [lin_two_Qbilin_eq_L] at h1
        have h2 : linOpL M (fun w => h s ((v_shift3D s z).1, w)) z.2 =
            KH s - nu M z.2 * h s (v_shift3D s z) := by
          change -nu M z.2 * h s (v_shift3D s z) + KH s = _
          ring
        change ang z.2 ^ q * |Sz s - linOpL M (fun w => h s ((v_shift3D s z).1, w)) z.2| ≤ _ at h1
        rw [h2] at h1
        refine h1.trans ?_
        have h3 : ang z.2 ≤ 1 / cν * nu M z.2 := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcν, mul_comm]
          exact hν_ang z.2
        have h4 : 1 / cν * nu M z.2 ≤ 1 / cν * (Real.exp (Λ2 * s) * (nu M z.2 + Λ2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h5 : 1 ≤ Real.exp (Λ2 * s) := Real.one_le_exp (mul_nonneg hΛ2 hs.1)
          calc nu M z.2 ≤ nu M z.2 + Λ2 := by linarith
            _ ≤ Real.exp (Λ2 * s) * (nu M z.2 + Λ2) :=
                le_mul_of_one_le_left (add_nonneg (hν0 _) hΛ2) h5
        calc ε * ang z.2 ≤ ε * (1 / cν * (Real.exp (Λ2 * s) * (nu M z.2 + Λ2))) :=
              mul_le_mul_of_nonneg_left (h3.trans h4) hε.le
          _ = ε * (1 / cν) * Real.exp (Λ2 * s) * (nu M z.2 + Λ2) := by ring
      · obtain ⟨i1, v1⟩ := hSz t ht
        obtain ⟨i2, v2⟩ := he1 z t ht.1
        obtain ⟨i3, v3⟩ := he2 z t ht.1
        have i4 := (i1.sub i2).sub i3
        have hcongr : ∀ s ∈ uIoc (0 : ℝ) t, _ := fun s hs => hrhs s (by
          rw [uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2.trans ht.2⟩)
        refine ⟨i4.congr hcongr, ?_⟩
        have h5 := intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall hcongr)
        change r t (v_shift3D t z) = r 0 z + _
        rw [← h5, intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
        change h t (v_shift3D t z) - e1 t (v_shift3D t z) - e2 t (v_shift3D t z) =
          h 0 z - e1 0 z - e2 0 z + _
        rw [v1, v2, v3]
        ring)
    n ⟨hn'.le, le_rfl⟩
  let ρ : ℝ := ε * Er
  have hρ : 0 < ρ := mul_pos hε hEr
  have hrρ (z : NearPhase) : ang z.2 ^ q * |r n z| ≤ ρ := by
    refine (hrn z).trans_eq ?_
    unfold ρ Er
    rw [zero_add]
    ring
  -- the hydrodynamic part of `e2 n` is controlled by the moments of `e1` and the remainder
  let en : ℝ := Real.exp (-ls * n)
  have hen : 0 < en := Real.exp_pos _
  have hem (k : Fin 5) : Measurable (linBasis m0 temp u k) :=
    measurable_const.mul (linRawBasis_cont u temp k).measurable
  have hck (k : Fin 5) : |c k| ≤ Ce * Jw * (en + ρ) := by
    let Bc : ℝ := ∑ i : Fin 5, |c i|
    have hBc : 0 ≤ Bc := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcb := hhyd c Bc hBc fun i =>
      Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hpm := lin_hyd_meas m0 temp u c
    have m1 := lin_moment_bound hq hB0 hCe.le (hslice hhm n) (hhb n ⟨hn'.le, le_rfl⟩) (hem k) (hbd k)
    have m2 := lin_moment_bound hq hen.le hCe.le (hslice he1m n) (he1b n hn'.le) (hem k) (hbd k)
    have m3 := lin_moment_bound hq hρ.le hCe.le (hslice hrm n) hrρ (hem k) (hbd k)
    have m4 := lin_moment_bound hq (mul_nonneg hCq hA) hCe.le ham (hXq hA ham hab) (hem k) (hbd k)
    have m5 := lin_moment_bound hq (mul_nonneg hCq (mul_nonneg hCx.le hBc)) hCe.le hpm
      (hXq (mul_nonneg hCx.le hBc) hpm hcb) (hem k) (hbd k)
    have z1 : (∫ y : NearPhase, h n y * linBasis m0 temp u k y.2) = 0 :=
      (lin_zero_moments_iff hm0 htemp hq hB0 (hslice hhm n) (hhb n ⟨hn'.le, le_rfl⟩) (u := u)).mp hhT k
    have z2 : (∫ y : NearPhase, a y * linBasis m0 temp u k y.2) = 0 :=
      (lin_zero_moments_iff hm0 htemp hq (mul_nonneg hCq hA) ham (hXq hA ham hab) (u := u)).mp haz k
    have z3 : (∫ y : NearPhase, linHyd m0 temp u c y * linBasis m0 temp u k y.2) = c k :=
      lin_hyd_coef hm0 htemp c k
    have hsum : (fun y : NearPhase => linHyd m0 temp u c y * linBasis m0 temp u k y.2) =
        fun y => h n y * linBasis m0 temp u k y.2 - e1 n y * linBasis m0 temp u k y.2 -
          r n y * linBasis m0 temp u k y.2 - a y * linBasis m0 temp u k y.2 := by
      funext y
      have h1 := he2a y
      have h2 : r n y = h n y - e1 n y - e2 n y := rfl
      rw [h2, h1]; ring
    have i1 : Integrable (fun y : NearPhase => h n y * linBasis m0 temp u k y.2 -
        e1 n y * linBasis m0 temp u k y.2) := m1.1.sub m2.1
    have i2 : Integrable (fun y : NearPhase => h n y * linBasis m0 temp u k y.2 -
        e1 n y * linBasis m0 temp u k y.2 - r n y * linBasis m0 temp u k y.2) := i1.sub m3.1
    have hval : c k = -(∫ y : NearPhase, e1 n y * linBasis m0 temp u k y.2) -
        ∫ y : NearPhase, r n y * linBasis m0 temp u k y.2 := by
      rw [← z3, hsum, integral_sub i2 m4.1, integral_sub i1 m3.1, integral_sub m1.1 m2.1, z1, z2]
      ring
    rw [hval]
    calc _ ≤ |∫ y : NearPhase, e1 n y * linBasis m0 temp u k y.2| +
          |∫ y : NearPhase, r n y * linBasis m0 temp u k y.2| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_neg]
      _ ≤ Ce * en * Jw + Ce * ρ * Jw := add_le_add m2.2 m3.2
      _ = Ce * Jw * (en + ρ) := by ring
  intro z
  have hcB : 0 ≤ Ce * Jw * (en + ρ) := by positivity
  have t1 : ang z.2 ^ q * |linHyd m0 temp u c z| ≤ H0 * (en + ρ) := by
    refine (hXq (mul_nonneg hCx.le hcB) (lin_hyd_meas m0 temp u c) (hhyd c _ hcB hck) z).trans_eq ?_
    unfold H0; ring
  have t2 : ang z.2 ^ q * |a z| ≤ Cq * K * (n * Real.exp (-μ * (n - 1 + 0))) := by
    have h1 : ∀ z, linXWeight M z.2 * |a z| ≤ K * n * Real.exp (-μ * (n - 1 + 0)) := by
      intro z
      have h2 := hdec 0 le_rfl z
      rwa [hS.zero a A hA ham hab] at h2
    refine (hXq (by positivity) ham h1 z).trans_eq ?_
    ring
  have t3 := he1b n hn'.le z
  have t4 := hrρ z
  have hsplit : h n z = e1 n z + (a z + linHyd m0 temp u c z) + r n z := by
    have h1 := he2a z
    have h2 : r n z = h n z - e1 n z - e2 n z := rfl
    rw [h2, h1]; ring
  have htri : |h n z| ≤ |e1 n z| + (|a z| + |linHyd m0 temp u c z|) + |r n z| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
  calc ang z.2 ^ q * |h n z|
      ≤ ang z.2 ^ q * (|e1 n z| + (|a z| + |linHyd m0 temp u c z|) + |r n z|) :=
        mul_le_mul_of_nonneg_left htri (hang _).le
    _ = ang z.2 ^ q * |e1 n z| + (ang z.2 ^ q * |a z| + ang z.2 ^ q * |linHyd m0 temp u c z|) +
          ang z.2 ^ q * |r n z| := by ring
    _ ≤ en + (Cq * K * (n * Real.exp (-μ * (n - 1 + 0))) + H0 * (en + ρ)) + ρ :=
        add_le_add (add_le_add t3 (add_le_add t2 t1)) t4
    _ = ((1 + H0) * en + Cq * K * (n * Real.exp (-μ * (n - 1 + 0)))) + (1 + H0) * (ε * Er) := by
        unfold ρ; ring
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hpick hεE.le
    _ = 1 / 2 := by norm_num

end BoltzmannRelaxation.PartII
