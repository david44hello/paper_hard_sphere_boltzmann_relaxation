-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchSemigroup
public import BoltzmannRelaxation.Proofs.PartB_LinearMild
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchNearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.StretchSemigroup
import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase
import all BoltzmannRelaxation.Proofs.PartB_LinearMild

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_lin_semigroup_alg
    (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) {m0 temp Llin : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin)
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
            (fun w => S g0 s ((v_shift3D s z).1, w)) z.2)) :
    let M := maxwellian m0 u temp
    -- Scaling
    (∀ (c : ℝ) (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t ≥ 0, S (fun z => c * g0 z) t = fun z => c * S g0 t z) ∧
    -- Semigroup composition
    (∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ s ≥ 0, ∀ t ≥ 0, S g0 (s + t) = S (S g0 s) t) ∧
    -- Monotonicity of `Y`-energy
    (∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 →
        (∫ z : NearPhase, S g0 t2 z ^ 2 / M z.2) ≤ ∫ z : NearPhase, S g0 t1 z ^ 2 / M z.2) := by
  intro M
  obtain ⟨CP, cgap, hCP, hcgap, hPprop⟩ := linProjLoc_properties hZ5 hCIP hm0 htemp (u := u)
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hscale : ∀ (c : ℝ) (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t ≥ 0, S (fun z => c * g0 z) t = fun z => c * S g0 t z := by
    intro c g0 A hA hg0m hg0b t ht
    have hcg_b (z : NearPhase) : linXWeight M z.2 * |c * g0 z| ≤ |c| * A := by
      rw [abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hg0b z) (abs_nonneg c)
    obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS (fun z => c * g0 z) (|c| * A) (mul_nonneg (abs_nonneg c) hA)
      (measurable_const.mul hg0m) hcg_b
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS g0 A hA hg0m hg0b
    let f2 : ℝ → NearPhase → ℝ := fun r z => c * S g0 r z
    let B := (2 * |c| * A) * Real.exp (Llin * t)
    refine v_lin_mild_unique hZ5 hm0 htemp ht (B := B) (by positivity)
      (f1 := S (fun z => c * g0 z)) (f2 := f2) h1m (measurable_const.mul h2m)
      (fun r hr z => (h1b r hr.1 z).trans (by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        have hnn : 0 ≤ 2 * |c| * A := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hA
        calc 2 * (|c| * A) * Real.exp (Llin * r)
            = 2 * |c| * A * Real.exp (Llin * r) := by ring
          _ ≤ 2 * |c| * A * Real.exp (Llin * t) := mul_le_mul_of_nonneg_left hle hnn))
      (fun r hr z => by
        dsimp only [f2]
        rw [abs_mul, mul_left_comm]
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        have hnn : 0 ≤ 2 * |c| * A := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) hA
        calc |c| * (linXWeight M z.2 * |S g0 r z|)
            ≤ |c| * ((2 * A) * Real.exp (Llin * r)) := mul_le_mul_of_nonneg_left (h2b r hr.1 z) (abs_nonneg c)
          _ = 2 * |c| * A * Real.exp (Llin * r) := by ring
          _ ≤ 2 * |c| * A * Real.exp (Llin * t) := mul_le_mul_of_nonneg_left hle hnn)
      (by funext z; simp [f2, h10, h20])
      (fun z r hr => by simpa only [h10] using h1c z r hr.1)
      (fun z r hr => by
        obtain ⟨hi, he⟩ := h2c z r hr.1
        have hLsmul (s : ℝ) (hs : s ∈ uIoc 0 r) :
            linOpL M (fun w => c * S g0 s ((v_shift3D s z).1, w)) z.2 =
              c * linOpL M (fun w => S g0 s ((v_shift3D s z).1, w)) z.2 := by
          rw [uIoc_of_le hr.1] at hs
          have hslice : LinXBound M (2 * A * Real.exp (Llin * s))
              (fun w => S g0 s ((v_shift3D s z).1, w)) :=
            ⟨h2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
              fun w => h2b s hs.1.le ((v_shift3D s z).1, w)⟩
          have hKs := lin_K_smul hZ5 hm0 htemp (by positivity) c hslice z.2
          unfold linOpL; rw [hKs]; ring
        refine ⟨(hi.const_mul c).congr fun s hs => (hLsmul s hs).symm, ?_⟩
        dsimp only [f2]
        rw [h20, he, mul_add, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        exact (hLsmul s (by rwa [uIoc_of_le hr.1])).symm)
      t ⟨ht, le_rfl⟩
  have hcomp : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ s ≥ 0, ∀ t ≥ 0, S g0 (s + t) = S (S g0 s) t := by
    intro g0 A hA hg0m hg0b s hs t ht
    obtain ⟨h1m, h10, h1b, _, h1c⟩ := hS g0 A hA hg0m hg0b
    let As := (2 * A) * Real.exp (Llin * s)
    have hsm : Measurable (S g0 s) := h1m.comp (measurable_const.prodMk measurable_id)
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS (S g0 s) As (by positivity) hsm (h1b s hs)
    let f1 : ℝ → NearPhase → ℝ := fun r z => S g0 (s + r) z
    let B := (2 * As) * Real.exp (Llin * t)
    refine v_lin_mild_unique hZ5 hm0 htemp ht (by positivity)
      (f1 := f1) (f2 := S (S g0 s))
      (h1m.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)) h2m
      (fun r hr z => (h1b (s + r) (add_nonneg hs hr.1) z).trans (by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)
        calc 2 * A * Real.exp (Llin * (s + r))
            = (2 * A * Real.exp (Llin * s)) * Real.exp (Llin * r) := by
              rw [mul_add, Real.exp_add]; ring
          _ ≤ 2 * (2 * A * Real.exp (Llin * s)) * Real.exp (Llin * t) := by
              have h1 : 0 ≤ 2 * A * Real.exp (Llin * s) := by positivity
              have h2 : 0 ≤ Real.exp (Llin * r) := (Real.exp_pos _).le
              nlinarith))
      (fun r hr z => (h2b r hr.1 z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
      (by funext z; simp [f1, h20])
      (fun z r hr => by
        let z0 := v_shift3D (-s) z
        have hz_add (τ : ℝ) : v_shift3D τ z0 = v_shift3D (τ - s) z := by
          unfold z0; rw [v_near_shift_add]; congr 1; ring
        have hz_s : v_shift3D s z0 = z := by rw [hz_add s, sub_self, v_near_shift_zero]
        have hz_sr : v_shift3D (s + r) z0 = v_shift3D r z := by rw [hz_add (s + r), add_sub_cancel_left]
        obtain ⟨hi1, he1⟩ := h1c z0 s hs
        obtain ⟨hi2, he2⟩ := h1c z0 (s + r) (add_nonneg hs hr.1)
        have hi_seg : IntervalIntegrable
            (fun τ => linOpL M (fun w => S g0 τ ((v_shift3D (τ - s) z).1, w)) z.2) volume s (s + r) := by
          refine ((hi1.symm).trans hi2).congr fun τ _ => ?_
          change linOpL M (fun w => S g0 τ ((v_shift3D τ z0).1, w)) z0.2 = _
          rw [hz_add τ]; rfl
        have hi_shift : IntervalIntegrable
            (fun τ => linOpL M (fun w => S g0 (s + τ) ((v_shift3D τ z).1, w)) z.2) volume 0 r := by
          have hco := hi_seg.comp_add_right s
          have hco' : IntervalIntegrable
              (fun τ => linOpL M (fun w => S g0 (τ + s) ((v_shift3D (τ + s - s) z).1, w)) z.2) volume 0 r := by
            simpa only [sub_self, add_sub_cancel_left] using hco
          refine hco'.congr fun τ _ => ?_
          rw [add_sub_cancel_right, add_comm τ s]
        refine ⟨hi_shift, ?_⟩
        have hint : (∫ τ in (0 : ℝ)..r, linOpL M (fun w => S g0 (s + τ) ((v_shift3D τ z).1, w)) z.2) =
            (∫ τ in (0 : ℝ)..(s + r), linOpL M (fun w => S g0 τ ((v_shift3D τ z0).1, w)) z0.2) -
            (∫ τ in (0 : ℝ)..s, linOpL M (fun w => S g0 τ ((v_shift3D τ z0).1, w)) z0.2) := by
          have hl : (∫ τ in (0 : ℝ)..r, linOpL M (fun w => S g0 (s + τ) ((v_shift3D τ z).1, w)) z.2) =
              ∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((v_shift3D (τ - s) z).1, w)) z.2 := by
            have hfun : (fun τ => linOpL M (fun w => S g0 (s + τ) ((v_shift3D τ z).1, w)) z.2) =
                fun τ => linOpL M (fun w => S g0 (τ + s) ((v_shift3D (τ + s - s) z).1, w)) z.2 := by
              funext τ; rw [add_sub_cancel_right, add_comm s τ]
            rw [hfun, intervalIntegral.integral_comp_add_right
              (f := fun τ => linOpL M (fun w => S g0 τ ((v_shift3D (τ - s) z).1, w)) z.2) s]
            simp [add_comm]
          rw [hl]
          have hcg : (∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((v_shift3D (τ - s) z).1, w)) z.2) =
              ∫ τ in s..(s + r), linOpL M (fun w => S g0 τ ((v_shift3D τ z0).1, w)) z0.2 :=
            intervalIntegral.integral_congr fun τ _ => by rw [hz_add τ]; rfl
          rw [hcg]
          have hcomb := intervalIntegral.integral_add_adjacent_intervals hi1 ((hi1.symm).trans hi2)
          linarith
        dsimp only [f1]
        rw [add_zero, hint]
        rw [hz_s] at he1
        rw [hz_sr] at he2
        linarith)
      (fun z r hr => by simpa only [h20] using h2c z r hr.1)
      t ⟨ht, le_rfl⟩
  have hmono : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 →
        (∫ z : NearPhase, S g0 t2 z ^ 2 / M z.2) ≤ ∫ z : NearPhase, S g0 t1 z ^ 2 / M z.2 := by
    intro g0 A hA hg0m hg0b t1 t2 ht1 h12
    let τ := t2 - t1
    have hτ : 0 ≤ τ := sub_nonneg.mpr h12
    obtain ⟨h1m, _, h1b, _, _⟩ := hS g0 A hA hg0m hg0b
    let A1 := (2 * A) * Real.exp (Llin * t1)
    have h1sm : Measurable (S g0 t1) := h1m.comp (measurable_const.prodMk measurable_id)
    obtain ⟨h2m, h20, h2b, _, h2c⟩ := hS (S g0 t1) A1 (by positivity) h1sm (h1b t1 ht1)
    have heq2 : S g0 t2 = S (S g0 t1) τ := by
      have hadd : t1 + τ = t2 := add_sub_cancel t1 t2
      rw [← hadd, hcomp g0 A hA hg0m hg0b t1 ht1 τ hτ]
    rw [heq2]
    let Bτ := (2 * A1) * Real.exp (Llin * τ)
    obtain ⟨hnu_i, hK_i, hid⟩ := v_lin_energy_identity hZ5 hm0 htemp (A := Bτ) (by positivity) hτ h2m
      (fun r hr z => (h2b r hr.1 z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hLlin.le)) (by positivity)))
      (fun z r hr => by simpa only [h20] using h2c z r hr.1)
    rw [h20] at hid
    -- Show dissipation term `∫ s in Ioc 0 τ, ∫ z, (nu g^2/M - K g * g / M) ≥ 0`
    have hdiss_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) τ, ∫ z : NearPhase,
        (nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2 -
          linOpK M (fun w => S (S g0 t1) s (z.1, w)) z.2 * S (S g0 t1) s z / M z.2) := by
      have hsub_i : Integrable (fun p : ℝ × NearPhase =>
          nu M p.2.2 * S (S g0 t1) p.1 p.2 ^ 2 / M p.2.2 -
            linOpK M (fun w => S (S g0 t1) p.1 (p.2.1, w)) p.2.2 * S (S g0 t1) p.1 p.2 / M p.2.2)
          ((volume.restrict (Ioc (0 : ℝ) τ)).prod volume) := hnu_i.sub hK_i
      have hae_s : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc (0 : ℝ) τ)),
          s ∈ Ioc (0 : ℝ) τ ∧
          Integrable (fun z : NearPhase => nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2) ∧
          Integrable (fun z : NearPhase =>
            nu M z.2 * S (S g0 t1) s z ^ 2 / M z.2 -
              linOpK M (fun w => S (S g0 t1) s (z.1, w)) z.2 * S (S g0 t1) s z / M z.2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          hnu_i.prod_right_ae, hsub_i.prod_right_ae] with s hs h1 h2
        exact ⟨hs, h1, h2⟩
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_s] with s ⟨hs, hnu_s, hsub_s⟩
      rw [Measure.volume_eq_prod, integral_prod _ hsub_s]
      refine integral_nonneg_of_ae ?_
      have hnu_x : ∀ᵐ x : Torus3 ∂volume,
          Integrable (fun v : Vec3 => nu M v * S (S g0 t1) s (x, v) ^ 2 / M v) := by
        rw [Measure.volume_eq_prod] at hnu_s
        exact hnu_s.prod_right_ae
      filter_upwards [hnu_x] with x hx
      have hslice : LinXBound M Bτ (fun w => S (S g0 t1) s (x, w)) :=
        ⟨h2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => (h2b s hs.1.le (x, w)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLlin.le)) (by positivity))⟩
      have hgap_x := ((hPprop _ Bτ (by positivity) hslice).2.2.2 hx).2
      have hnn : 0 ≤ cgap * ∫ v : Vec3, nu M v * (S (S g0 t1) s (x, v) -
          linProjLoc m0 temp u (fun w => S (S g0 t1) s (x, w)) v) ^ 2 / M v :=
        mul_nonneg hcgap.le (integral_nonneg fun v =>
          div_nonneg (mul_nonneg (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le)
            (sq_nonneg _)) (hMp v).le)
      exact hnn.trans hgap_x
    linarith
  exact ⟨hscale, hcomp, hmono⟩

private def v_LinMild (ν : Vec3 → ℝ) (G : (Vec3 → ℝ) → Vec3 → ℝ)
    (F f : ℝ → NearPhase → ℝ) : Prop :=
  ∀ z : NearPhase, ∀ t ≥ 0,
    IntervalIntegrable (fun s => linRhs ν G F f (s, v_shift3D s z)) volume 0 t ∧
    f t (v_shift3D t z) = f 0 z + ∫ s in (0 : ℝ)..t, linRhs ν G F f (s, v_shift3D s z)

private lemma v_lin_duh_meas {ν : Vec3 → ℝ} (hν : Measurable ν) {g0 : NearPhase → ℝ}
    (hg0 : Measurable g0) {H : ℝ × NearPhase → ℝ} (hH : Measurable H) :
    Measurable (fun p : ℝ × NearPhase =>
      nearDuh (ν p.2.2) (g0 (v_shift3D (-p.1) p.2)) (fun s => H (s, v_shift3D (s - p.1) p.2)) p.1) := by
  have hG : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
      nearAccum (ν p.1.2.2) (fun s => H (s, v_shift3D (s - p.1.1) p.1.2)) p.2) := by
    unfold nearAccum
    have h1 : Measurable (fun p : (ℝ × NearPhase) × ℝ => Real.exp (ν p.1.2.2 * p.2)) :=
      ((hν.comp measurable_fst.snd.snd).mul measurable_snd).exp
    have harg : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
        (p.2, v_shift3D (p.2 - p.1.1) p.1.2)) :=
      measurable_snd.prodMk (v_near_shift3D_meas.comp
        ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))
    exact h1.mul (hH.comp harg)
  have hset : MeasurableSet {q : (ℝ × NearPhase) × ℝ | q.2 ∈ Ioc (0 : ℝ) q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hind : Measurable (fun q : (ℝ × NearPhase) × ℝ =>
      if q.2 ∈ Ioc (0 : ℝ) q.1.1 then
        nearAccum (ν q.1.2.2) (fun s => H (s, v_shift3D (s - q.1.1) q.1.2)) q.2
      else 0) := Measurable.ite hset hG measurable_const
  have hI : Measurable (fun p : ℝ × NearPhase =>
      ∫ s in Ioc (0 : ℝ) p.1,
        nearAccum (ν p.2.2) (fun s => H (s, v_shift3D (s - p.1) p.2)) s) := by
    have heq : (fun p : ℝ × NearPhase =>
        ∫ s in Ioc (0 : ℝ) p.1,
          nearAccum (ν p.2.2) (fun s => H (s, v_shift3D (s - p.1) p.2)) s) =
        fun p => ∫ s : ℝ,
          if s ∈ Ioc (0 : ℝ) p.1 then
            nearAccum (ν p.2.2) (fun s => H (s, v_shift3D (s - p.1) p.2)) s
          else 0 := by
      funext p
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun s => by
        by_cases hs : s ∈ Ioc (0 : ℝ) p.1 <;> simp [hs])
    rw [heq]
    exact hind.stronglyMeasurable.integral_prod_right.measurable
  unfold nearDuh
  have he : Measurable (fun p : ℝ × NearPhase => Real.exp (-ν p.2.2 * p.1)) :=
    (((hν.comp measurable_snd.snd).neg).mul measurable_fst).exp
  have ha : Measurable (fun p : ℝ × NearPhase => g0 (v_shift3D (-p.1) p.2)) :=
    hg0.comp (v_near_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd))
  exact he.mul (ha.add hI)

private lemma v_lin_source_integrable {w : Vec3 → ℝ} (hw : ∀ v, 0 < w v)
    {H : ℝ × NearPhase → ℝ} (hH : Measurable H) {c Λ : ℝ} (z : NearPhase)
    (hb : ∀ s ≥ 0, ∀ x, w z.2 * |H (s, (x, z.2))| ≤ c * Real.exp (Λ * s))
    (D a t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (nearAccum D (fun s => H (s, v_shift3D (s - a) z))) (Ioc (0 : ℝ) t) volume := by
  have hPm : Measurable (fun s => H (s, v_shift3D (s - a) z)) :=
    hH.comp (measurable_id.prodMk (v_near_shift3D_meas.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const)))
  refine lin_duh_integrable ht hPm (C := c / w z.2) (L := Λ) fun s hs => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (hw z.2), mul_comm]
  exact hb s hs.1 (v_shift3D (s - a) z).1

private lemma v_lin_duh_to_mild {w ν : Vec3 → ℝ} (hw : ∀ v, 0 < w v)
    {H : ℝ × NearPhase → ℝ} (hH : Measurable H) {c Λ : ℝ} {g0 : NearPhase → ℝ}
    {f : ℝ → NearPhase → ℝ}
    (z : NearPhase)
    (hb : ∀ s ≥ 0, ∀ x, w z.2 * |H (s, (x, z.2))| ≤ c * Real.exp (Λ * s))
    (hduh : ∀ t ≥ 0, ∀ x : Torus3, f t (x, z.2) = nearDuh (ν z.2) (g0 (v_shift3D (-t) (x, z.2)))
      (fun s => H (s, v_shift3D (s - t) (x, z.2))) t)
    (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => H (s, v_shift3D s z) - ν z.2 * f s (v_shift3D s z)) volume 0 t ∧
    f t (v_shift3D t z) = g0 z + ∫ s in (0 : ℝ)..t, (H (s, v_shift3D s z) - ν z.2 * f s (v_shift3D s z)) := by
  let P : ℝ → ℝ := fun s => H (s, v_shift3D s z)
  have hsh (s r : ℝ) : v_shift3D (s - r) (v_shift3D r z) = v_shift3D s z := by
    rw [v_near_shift_add]; congr 1; ring
  have hduh_z (r : ℝ) (hr : 0 ≤ r) : f r (v_shift3D r z) = nearDuh (ν z.2) (g0 z) P r := by
    have h1 : f r (v_shift3D r z) = nearDuh (ν z.2) (g0 (v_shift3D (-r) (v_shift3D r z)))
        (fun s => H (s, v_shift3D (s - r) (v_shift3D r z))) r := hduh r hr (v_shift3D r z).1
    rw [v_near_shift_add, add_neg_cancel, v_near_shift_zero] at h1
    simpa only [hsh] using h1
  have hPi : IntervalIntegrable (nearAccum (ν z.2) P) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simpa only [sub_zero] using v_lin_source_integrable hw hH z hb (ν z.2) 0 t ht
  have hP0 : IntervalIntegrable P volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have h1 := v_lin_source_integrable hw hH z hb 0 0 t ht
    refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioc
    change Real.exp (0 * s) * H (s, v_shift3D (s - 0) z) = H (s, v_shift3D s z)
    rw [zero_mul, Real.exp_zero, one_mul, sub_zero]
  have hac := near_duh_ac (a := g0 z) ht hPi
  have hcont : ContinuousOn (fun s => nearDuh (ν z.2) (g0 z) P s) (Icc (0 : ℝ) t) := by
    unfold nearDuh
    have h1 : ContinuousOn (fun s : ℝ => ∫ r in Ioc (0 : ℝ) s, nearAccum (ν z.2) P r) (Icc (0 : ℝ) t) := by
      have h2 : IntegrableOn (nearAccum (ν z.2) P) (Icc (0 : ℝ) t) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hPi
      exact intervalIntegral.continuousOn_primitive h2
    exact (show Continuous (fun s : ℝ => Real.exp (-ν z.2 * s)) by fun_prop).continuousOn.mul
      (continuousOn_const.add h1)
  have hy : IntervalIntegrable (fun s => ν z.2 * nearDuh (ν z.2) (g0 z) P s) volume 0 t := by
    refine IntervalIntegrable.const_mul ?_ _
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])
  have hcongr (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      P s - ν z.2 * nearDuh (ν z.2) (g0 z) P s = H (s, v_shift3D s z) - ν z.2 * f s (v_shift3D s z) := by
    rw [hduh_z s hs.1.le]
  refine ⟨(hP0.sub hy).congr fun s hs => ?_, ?_⟩
  · rw [uIoc_of_le ht] at hs
    exact hcongr s hs
  · rw [hduh_z t ht, hac, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hcongr s hs

private lemma v_lin_inhom_exists {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ)
    {F : ℝ → NearPhase → ℝ} (hFm : Measurable (Function.uncurry F)) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ≥ 0, ∀ z, w z.2 * |F s z| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ))
    {g0 : NearPhase → ℝ} (hg0m : Measurable g0) {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hg0b : ∀ z, w z.2 * |g0 z| ≤ A0) :
    ∃ f : ℝ → NearPhase → ℝ, Measurable (Function.uncurry f) ∧ f 0 = g0 ∧
      (∀ t ≥ 0, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t)) ∧
      v_LinMild ν G F f := by
  have h1α : 0 < 1 - α := by linarith [hG.α_lt]
  let A : ℝ := A0 + CF / (1 - α)
  have hdiv : 0 ≤ CF / (1 - α) := div_nonneg hCF h1α.le
  have hA : 0 ≤ A := add_nonneg hA0 hdiv
  have hAA : α * A + CF ≤ A := by
    have h1 : CF = (CF / (1 - α)) * (1 - α) := (div_mul_cancel₀ CF h1α.ne').symm
    have h2 : 0 ≤ (1 - α) * A0 := mul_nonneg h1α.le hA0
    unfold A
    nlinarith
  let H : (ℝ → NearPhase → ℝ) → ℝ × NearPhase → ℝ := fun f p =>
    G (fun y => f p.1 (p.2.1, y)) p.2.2 + F p.1 p.2
  let Φ : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun f t z =>
    if 0 ≤ t then
      nearDuh (ν z.2) (g0 (v_shift3D (-t) z)) (fun s => H f (s, v_shift3D (s - t) z)) t
    else 0
  have hHm (f : ℝ → NearPhase → ℝ) (hf : Measurable (Function.uncurry f)) : Measurable (H f) :=
    (hG.meas f hf).add hFm
  have hslice (f : ℝ → NearPhase → ℝ) (B : ℝ) (hf : LinWTube w Λ B f) (s : ℝ) (hs : 0 ≤ s)
      (x : Torus3) : LinWB w (B * Real.exp (Λ * s)) (fun y => f s (x, y)) :=
    lin_wb_slice hf.1 x fun v => by simpa only [sub_zero] using hf.2.2 s hs (x, v)
  have hHb (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (s : ℝ) (hs : 0 ≤ s) (z : NearPhase) :
      w z.2 * |H f (s, z)| ≤ A * Real.exp (Λ * s) * (ν z.2 + Λ) := by
    have h1 := hG.bound _ _ (mul_nonneg hA (Real.exp_pos _).le) (hslice f A hf s hs z.1) z.2
    have h2 := hFb s hs z
    have h3 : |H f (s, z)| ≤ |G (fun y => f s (z.1, y)) z.2| + |F s z| := abs_add_le _ _
    have h4 : 0 ≤ Real.exp (Λ * s) * (ν z.2 + Λ) := mul_nonneg (Real.exp_pos _).le (hG.rate _)
    calc w z.2 * |H f (s, z)|
        ≤ w z.2 * (|G (fun y => f s (z.1, y)) z.2| + |F s z|) :=
          mul_le_mul_of_nonneg_left h3 (hG.w_pos _).le
      _ = w z.2 * |G (fun y => f s (z.1, y)) z.2| + w z.2 * |F s z| := mul_add _ _ _
      _ ≤ α * (A * Real.exp (Λ * s)) * (ν z.2 + Λ) + CF * Real.exp (Λ * s) * (ν z.2 + Λ) :=
          add_le_add h1 h2
      _ = (α * A + CF) * (Real.exp (Λ * s) * (ν z.2 + Λ)) := by ring
      _ ≤ A * (Real.exp (Λ * s) * (ν z.2 + Λ)) := mul_le_mul_of_nonneg_right hAA h4
      _ = A * Real.exp (Λ * s) * (ν z.2 + Λ) := by ring
  have hHb' (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (z : NearPhase) :
      ∀ s ≥ 0, ∀ x, w z.2 * |H f (s, (x, z.2))| ≤ (A * (ν z.2 + Λ)) * Real.exp (Λ * s) := by
    intro s hs x
    exact (hHb f hf s hs (x, z.2)).trans_eq (by ring)
  have hint (f : ℝ → NearPhase → ℝ) (hf : LinWTube w Λ A f) (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      IntegrableOn (nearAccum (ν z.2) (fun s => H f (s, v_shift3D (s - t) z))) (Ioc (0 : ℝ) t) volume :=
    v_lin_source_integrable hG.w_pos (hHm f hf.1) z (hHb' f hf z) (ν z.2) t t ht
  have hzero_int (D t : ℝ) : IntegrableOn (nearAccum D (fun _ => 0)) (Ioc (0 : ℝ) t) volume := by
    have hze : nearAccum D (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
    rw [hze]; exact integrableOn_zero
  have hzero_duh (D t : ℝ) : nearDuh D 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
  have hmap : ∀ f, LinWTube w Λ A f → LinWTube w Λ A (Φ f) := by
    intro f hf
    refine ⟨Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (v_lin_duh_meas hG.ν_meas hg0m (hHm f hf.1)) measurable_const,
      fun t ht z => by simp [Φ, not_le.mpr ht], fun t ht z => ?_⟩
    simp only [Φ, if_pos ht]
    rw [← hzero_duh (ν z.2) t]
    refine near_duh_estimate ht (hG.w_pos z.2).le (hint f hf t ht z) (hzero_int _ _) ?_ ?_
    · rw [sub_zero]
      exact (hg0b (v_shift3D (-t) z)).trans (le_add_of_nonneg_right hdiv)
    · intro s hs
      rw [sub_zero]
      exact hHb f hf s hs.1 (v_shift3D (s - t) z)
  have hcontract : ∀ f g, LinWTube w Λ A f → LinWTube w Λ A g →
      ∀ B : ℝ, 0 ≤ B → LinWDist w Λ B f g → LinWDist w Λ (α * B) (Φ f) (Φ g) := by
    intro f g hf hg B hB hfg t ht z
    simp only [Φ, if_pos ht]
    refine near_duh_estimate ht (hG.w_pos z.2).le (hint f hf t ht z) (hint g hg t ht z) ?_ ?_
    · rw [sub_self, abs_zero, mul_zero]; exact mul_nonneg hG.α_nonneg hB
    · intro s hs
      let x := (v_shift3D (s - t) z).1
      have hfs := hslice f A hf s hs.1 x
      have hgs := hslice g A hg s hs.1 x
      have hA' : 0 ≤ A * Real.exp (Λ * s) := mul_nonneg hA (Real.exp_pos _).le
      have hds : LinWB w (B * Real.exp (Λ * s)) (fun y => f s (x, y) - g s (x, y)) :=
        ⟨hfs.1.sub hgs.1, fun v => hfg s hs.1 (x, v)⟩
      have h1 : H f (s, v_shift3D (s - t) z) - H g (s, v_shift3D (s - t) z) =
          G (fun y => f s (x, y) - g s (x, y)) z.2 := by
        rw [hG.sub _ _ _ _ hA' hA' hfs hgs z.2]
        change (G (fun y => f s (x, y)) z.2 + F s (v_shift3D (s - t) z)) -
          (G (fun y => g s (x, y)) z.2 + F s (v_shift3D (s - t) z)) = _
        ring
      change w z.2 * |H f (s, v_shift3D (s - t) z) - H g (s, v_shift3D (s - t) z)| ≤ _
      rw [h1]
      exact (hG.bound _ _ (mul_nonneg hB (Real.exp_pos _).le) hds z.2).trans_eq (by ring)
  obtain ⟨f, hft, hfix⟩ := lin_picard_fixed_w hG.w_pos hA hG.α_nonneg hG.α_lt Φ hmap hcontract
  have hduh (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
      f t z = nearDuh (ν z.2) (g0 (v_shift3D (-t) z)) (fun s => H f (s, v_shift3D (s - t) z)) t := by
    have h1 := congrFun (congrFun hfix t) z
    simpa only [Φ, if_pos ht] using h1.symm
  have hf0 : f 0 = g0 := by
    funext z
    rw [hduh 0 le_rfl z]
    simp [nearDuh, v_near_shift_zero]
  refine ⟨f, hft.1, hf0, fun t ht z => by simpa only [sub_zero] using hft.2.2 t ht z, ?_⟩
  intro z t ht
  rw [hf0]
  exact v_lin_duh_to_mild hG.w_pos (hHm f hft.1) z (hHb' f hft z)
    (fun t ht x => hduh t ht (x, z.2)) t ht

private lemma v_lin_inhom_bound {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → NearPhase → ℝ} (hfm : Measurable (Function.uncurry f)) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ B)
    {A0 : ℝ} (hA0 : 0 ≤ A0) (hf0 : ∀ z, w z.2 * |f 0 z| ≤ A0) {CF : ℝ} (hCF : 0 ≤ CF)
    (hch : ∀ z : NearPhase, ∃ R : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) T, w z.2 * |R s| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun s => G (fun y => f s ((v_shift3D s z).1, y)) z.2 + R s -
          ν z.2 * f s (v_shift3D s z)) volume 0 t ∧
        f t (v_shift3D t z) = f 0 z + ∫ s in (0 : ℝ)..t,
          (G (fun y => f s ((v_shift3D s z).1, y)) z.2 + R s - ν z.2 * f s (v_shift3D s z))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t) := by
  have h1α : 0 < 1 - α := by linarith [hG.α_lt]
  let A : ℝ := A0 + CF / (1 - α)
  have hdiv : 0 ≤ CF / (1 - α) := div_nonneg hCF h1α.le
  have hA : 0 ≤ A := add_nonneg hA0 hdiv
  have hAA : α * A + CF ≤ A := by
    have h1 : CF = (CF / (1 - α)) * (1 - α) := (div_mul_cancel₀ CF h1α.ne').symm
    have h2 : 0 ≤ (1 - α) * A0 := mul_nonneg h1α.le hA0
    unfold A
    nlinarith
  let B' : ℝ := B * Real.exp (|Λ| * T)
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.exp_pos _).le
  have hBB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : B ≤ B' * Real.exp (Λ * t) := by
    unfold B'
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hB (Real.one_le_exp ?_)
    have h1 : -(|Λ| * T) ≤ Λ * t := by
      have h2 : |Λ| * t ≤ |Λ| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      have h3 : -|Λ| * t ≤ Λ * t := mul_le_mul_of_nonneg_right (neg_abs_le Λ) ht.1
      linarith
    linarith
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : NearPhase,
      w z.2 * |f t z| ≤ (α ^ n * B' + A) * Real.exp (Λ * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht z
      rw [pow_zero, one_mul, add_mul]
      exact ((hfb t ht z).trans (hBB t ht)).trans
        (le_add_of_nonneg_right (mul_nonneg hA (Real.exp_pos _).le))
    | succ n ih =>
      intro t ht z
      let z0 := v_shift3D (-t) z
      have hz0 : v_shift3D t z0 = z := by
        unfold z0; rw [v_near_shift_add, neg_add_cancel, v_near_shift_zero]
      obtain ⟨R, hR, hch0⟩ := hch z0
      let P : ℝ → ℝ := fun s => G (fun y => f s ((v_shift3D s z0).1, y)) z.2 + R s
      let y : ℝ → ℝ := fun s => f s (v_shift3D s z0)
      have hym : Measurable y :=
        hfm.comp (measurable_id.prodMk (v_near_shift3D_meas.comp (measurable_id.prodMk measurable_const)))
      have hyi : IntervalIntegrable y volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        refine (integrableOn_const (C := B / w z.2) (by simp)).mono' hym.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, le_div_iff₀ (hG.w_pos z.2), mul_comm]
        exact hfb s ⟨hs.1.le, hs.2⟩ (v_shift3D s z0)
      have hPi : IntervalIntegrable P volume 0 T := by
        have h1 := (hch0 T ⟨hT, le_rfl⟩).1.add (hyi.const_mul (ν z.2))
        refine h1.congr fun s _ => ?_
        change (G (fun y => f s ((v_shift3D s z0).1, y)) z.2 + R s - ν z.2 * f s (v_shift3D s z0)) +
          ν z.2 * f s (v_shift3D s z0) = _
        ring
      have hduh := lin_char_to_duh hT hPi (y := y) (a := f 0 z0) (D := ν z.2)
        (fun r hr => hch0 r hr) t ht
      change f t (v_shift3D t z0) = _ at hduh
      rw [hz0] at hduh
      have hzd : nearDuh (ν z.2) 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
      have hPt : IntegrableOn (nearAccum (ν z.2) P) (Ioc (0 : ℝ) t) volume := by
        have h1 : IntervalIntegrable P volume 0 t := hPi.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (h1.continuousOn_mul (show Continuous (fun s => Real.exp (ν z.2 * s)) by fun_prop).continuousOn)
      have hαn : 0 ≤ α ^ n * B' := mul_nonneg (pow_nonneg hG.α_nonneg _) hB'
      have hAn : α ^ (n + 1) * B' = α * (α ^ n * B') := by rw [pow_succ]; ring
      have hsub : nearDuh (ν z.2) (f 0 z0) P t =
          nearDuh (ν z.2) (f 0 z0) P t - nearDuh (ν z.2) 0 (fun _ => 0) t := by rw [hzd, sub_zero]
      rw [hduh, hsub]
      refine near_duh_estimate ht.1 (hG.w_pos z.2).le hPt ?_ ?_ ?_
      · have hze : nearAccum (ν z.2) (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
        rw [hze]; exact integrableOn_zero
      · rw [sub_zero]
        have h1 : w z.2 * |f 0 z0| ≤ A0 := hf0 z0
        have h2 : 0 ≤ α ^ (n + 1) * B' := mul_nonneg (pow_nonneg hG.α_nonneg _) hB'
        exact h1.trans ((le_add_of_nonneg_right hdiv).trans (le_add_of_nonneg_left h2))
      · intro s hs
        rw [sub_zero]
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hsl : LinWB w ((α ^ n * B' + A) * Real.exp (Λ * s)) (fun y => f s ((v_shift3D s z0).1, y)) :=
          lin_wb_slice hfm _ fun v => ih s hsT ((v_shift3D s z0).1, v)
        have h1 := hG.bound _ _ (mul_nonneg (add_nonneg hαn hA) (Real.exp_pos _).le) hsl z.2
        have h2 : w z.2 * |R s| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ) := hR s hsT
        have h4 : 0 ≤ Real.exp (Λ * s) * (ν z.2 + Λ) := mul_nonneg (Real.exp_pos _).le (hG.rate _)
        calc w z.2 * |P s|
            ≤ w z.2 * (|G (fun y => f s ((v_shift3D s z0).1, y)) z.2| + |R s|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (hG.w_pos _).le
          _ = w z.2 * |G (fun y => f s ((v_shift3D s z0).1, y)) z.2| + w z.2 * |R s| := mul_add _ _ _
          _ ≤ α * ((α ^ n * B' + A) * Real.exp (Λ * s)) * (ν z.2 + Λ) +
                CF * Real.exp (Λ * s) * (ν z.2 + Λ) := add_le_add h1 h2
          _ = (α * (α ^ n * B') + (α * A + CF)) * (Real.exp (Λ * s) * (ν z.2 + Λ)) := by ring
          _ ≤ (α * (α ^ n * B') + A) * (Real.exp (Λ * s) * (ν z.2 + Λ)) :=
              mul_le_mul_of_nonneg_right (by linarith) h4
          _ = (α ^ (n + 1) * B' + A) * Real.exp (Λ * s) * (ν z.2 + Λ) := by rw [hAn]; ring
  intro t ht z
  have hlim : Tendsto (fun n : ℕ => (α ^ n * B' + A) * Real.exp (Λ * t)) atTop
      (𝓝 ((0 * B' + A) * Real.exp (Λ * t))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hG.α_nonneg hG.α_lt).mul_const B').add_const A).mul_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n t ht z)

private lemma v_lin_mild_bound {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {T : ℝ} (hT : 0 ≤ T)
    {F f : ℝ → NearPhase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf : v_LinMild ν G F f)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ B)
    {A0 : ℝ} (hA0 : 0 ≤ A0) (hf0 : ∀ z, w z.2 * |f 0 z| ≤ A0) {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |F s z| ≤ CF * Real.exp (Λ * s) * (ν z.2 + Λ)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, w z.2 * |f t z| ≤ (A0 + CF / (1 - α)) * Real.exp (Λ * t) :=
  v_lin_inhom_bound hG hT hfm hB hfb hA0 hf0 hCF fun z =>
    ⟨fun s => F s (v_shift3D s z), fun s hs => hFb s hs (v_shift3D s z), fun t ht => hf z t ht.1⟩

private lemma v_lin_mild_sub {w ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ} {α Λ : ℝ}
    (hG : LinGain w ν G α Λ) {F1 F2 f1 f2 : ℝ → NearPhase → ℝ}
    (hf1m : Measurable (Function.uncurry f1)) (hf2m : Measurable (Function.uncurry f2))
    (hb1 : ∀ t ≥ 0, ∃ A ≥ 0, ∀ z, w z.2 * |f1 t z| ≤ A)
    (hb2 : ∀ t ≥ 0, ∃ A ≥ 0, ∀ z, w z.2 * |f2 t z| ≤ A)
    (h1 : v_LinMild ν G F1 f1) (h2 : v_LinMild ν G F2 f2) :
    v_LinMild ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) := by
  intro z t ht
  obtain ⟨hi1, he1⟩ := h1 z t ht
  obtain ⟨hi2, he2⟩ := h2 z t ht
  have hrhs (s : ℝ) (hs : 0 ≤ s) :
      linRhs ν G F1 f1 (s, v_shift3D s z) - linRhs ν G F2 f2 (s, v_shift3D s z) =
        linRhs ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) (s, v_shift3D s z) := by
    obtain ⟨A1, hA1, hB1⟩ := hb1 s hs
    obtain ⟨A2, hA2, hB2⟩ := hb2 s hs
    have h3 := hG.sub _ _ A1 A2 hA1 hA2
      (lin_wb_slice hf1m (v_shift3D s z).1 fun v => hB1 ((v_shift3D s z).1, v))
      (lin_wb_slice hf2m (v_shift3D s z).1 fun v => hB2 ((v_shift3D s z).1, v)) (v_shift3D s z).2
    unfold linRhs
    dsimp only
    rw [h3]
    ring
  have hcongr : ∀ s ∈ uIoc (0 : ℝ) t,
      linRhs ν G F1 f1 (s, v_shift3D s z) - linRhs ν G F2 f2 (s, v_shift3D s z) =
        linRhs ν G (fun t z => F1 t z - F2 t z) (fun t z => f1 t z - f2 t z) (s, v_shift3D s z) := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    exact hrhs s hs.1.le
  refine ⟨(hi1.sub hi2).congr hcongr, ?_⟩
  have h4 : (∫ s in (0 : ℝ)..t, linRhs ν G (fun t z => F1 t z - F2 t z)
      (fun t z => f1 t z - f2 t z) (s, v_shift3D s z)) =
      (∫ s in (0 : ℝ)..t, linRhs ν G F1 f1 (s, v_shift3D s z)) -
        ∫ s in (0 : ℝ)..t, linRhs ν G F2 f2 (s, v_shift3D s z) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    exact (hcongr s hs).symm
  rw [h4]
  change f1 t (v_shift3D t z) - f2 t (v_shift3D t z) = f1 0 z - f2 0 z + _
  rw [he1, he2]
  ring

private lemma v_lin_mild_translate {ν : Vec3 → ℝ} {G : (Vec3 → ℝ) → Vec3 → ℝ}
    {F f : ℝ → NearPhase → ℝ} (h : v_LinMild ν G F f) {a : ℝ} (ha : 0 ≤ a) :
    v_LinMild ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z) := by
  intro z t ht
  let z0 := v_shift3D (-a) z
  have hz0 (s : ℝ) : v_shift3D (a + s) z0 = v_shift3D s z := by
    unfold z0; rw [v_near_shift_add]; congr 1; ring
  have hz00 : v_shift3D a z0 = z := by
    have h1 := hz0 0
    rwa [add_zero, v_near_shift_zero] at h1
  obtain ⟨hi1, he1⟩ := h z0 a ha
  obtain ⟨hi2, he2⟩ := h z0 (a + t) (add_nonneg ha ht)
  have hi3 : IntervalIntegrable (fun s => linRhs ν G F f (s, v_shift3D s z0)) volume a (a + t) :=
    hi1.symm.trans hi2
  have hcomp (s : ℝ) : linRhs ν G F f (a + s, v_shift3D (a + s) z0) =
      linRhs ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z) (s, v_shift3D s z) := by
    rw [hz0 s]; rfl
  have hi4 : IntervalIntegrable (fun s => linRhs ν G F f (a + s, v_shift3D (a + s) z0)) volume 0 t := by
    have h1 := hi3.comp_add_left a
    simpa only [sub_self, add_sub_cancel_left] using h1
  refine ⟨hi4.congr fun s _ => hcomp s, ?_⟩
  have h5 : (∫ s in (0 : ℝ)..t, linRhs ν G (fun t z => F (a + t) z) (fun t z => f (a + t) z)
      (s, v_shift3D s z)) = ∫ s in a..(a + t), linRhs ν G F f (s, v_shift3D s z0) := by
    have h6 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t)
      (fun s => linRhs ν G F f (s, v_shift3D s z0)) a
    rw [add_zero] at h6
    rw [← h6]
    exact intervalIntegral.integral_congr fun s _ => (hcomp s).symm
  rw [h5]
  change f (a + t) (v_shift3D t z) = f (a + 0) z + _
  have h7 := intervalIntegral.integral_add_adjacent_intervals hi1 hi3
  rw [hz00] at he1
  rw [hz0 t] at he2
  rw [add_zero, he2, he1, ← h7]
  ring

end BoltzmannRelaxation.PartII
