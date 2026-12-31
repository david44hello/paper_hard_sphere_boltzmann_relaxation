-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialDerivative
import all BoltzmannRelaxation.Proofs.SpatialDerivative
import all BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma norm_of_coordinates {v : Vec3} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, |v i| ≤ A) : ‖v‖ ≤ 3 * A := by
  have hs : ‖v‖ ^ 2 ≤ ∑ _i : Fin 3, A ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by simpa using h i) 2)
  simp at hs
  nlinarith [sq_nonneg A]

set_option maxHeartbeats 2400000 in
private lemma spatial_mollify
    (K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 : SpacePoint → ℝ) (dn0 : SpacePoint → Vec3)
    (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (hn : SMom n0 u (‖u‖ ^ 2 + 3 * temp))
    (hdmeas : Measurable dn0)
    (hderiv : WeakGradient n0 dn0)
    (hbound : ∀ᵐ xv : SpacePoint ∂volume,
      n0 xv + ‖dn0 xv‖ ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (A b : ℝ) (p : ℕ → SpacePoint → ℝ) (dp : ℕ → SpacePoint → Vec3) (e : ℕ → ℝ),
      0 < A ∧ 0 < b ∧
      Tendsto e atTop (𝓝 0) ∧
      DConv (fun k x => ang x.2 ^ 2 * p k x)
        (fun x : SpacePoint => ang x.2 ^ 2 * n0 x) ∧
      ∀ k, 0 ≤ e k ∧ SMom (p k) u (‖u‖ ^ 2 + 3 * temp + e k) ∧
        Continuous (p k) ∧ Continuous (dp k) ∧
        HasSpatialGrad3D (p k) (dp k) ∧
        ∀ x, p k x + ‖dp k x‖ ≤ A * Real.exp (-b * ‖x.2‖ ^ 2) := by
  classical
  have hnb : ∀ᵐ x ∂volume, |n0 x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2) := by
    filter_upwards [hbound] with x hx
    rw [abs_of_nonneg (hn.nn x)]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hx
  let B (i : Fin 3) := fun x => dn0 x i
  have hdm (i : Fin 3) : Measurable (B i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hdmeas
  have hdb (i : Fin 3) : ∀ᵐ x ∂volume, |B i x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2) := by
    filter_upwards [hbound] with x hx
    exact (show |B i x| ≤ ‖dn0 x‖ from by simpa [B] using PiLp.norm_apply_le (dn0 x) i).trans
      ((le_add_of_nonneg_left (hn.nn x)).trans hx)
  have hdi (i : Fin 3) : Integrable (B i) := by
    apply ((sp_spatial_gauss_int hβ0).const_mul K0).mono' (hdm i).aestronglyMeasurable
    filter_upwards [hdb i] with x hx
    rwa [Real.norm_eq_abs]
  have hrough (g : SpacePoint → ℝ)
      (hg : ∀ᵐ x ∂volume, |g x| ≤ K0 * Real.exp (-β0 * ‖x.2‖ ^ 2)) :
      ∀ᵐ x ∂volume, |g x| ≤ K0 := by
    filter_upwards [hg] with x hx
    exact hx.trans (mul_le_of_le_one_right hK0.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ0.le) (sq_nonneg _))))
  have hwi := sp_weight_int hn.meas hK0.le hβ0 hnb
  have htrans := sp_translation_weighted n0 hn.meas hwi
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have hε1 (k : ℕ) : ε k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex (k : ℕ) : ∃ (δ : ℝ) (K : SpacePoint → ℝ),
      0 < δ ∧ δ ≤ ε k ∧ SKernel K δ ∧
      (∫ x : SpacePoint, ang x.2 ^ 2 * |sp_smear K n0 x - n0 x|) ≤ ε k := by
    have hev := htrans.eventually (gt_mem_nhds (hε k))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hev
    let δ := min (r / 2) (ε k)
    have hδ : 0 < δ := lt_min (by positivity) (hε k)
    obtain ⟨K, hK, hKs⟩ := sp_small_kernel δ hδ
    refine ⟨δ, K, hδ, min_le_right _ _, hK, ?_⟩
    apply sp_smear_error hK hKs hn.meas hn.nn hn.int hK0 hβ0 (hε k)
    · filter_upwards [hnb] with x hx
      exact (le_abs_self _).trans hx
    · intro y hy
      have hyr : dist y 0 < r :=
        hy.trans_lt ((min_le_left _ _).trans_lt (by linarith))
      exact le_of_lt (hr' (Metric.mem_ball.mpr hyr))
  choose δ K hδ hδε hk herr using hex
  let p (k : ℕ) := sp_smear (K k) n0
  let dp (k : ℕ) (x : SpacePoint) : Vec3 :=
    WithLp.toLp 2 (fun i => sp_smear (K k) (B i) x)
  let e (k : ℕ) := energy3D (K k)
  let A := K0 * Real.exp β0
  have hA : 0 < A := by unfold A; positivity
  have hb : 0 < β0 / 2 := by positivity
  have hpc (k : ℕ) : Continuous (p k) := sp_smear_cont (hk k) hn.int
  have hdpc (k : ℕ) : Continuous (dp k) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact sp_smear_cont (hk k) (hdi i)
  have hpb (k : ℕ) (x : SpacePoint) :
      |p k x| ≤ A * Real.exp (-(β0 / 2) * ‖x.2‖ ^ 2) :=
    sp_smear_gauss (hk k) ((hδε k).trans (hε1 k)) hK0 hβ0 hn.int hnb x
  have hdpb (k : ℕ) (x : SpacePoint) :
      ‖dp k x‖ ≤ 3 * (A * Real.exp (-(β0 / 2) * ‖x.2‖ ^ 2)) := by
    apply norm_of_coordinates (by positivity)
    intro i
    exact sp_smear_gauss (hk k) ((hδε k).trans (hε1 k)) hK0 hβ0 (hdi i) (hdb i) x
  have he0 (k : ℕ) : 0 ≤ e k :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) ((hk k).nn x)
  have helim : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero he0 _ hεlim
    intro k
    have hδ1 := (hδε k).trans (hε1 k)
    exact (hk k).energy_le.trans
      ((show δ k ^ 2 ≤ δ k by nlinarith [hδ k]).trans (hδε k))
  have hpm (k : ℕ) : SMom (p k) u (‖u‖ ^ 2 + 3 * temp + e k) :=
    sp_smear_moments (hk k) hn
      (sp_energy_integrable_gauss hA.le hb (hpc k).measurable
        (ae_of_all _ (hpb k)))
  refine ⟨4 * A, β0 / 2, p, dp, e, by positivity, hb, helim, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [abs_of_nonneg (hn.nn _)] using hwi
    · intro k
      have h := sp_weight_int (hpc k).measurable hA.le hb (ae_of_all _ (hpb k))
      simpa only [abs_of_nonneg ((hpm k).nn _)] using h
    · apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ hεlim
      intro k
      have heq (x : SpacePoint) :
          |ang x.2 ^ 2 * p k x - ang x.2 ^ 2 * n0 x| =
            ang x.2 ^ 2 * |p k x - n0 x| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ang x.2))]
      simp_rw [heq]
      exact herr k
  · intro k
    refine ⟨he0 k, hpm k, hpc k, hdpc k, ?_, ?_⟩
    · intro x v i
      have h := sp_smear_derivative (dp := dn0) (hk k) i hn.meas (hdm i) hn.int (hdi i) hK0.le
        (hrough _ hnb) (hrough _ (hdb i)) hderiv (x, v)
      have he (r : ℝ) : (axis i r, (0 : Vec3)) + (x, v) =
          (Function.update x i (x i + (r : Torus1)), v) := by
        rw [add_comm]
        simp only [Prod.mk_add_mk, add_zero, axis_update]
      simp_rw [he] at h
      exact h
    · intro x
      have h := (le_abs_self _).trans (hpb k x)
      linarith only [h, hdpb k x]

end BoltzmannRelaxation.PartII
