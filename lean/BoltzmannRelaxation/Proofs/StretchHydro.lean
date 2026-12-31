-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchNearBase
public import BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.PartB_Linear

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_lin_torus_shift_const
    {s : ℝ} (hs : s ≠ 0) {f f0 : Torus3 → ℝ}
    (hf : Integrable f) (hf0 : Integrable f0)
    (heq : ∀ᵐ z : NearPhase ∂volume, f (v_shift3D s z).1 = f0 z.1) :
    ∀ᵐ x : Torus3 ∂volume, f0 x = ∫ y : Torus3, f y := by
  have hne (i) : multiplier i ≠ 0 := (zero_lt_one.trans_le (multiplier_ge i)).ne'
  let e : Vec3 ≃ₗ[ℝ] Vec3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i => v i / multiplier i)
      invFun := fun v => WithLp.toLp 2 (fun i => multiplier i * v i)
      map_add' := by
        intro x y
        ext i
        exact add_div _ _ _
      map_smul' := by
        intro r x
        ext i
        change r * x i / multiplier i = r * (x i / multiplier i)
        ring
      left_inv := fun v => by ext i; exact mul_div_cancel₀ (v i) (hne i)
      right_inv := fun v => by ext i; exact mul_div_cancel_left₀ (v i) (hne i) }
  have hmp := Measure.LinearMap.quasiMeasurePreserving (volume : Measure Vec3)
    (e : Vec3 →ₗ[ℝ] Vec3) e.isUnit_det'.ne_zero
  have hm := (MeasurePreserving.id (volume : Measure Torus3)).quasiMeasurePreserving.prodMap hmp
  apply lin_torus_shift_const hs hf hf0
  filter_upwards [hm.ae heq] with z hz
  have h : (shift3D s z).1 = (v_shift3D s (z.1,e z.2)).1 := by
    funext i
    have he : (e z.2) i = z.2 i / multiplier i := rfl
    simp only [shift3D,v_shift3D,he,mul_div_cancel₀ _ (hne i)]
  rw [h]
  exact hz

private lemma v_lin_hydro_transport_zero
    {m0 temp s : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) (hs : s ≠ 0)
    {c c0 : Fin 5 → Torus3 → ℝ}
    (hc : ∀ i, Integrable (c i)) (hc0 : ∀ i, Integrable (c0 i))
    (hmean : ∀ i, (∫ x : Torus3, c0 i x) = 0)
    (heq : ∀ᵐ z : NearPhase ∂volume,
      (∑ i : Fin 5, c i (v_shift3D s z).1 * linBasis m0 temp u i z.2) =
      (∑ i : Fin 5, c0 i z.1 * linBasis m0 temp u i z.2)) :
    ∀ i : Fin 5, ∀ᵐ x : Torus3 ∂volume, c0 i x = 0 := by
  obtain ⟨_, _, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  let M := maxwellian m0 u temp
  let α : Fin 5 → ℝ := fun i =>
    (Real.sqrt (∫ w : Vec3, linRawBasis u temp i w ^ 2 * M w))⁻¹
  have hα_ne (i : Fin 5) : α i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne'
  have hshift_vel (w : Vec3) :
      MeasurePreserving (fun z : NearPhase => (z.1, z.2 + w)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume w)
  -- Translate one velocity coordinate by a multiple of its own period.
  have hshift_inv (j : Fin 3) (k : ℤ) (z : NearPhase) :
      (v_shift3D s (z.1, z.2 + ((k : ℝ) / (s * multiplier j)) • stdBasis j)).1 = (v_shift3D s z).1 := by
    have hstd_app (l : Fin 3) : stdBasis j l = if l = j then 1 else 0 := by
      unfold stdBasis EuclideanSpace.single; simp [PiLp.toLp_apply, Pi.single_apply]
    funext i
    dsimp only [v_shift3D]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [PiLp.add_apply, PiLp.smul_apply, hstd_app, ↓reduceIte, smul_eq_mul, mul_one]
      have hmi := (zero_lt_one.trans_le (multiplier_ge i)).ne'
      have h1 : s * (multiplier i * (z.2 i + (k : ℝ) / (s * multiplier i))) =
          s * (multiplier i * z.2 i) + (k : ℝ) := by field_simp [hs,hmi]
      rw [h1, QuotientAddGroup.mk_add]
      have hk0 : ((k : ℝ) : Torus1) = 0 :=
        (QuotientAddGroup.eq_zero_iff (k : ℝ)).mpr ⟨k, by simp⟩
      rw [hk0, add_zero]
    · simp only [PiLp.add_apply, PiLp.smul_apply, hstd_app, hij, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  -- Evaluate at `k = 0, 1, 2` for each axis `j : Fin 3`
  have haxis (j : Fin 3) :
      ∀ᵐ z : NearPhase ∂volume,
        c 4 (v_shift3D s z).1 = c0 4 z.1 ∧
        c ⟨j.1 + 1, by omega⟩ (v_shift3D s z).1 = c0 ⟨j.1 + 1, by omega⟩ z.1 := by
    have h0 := heq
    have h1 := (hshift_vel ((1 / (s * multiplier j)) • stdBasis j)).quasiMeasurePreserving.ae heq
    have h2 := (hshift_vel ((2 / (s * multiplier j)) • stdBasis j)).quasiMeasurePreserving.ae heq
    filter_upwards [h0, h1, h2] with z hz0 hz1 hz2
    have hinv1 := hshift_inv j 1 z
    have hinv2 := hshift_inv j 2 z
    simp only [Int.cast_one, Int.cast_ofNat] at hinv1 hinv2
    rw [hinv1] at hz1
    rw [hinv2] at hz2
    let d : Fin 5 → ℝ := fun i => c i (v_shift3D s z).1 - c0 i z.1
    have hP (k : ℝ) (hk : (∑ i : Fin 5, c i (v_shift3D s z).1 * linBasis m0 temp u i (z.2 + (k / (s * multiplier j)) • stdBasis j)) =
        (∑ i : Fin 5, c0 i z.1 * linBasis m0 temp u i (z.2 + (k / (s * multiplier j)) • stdBasis j))) :
        ∑ i : Fin 5, d i * (α i * linRawBasis u temp i (z.2 + (k / (s * multiplier j)) • stdBasis j)) = 0 := by
      have hsub : ∑ i : Fin 5, (c i (v_shift3D s z).1 - c0 i z.1) *
          linBasis m0 temp u i (z.2 + (k / (s * multiplier j)) • stdBasis j) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hk, sub_self]
      simpa only [d, linBasis, α, M] using hsub
    have hP0 := hP 0 (by simpa only [zero_div, zero_smul, add_zero] using hz0)
    have hP1 := hP 1 hz1
    have hP2 := hP 2 hz2
    have hnorm (k : ℝ) : ‖z.2 + (k / (s * multiplier j)) • stdBasis j - u‖ ^ 2 =
        ‖z.2 - u‖ ^ 2 + 2 * (k / (s * multiplier j)) * (z.2 j - u j) + (k / (s * multiplier j)) ^ 2 := by
      have hre : z.2 + (k / (s * multiplier j)) • stdBasis j - u = (z.2 - u) + (k / (s * multiplier j)) • stdBasis j := by abel
      rw [hre, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hstd_norm : ‖stdBasis j‖ = 1 := by
        have hsq : ‖stdBasis j‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have hstd_app (a b : Fin 3) : (stdBasis a) b = if b = a then 1 else 0 := by
            unfold stdBasis EuclideanSpace.single; simp
          match j with
          | ⟨0, _⟩ => simp [hstd_app]
          | ⟨1, _⟩ => simp [hstd_app]
          | ⟨2, _⟩ => simp [hstd_app]
        nlinarith [norm_nonneg (stdBasis j)]
      have hstd_in : inner ℝ (z.2 - u) (stdBasis j) = z.2 j - u j := by
        unfold stdBasis; simp [EuclideanSpace.inner_single_right]
      rw [hstd_norm, hstd_in]; ring
    have heval (k : ℝ) :
        ∑ i : Fin 5, d i * (α i * linRawBasis u temp i (z.2 + (k / (s * multiplier j)) • stdBasis j)) =
        (d 0 * α 0 + d 1 * α 1 * (z.2 0 - u 0) + d 2 * α 2 * (z.2 1 - u 1) +
          d 3 * α 3 * (z.2 2 - u 2) + d 4 * α 4 * (‖z.2 - u‖ ^ 2 - 3 * temp)) +
        (k / (s * multiplier j)) * (d ⟨j.1 + 1, by omega⟩ * α ⟨j.1 + 1, by omega⟩ + 2 * d 4 * α 4 * (z.2 j - u j)) +
        (k / (s * multiplier j)) ^ 2 * (d 4 * α 4) := by
      rw [Fin.sum_univ_five]
      dsimp only [linRawBasis]
      rw [hnorm k]
      have hstd_app (a b : Fin 3) : (stdBasis a) b = if b = a then 1 else 0 := by
        unfold stdBasis EuclideanSpace.single; simp
      match j with
      | ⟨0, _⟩ => simp [PiLp.add_apply, PiLp.smul_apply, hstd_app]; ring
      | ⟨1, _⟩ => simp [PiLp.add_apply, PiLp.smul_apply, hstd_app]; ring
      | ⟨2, _⟩ => simp [PiLp.add_apply, PiLp.smul_apply, hstd_app]; ring
    rw [heval 0] at hP0
    rw [heval 1] at hP1
    rw [heval 2] at hP2
    have h2s : (2 : ℝ) / (s * multiplier j) = 2 * (1 / (s * multiplier j)) := by ring
    rw [h2s] at hP2
    have hdiff2 : 2 * (1 / (s * multiplier j)) ^ 2 * (d 4 * α 4) = 0 := by
      have h0' : d 0 * α 0 + d 1 * α 1 * (z.2 0 - u 0) + d 2 * α 2 * (z.2 1 - u 1) +
          d 3 * α 3 * (z.2 2 - u 2) + d 4 * α 4 * (‖z.2 - u‖ ^ 2 - 3 * temp) = 0 := by
        simpa only [zero_div, zero_mul, zero_pow two_ne_zero, add_zero] using hP0
      linear_combination hP2 - 2 * hP1 + h0'
    have hd4 : d 4 = 0 := by
      have hne : 2 * (1 / (s * multiplier j)) ^ 2 * α 4 ≠ 0 := by
        have h1 : (1 / (s * multiplier j)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero one_ne_zero (mul_ne_zero hs (zero_lt_one.trans_le (multiplier_ge j)).ne'))
        exact mul_ne_zero (mul_ne_zero two_ne_zero h1) (hα_ne 4)
      have h1 : (2 * (1 / (s * multiplier j)) ^ 2 * α 4) * d 4 = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hdiff1 : (1 / (s * multiplier j)) * (d ⟨j.1 + 1, by omega⟩ * α ⟨j.1 + 1, by omega⟩) = 0 := by
      have h0' : d 0 * α 0 + d 1 * α 1 * (z.2 0 - u 0) + d 2 * α 2 * (z.2 1 - u 1) +
          d 3 * α 3 * (z.2 2 - u 2) + d 4 * α 4 * (‖z.2 - u‖ ^ 2 - 3 * temp) = 0 := by
        simpa only [zero_div, zero_mul, zero_pow two_ne_zero, add_zero] using hP0
      rw [hd4] at h0' hP1
      linear_combination hP1 - h0'
    have hdj : d ⟨j.1 + 1, by omega⟩ = 0 := by
      have hne : (1 / (s * multiplier j)) * α ⟨j.1 + 1, by omega⟩ ≠ 0 :=
        mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero hs (zero_lt_one.trans_le (multiplier_ge j)).ne')) (hα_ne ⟨j.1 + 1, by omega⟩)
      have h1 : ((1 / (s * multiplier j)) * α ⟨j.1 + 1, by omega⟩) * d ⟨j.1 + 1, by omega⟩ = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hne
    exact ⟨sub_eq_zero.mp hd4, sub_eq_zero.mp hdj⟩
  have hshift_all : ∀ i : Fin 5, ∀ᵐ z : NearPhase ∂volume, c i (v_shift3D s z).1 = c0 i z.1 := by
    intro i
    fin_cases i
    · filter_upwards [heq, haxis 0, haxis 1, haxis 2] with z hz h0 h1 h2
      have hsub : ∑ k : Fin 5, (c k (v_shift3D s z).1 - c0 k z.1) * linBasis m0 temp u k z.2 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hz, sub_self]
      rw [Fin.sum_univ_five] at hsub
      have he4 : c 4 (v_shift3D s z).1 - c0 4 z.1 = 0 := sub_eq_zero.mpr h0.1
      have he1 : c 1 (v_shift3D s z).1 - c0 1 z.1 = 0 := sub_eq_zero.mpr h0.2
      have he2 : c 2 (v_shift3D s z).1 - c0 2 z.1 = 0 := sub_eq_zero.mpr h1.2
      have he3 : c 3 (v_shift3D s z).1 - c0 3 z.1 = 0 := sub_eq_zero.mpr h2.2
      rw [he1, he2, he3, he4] at hsub
      simp only [zero_mul, add_zero] at hsub
      have hb0 : linBasis m0 temp u 0 z.2 = α 0 := by simp [linBasis, linRawBasis, α, M]
      rw [hb0] at hsub
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (hα_ne 0))
    · exact (haxis 0).mono fun z h => h.2
    · exact (haxis 1).mono fun z h => h.2
    · exact (haxis 2).mono fun z h => h.2
    · exact (haxis 0).mono fun z h => h.1
  intro i
  have hconst := v_lin_torus_shift_const hs (hc i) (hc0 i) (hshift_all i)
  have hint_c : (∫ y : Torus3, c i y) = 0 := by
    have h1 : (∫ x : Torus3, c0 i x) = ∫ _x : Torus3, (∫ y : Torus3, c i y) :=
      integral_congr_ae hconst
    simp only [hmean i, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  filter_upwards [hconst] with x hx
  rw [hx, hint_c]

end BoltzmannRelaxation.PartII
