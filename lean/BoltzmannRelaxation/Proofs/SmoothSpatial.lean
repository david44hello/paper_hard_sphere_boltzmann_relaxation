-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.SpatialRegular
import all BoltzmannRelaxation.Proofs.SpatialRegular
import all BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma axis_update (x : Torus3) (i : Fin 3) (r : ℝ) :
    x + axis i r = Function.update x i (x i + (r : Torus1)) := by
  funext j
  by_cases h : j = i <;> simp [axis, h]

/-- Smooth spatial data and a global Gaussian bound give a continuous representative
with all three spatial derivatives in the particle-system normalization. -/
theorem smooth_spatial (hZ4 : ZhuGainLossZ4)
    (α K0 β0 K β : ℝ)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0) (hK : 0 < K) (hβ : 0 < β)
    (n0 : Torus3 × Vec3 → ℝ) (dn0 : Torus3 × Vec3 → Vec3)
    (hn0_cont : Continuous n0) (hdn0_cont : Continuous dn0)
    (hderiv0 : HasSpatialGrad3D n0 dn0)
    (hbd0 : ∀ xv, ‖dn0 xv‖ ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2))
    (f : ℝ → Torus3 × Vec3 → ℝ)
    (hsol : IsMild3DSol 12 f)
    (hf0 : f 0 = fun xv => Real.pi * α * n0 xv)
    (hgauss : ∀ t ≥ 0, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      f t xv ≤ (Real.pi * α * K) * Real.exp (-β * ‖xv.2‖ ^ 2)) :
    ∃ n : ℝ → Torus3 × Vec3 → ℝ,
      IsSmoothDHMSol α n ∧
      n 0 = n0 ∧
      (∀ t ≥ 0, ∀ xv, n t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2)) ∧
      (∀ t ≥ 0, n t =ᵐ[volume] fun xv => (Real.pi * α)⁻¹ * (f t) xv) := by

  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  let D : Fin 3 → Torus3 × Vec3 → ℝ := fun i z => a * dn0 z i
  have hder (i : Fin 3) (x : Torus3) (v : Vec3) :
      HasDerivAt (fun r : ℝ => f 0 (x + axis i r, v)) (D i (x, v)) 0 := by
    simp_rw [hf0, axis_update]
    exact (hderiv0 x v i).const_mul a
  have hD (i : Fin 3) (z : Torus3 × Vec3) :
      |D i z| ≤ a * K0 * Real.exp (-β0 * ‖z.2‖ ^ 2) := by
    unfold D
    rw [abs_mul, abs_of_pos ha, mul_assoc a K0]
    exact mul_le_mul_of_nonneg_left
      ((show |dn0 z i| ≤ ‖dn0 z‖ from by
        simpa using PiLp.norm_apply_le (dn0 z) i).trans (hbd0 z)) ha.le
  have hfc : Continuous (f 0) := by rw [hf0]; exact continuous_const.mul hn0_cont
  have hDc (i : Fin 3) : Continuous (D i) :=
    continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hdn0_cont)
  choose G dG hc hdc hdiff hzero hb heq hevol using fun i : Fin 3 =>
    regular_axis i hZ4 (a * K) β (a * K0) β0 (by positivity) hβ
      (by positivity) hβ0 f hsol (D i) hfc (hDc i) (hder i) (hD i) hgauss
  let g := G 0
  have hg := hc 0
  have hg0 := hzero 0
  have hgb := hb 0
  have hgf := heq 0
  have hchar := hevol 0
  have hsame (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) : g t = G i t := by
    exact d_continuous_eq (hg.comp (continuous_const.prodMk continuous_id))
      ((hc i).comp (continuous_const.prodMk continuous_id))
      ((hgf t ht).trans (heq i t ht).symm)
  let n : ℝ → SpacePoint → ℝ := fun t xv => a⁻¹ * g t xv
  let dn : ℝ → SpacePoint → Vec3 :=
    fun t xv => WithLp.toLp 2 (fun i => a⁻¹ * dG i t xv)
  have hn : Continuous (Function.uncurry n) := continuous_const.mul hg
  have hdn : Continuous (Function.uncurry dn) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact continuous_const.mul (hdc i)
  have hgrad : ∀ t ≥ 0, HasSpatialGrad3D (n t) (dn t) := by
    intro t ht x v i
    have hd := hdiff i t ht x v
    simp_rw [← hsame i t ht, axis_update] at hd
    exact hd.const_mul a⁻¹
  have hn0 : n 0 = n0 := by
    funext xv
    change a⁻¹ * g 0 xv = n0 xv
    unfold g
    rw [hg0, hf0]
    exact inv_mul_cancel_left₀ ha.ne' _
  have hnonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ n t xv := by
    intro t ht xv
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hgb t ht xv).1
  have hbound : ∀ t ≥ 0, ∀ xv, n t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
    intro t ht xv
    have h := (hgb t ht xv).2
    change a⁻¹ * g t xv ≤ _
    rw [inv_mul_le_iff₀ ha]
    simpa only [a, mul_assoc] using h
  refine ⟨n, ⟨hn, ⟨dn, hdn, hgrad⟩, hnonneg, ?_⟩, hn0, hbound, ?_⟩
  · intro xv t ht
    let y : Torus3 × Vec3 := xv
    obtain ⟨hi, he⟩ := hchar y t ht
    have eq (s : ℝ) (hs : 0 ≤ s) :
        α * QDHM (fun w => n s ((shift3D s xv).1, w)) xv.2 =
          a⁻¹ * Q (fun w => g s ((shift3D s y).1, w)) y.2 := by
      have hgm : Measurable (fun w : Vec3 => n s ((shift3D s xv).1, w)) :=
        (hn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
      rw [d_QDHM_eq_pi_mul_Q hK hβ _ hgm (fun w => hnonneg s hs _) (fun w => hbound s hs _)]
      have h1 : α * (Real.pi * Q (fun w => n s ((shift3D s xv).1, w)) xv.2) =
          a * Q (fun w => a⁻¹ * g s ((shift3D s y).1, w)) y.2 := by
        change α * (Real.pi * Q (fun w => a⁻¹ * g s ((shift3D s y).1, w)) y.2) = _
        unfold a; ring
      rw [h1, d_Q_scale, mul_inv_cancel_left₀ ha.ne']
    have heq_on : Set.EqOn
        (fun s => α * QDHM (fun w => n s ((shift3D s xv).1, w)) xv.2)
        (fun s => a⁻¹ * Q (fun w => g s ((shift3D s y).1, w)) y.2) (uIoc 0 t) := by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact eq s hs.1.le
    refine ⟨(hi.const_mul a⁻¹).congr (fun s hs => (heq_on hs).symm), ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => heq_on hs)]
    change a⁻¹ * g t (shift3D t y) = a⁻¹ * g 0 y + _
    unfold g
    rw [he, mul_add, intervalIntegral.integral_const_mul]
  · intro t ht
    filter_upwards [hgf t ht] with xv hx
    exact congrArg (fun r : ℝ => a⁻¹ * r) hx


end BoltzmannRelaxation.PartII
