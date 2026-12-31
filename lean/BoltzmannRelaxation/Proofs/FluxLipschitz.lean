-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma torus_closest_lift (a b : Torus1) :
    ∃ r : ℝ, a + (r : Torus1) = b ∧ |r| = dist a b := by
  have hint (n : ℤ) : ((n : ℝ) : Torus1) = 0 := by
    change ((n : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨n, by simp [zsmul_eq_mul]⟩
  have hlift (z : Torus1) :
      ∃ r : ℝ, (r : Torus1) = z ∧ |r| = ‖z‖ := by
    refine Quotient.inductionOn z ?_
    intro u
    change ∃ r : ℝ, (r : Torus1) = (u : Torus1) ∧ |r| = ‖(u : Torus1)‖
    refine ⟨u - (round u : ℝ), ?_, ?_⟩
    · change (u : Torus1) - ((round u : ℝ) : Torus1) = (u : Torus1)
      rw [hint, sub_zero]
    · simp [AddCircle.norm_eq, zsmul_eq_mul]
  obtain ⟨r, hr, hn⟩ := hlift (b - a)
  refine ⟨r, ?_, ?_⟩
  · rw [hr, add_comm, sub_add_cancel]
  · rw [hn, ← dist_eq_norm_sub, dist_comm]

private lemma torus_coordinate_lipschitz
    {F : Torus3 × Vec3 → ℝ} {DF : Torus3 × Vec3 → Vec3}
    (hd : HasSpatialGrad3D F DF) {v : Vec3} {B : ℝ}
    (hb : ∀ x : Torus3, ‖DF (x, v)‖ ≤ B)
    (x : Torus3) (i : Fin 3) (a : Torus1) :
    |F (x, v) - F (Function.update x i a, v)| ≤ B * dist (x i) a := by
  obtain ⟨r, hr, hn⟩ := torus_closest_lift (x i) a
  let X : ℝ → Torus3 := fun t => Function.update x i (x i + (t : Torus1))
  let f : ℝ → ℝ := fun t => F (X t, v)
  have hcoe (s t : ℝ) :
      ((s + t : ℝ) : Torus1) = (s : Torus1) + (t : Torus1) := by
    rfl
  have hshift (t s : ℝ) :
      X (s + t) = Function.update (X t) i (X t i + (s : Torus1)) := by
    rw [add_comm s t]
    funext j
    by_cases hj : j = i
    · subst j
      simp [X, hcoe, add_assoc]
    · simp [X, hj]
  have hderiv (t : ℝ) : HasDerivAt f (DF (X t, v) i) t := by
    let g : ℝ → ℝ := fun s => s - t
    have h : HasDerivAt (fun s : ℝ => f (s + t)) (DF (X t, v) i) (g t) := by
      simp only [g, sub_self]
      simpa only [f, hshift] using hd (X t) v i
    have ht : HasDerivAt g 1 t :=
      (hasDerivAt_id' t).sub_const t
    simpa [Function.comp_def, g] using h.comp t ht
  have hbound (t : ℝ) : ‖deriv f t‖ ≤ B := by
    rw [(hderiv t).deriv]
    refine le_trans ?_ (hb (X t))
    apply PiLp.norm_apply_le
  have hm : ‖f 0 - f r‖ ≤ B * ‖(0 : ℝ) - r‖ := by
    refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := f) ?_ ?_ (mem_univ _) (mem_univ _)
    · intro t _
      exact (hderiv t).differentiableAt
    · intro t _
      exact hbound t
  have hzero : X 0 = x := by
    change Function.update x i (x i + 0) = x
    simp
  have hend : X r = Function.update x i a := by
    unfold X
    rw [hr]
  simpa only [f, hzero, hend, Real.norm_eq_abs, zero_sub, abs_neg, hn] using hm

/-- Bounds on the three partial derivatives give a Lipschitz bound in the sup metric on the torus. -/
lemma torus_lipschitz {F : Torus3 × Vec3 → ℝ} {DF : Torus3 × Vec3 → Vec3}
    (hd : HasSpatialGrad3D F DF) {v : Vec3} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : Torus3, ‖DF (x, v)‖ ≤ B) (x y : Torus3) :
    |F (x, v) - F (y, v)| ≤ 3 * B * dist x y := by
  let x₁ : Torus3 := Function.update x 0 (y 0)
  let x₂ : Torus3 := Function.update x₁ 1 (y 1)
  have hend : Function.update x₂ 2 (y 2) = y := by
    funext i
    fin_cases i <;> simp [x₂, x₁, Function.update]
  have step (z : Torus3) (i : Fin 3) (hi : z i = x i) :
      |F (z, v) - F (Function.update z i (y i), v)| ≤ B * dist x y := by
    refine (torus_coordinate_lipschitz hd hb z i (y i)).trans ?_
    rw [hi]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) hB
  have h₀ : |F (x, v) - F (x₁, v)| ≤ B * dist x y :=
    step x 0 rfl
  have h₁ : |F (x₁, v) - F (x₂, v)| ≤ B * dist x y :=
    step x₁ 1 (by simp [x₁, Function.update])
  have h₂ : |F (x₂, v) - F (y, v)| ≤ B * dist x y := by
    have h := step x₂ 2 (by simp [x₂, x₁, Function.update])
    rw [hend] at h
    exact h
  calc
    |F (x, v) - F (y, v)|
        ≤ |F (x, v) - F (x₁, v)| + |F (x₁, v) - F (y, v)| :=
          abs_sub_le _ _ _
    _ ≤ B * dist x y + (B * dist x y + B * dist x y) := by
      apply add_le_add h₀
      exact (abs_sub_le _ (F (x₂, v)) _).trans (add_le_add h₁ h₂)
    _ = 3 * B * dist x y := by ring

end BoltzmannRelaxation.PartII
