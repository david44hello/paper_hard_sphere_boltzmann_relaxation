-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.FluxLimit
public import BoltzmannRelaxation.Proofs.FluxAverage
public import BoltzmannRelaxation.Proofs.FluxLipschitz
public import BoltzmannRelaxation.Proofs.SpatialMollify
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private noncomputable def kin (h : SpacePoint → ℝ) (z : SpacePoint) := ang z.2 ^ 2 * h z

private lemma kin_abs (g h : SpacePoint → ℝ) :
    (fun z => ang z.2 ^ 2 * |g z - h z|) = (fun z => |kin g z - kin h z|) := by
  funext z
  unfold kin
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ang z.2))]

/-- The spatial derivative bound makes velocity moments of all free translates converge
uniformly in time, even if the velocity profile is discontinuous. -/
private lemma approximate_flux {A b a ε : ℝ}
    (hA : 0 < A) (hb : 0 < b) (ha : 0 < a) (he : 0 < ε)
    {p : ℕ → SpacePoint → ℝ} {dp : ℕ → SpacePoint → Vec3} {f : SpacePoint → ℝ}
    (hm : ∀ k, Measurable (p k)) (hf : Measurable f)
    (hd : ∀ k, HasSpatialGrad3D (p k) (dp k))
    (hbnd : ∀ k z, ‖dp k z‖ ≤ A * Real.exp (-b * ‖z.2‖ ^ 2))
    (hc : DConv (fun k => kin (p k)) (kin f)) :
    ∀ᶠ n in atTop,
      (∫ z, ang z.2 ^ 2 * |a * p n z - a * f z|) ≤ ε ∧
      ∀ t ≥ 0, fluxNorm3D
        (fun z => a * p n (shift3D (-t) z) - a * f (shift3D (-t) z)) ≤ ENNReal.ofReal ε := by
  let g (k : ℕ) (z : SpacePoint) := a * p k z
  let F (z : SpacePoint) := a * f z
  have hscaled : DConv (fun k => kin (g k)) (kin F) := by
    have heq : ∀ u : SpacePoint → ℝ, kin (fun x => a * u x) = fun x => a * kin u x := by
      intro u
      funext x
      unfold kin
      ring
    unfold g F
    simp_rw [heq]
    exact d_conv_scale tendsto_const_nhds hc
  have hlim : Tendsto (fun n => ∫ z, ang z.2 ^ 2 * |g n z - F z|) atTop (𝓝 0) := by
    simp_rw [kin_abs]
    exact hscaled.2.2
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_const.mul (hm n)
  refine ((hlim.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h).and ?_
  apply flux_limit he g F hgm (measurable_const.mul hf) _ hlim
  · obtain ⟨C, hC, hpoly⟩ := gaussian_weighted_bound (by norm_num : (0:ℝ) ≤ 14) hA hb
    obtain ⟨δ, hδ, hbound⟩ := flux_average (show 0 < 6 * a * C by positivity) he
    have hsmall := hscaled.2.2.eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [hsmall] with n hn
    filter_upwards [hsmall] with k hk t ht x
    let y : Vec3 → Torus3 := fun v => (shift3D (-t) (x,v)).1
    have hy : Measurable y := ((c_shift_mp (-t)).measurable.comp
      (measurable_const.prodMk measurable_id)).fst
    refine hbound (fun z => g n z - g k z) ((hgm n).sub (hgm k)) ?_ ?_ ?_ y hy
    · intro x y v
      have hxy (j : ℕ) : |g j (x,v) - g j (y,v)| ≤
          a * (3 * (C * ang v ^ (-14 : ℝ)) * dist x y) := by
        have hvc : A * Real.exp (-b * ‖v‖ ^ 2) ≤ C * ang v ^ (-14 : ℝ) := by
          rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
          exact hpoly v
        unfold g
        rw [← mul_sub, abs_mul, abs_of_pos ha]
        apply mul_le_mul_of_nonneg_left _ ha.le
        exact torus_lipschitz (hd j) (mul_nonneg hC.le (Real.rpow_nonneg (ang_pos v).le _))
          (fun z => (hbnd j (z,v)).trans hvc) x y
      rw [show g n (x,v) - g k (x,v) - (g n (y,v) - g k (y,v)) =
        (g n (x,v) - g n (y,v)) - (g k (x,v) - g k (y,v)) by ring]
      exact (abs_sub _ _).trans ((add_le_add (hxy n) (hxy k)).trans (le_of_eq (by ring)))
    · rw [kin_abs]
      exact ((hscaled.2.1 n).sub (hscaled.2.1 k)).abs
    · rw [kin_abs]
      refine (d_l1_triangle (hscaled.2.1 n) hscaled.1 (hscaled.2.1 k)).trans ?_
      simp_rw [abs_sub_comm (kin F _) (kin (g k) _)]
      exact (add_le_add (le_of_lt hn) (le_of_lt hk)).trans (le_of_eq (add_halves _))
  · intro n
    rw [kin_abs]
    exact ((hscaled.2.1 n).sub hscaled.1).abs

end BoltzmannRelaxation.PartII
