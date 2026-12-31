-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FluxReach
public import BoltzmannRelaxation.Proofs.DefectRise
import all BoltzmannRelaxation.Proofs.DefectRise

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- First choose a moment bound from the comparison profile and its defect.
Only the required accuracy depends on the assumed bound P for the exact solution. -/
lemma defect_flux (hZ5 : ZhuCarlemanZ5) {p A B T : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P : ℝ, 0 ≤ P → ∃ D : ℝ, 0 < D ∧
      ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        IsMild3DSolOn p S h → ApproxOn p S B k N → h 0 = k 0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) →
        (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (k t) ≤ ENNReal.ofReal A) →
        (∀ t ∈ Icc (0 : ℝ) S,
          (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤ D) →
        ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal M := by
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  obtain ⟨K', hK', hflux'⟩ := flux_constant (p := p - 1) (by linarith)
  let a : Torus3 × Vec3 → ℝ := fun z => B * T * ang z.2 ^ (1-p)
  have hma : Measurable a := measurable_const.mul
    ((c_ang_meas.comp measurable_snd).pow_const _)
  have hna (z) : 0 ≤ a z :=
    mul_nonneg (mul_nonneg hB hT.le) (Real.rpow_nonneg (ang_pos _).le _)
  have hfa : fluxNorm3D a ≤ ENNReal.ofReal (K' * (B * T)) := by
    apply hflux' _ (mul_nonneg hB hT.le)
    apply c_bound_of_ae
    filter_upwards with z
    rw [abs_of_nonneg (hna z)]
    unfold a
    rw [mul_left_comm, ← Real.rpow_add (ang_pos _), show p - 1 + (1 - p) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine ⟨K * A + (K' * (B * T) + 2), by positivity, ?_⟩
  intro P hP
  let W := P + A
  have hW : 0 ≤ W := add_nonneg hP hA
  obtain ⟨δ, hδ, havg⟩ := c_spatial_average hp hW hT zero_lt_one
  obtain ⟨L, hL, hline⟩ := defect_lines hZ5 hB hp hW hT hδ
  obtain ⟨C, hC, hspace⟩ := havg L hL
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro S hS hST h k N hh hk heq hb hc herr t ht
  let d := fun s z => h s z - k s z
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hdb (s) (hs : s ∈ Icc (0 : ℝ) S) :
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal W :=
    c_sub_bound hP hA (hb s hs) (hc s hs)
  have hline' := hline S hS hST h k N hh hk heq
    (fun s hs => ⟨(hb s hs).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hA)),
      (hc s hs).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hP))⟩)
    (K * W) (mul_nonneg hK.le hW) (fun s hs => hflux _ hW _ (hdb s hs)) t ht
  let g := fun z => max (|d t z| - a z) 0
  have hng (z) : 0 ≤ g z := le_max_right _ _
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) S := Icc_subset_Icc le_rfl ht.2
  have hfg : fluxNorm3D g ≤ ENNReal.ofReal 2 := by
    have h := hspace t C⁻¹ ht.1 (ht.2.trans hST) (inv_pos.mpr hC).le d hd
      (fun s hs => hdb s (hsub hs)) (fun s hs => herr s (hsub hs)) g
    rw [mul_inv_cancel₀ hC.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
    apply h
    · filter_upwards with z
      rw [abs_of_nonneg (hng z)]
      exact max_le (sub_le_self _ (hna z)) (abs_nonneg _)
    · filter_upwards [hline'] with z hz
      rw [abs_of_nonneg (hng z)]
      have htr : 0 ≤ cTravel d t z := integral_nonneg fun _ => ENNReal.toReal_nonneg
      change |d t z| ≤ a z + δ + L * cTravel d t z at hz
      exact max_le (by linarith only [hz]) (add_nonneg hδ.le (mul_nonneg hL.le htr))
  have hfd : fluxNorm3D (d t) ≤ fluxNorm3D a + fluxNorm3D g := by
    apply c_flux_dom hma
    filter_upwards with z
    rw [abs_of_nonneg (hna z), abs_of_nonneg (hng z)]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have hfh : fluxNorm3D (h t) ≤ fluxNorm3D (k t) + fluxNorm3D (d t) := by
    apply c_flux_dom (c_slice_meas hk.meas t)
    filter_upwards with z
    have he : k t z + d t z = h t z := by unfold d; ring
    exact he ▸ (abs_add_le (k t z) (d t z))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hfh.trans (add_le_add (hflux _ hA _ (hc t ht)) (hfd.trans (add_le_add hfa hfg)))

end BoltzmannRelaxation.PartII
