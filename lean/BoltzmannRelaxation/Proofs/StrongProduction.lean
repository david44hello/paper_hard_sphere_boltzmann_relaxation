-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- An initial error small in weighted L¹ and in the flux of every free translate gives small flux for a bounded pair. -/
lemma strong_production (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {P T ε : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h k : ℝ → Torus3 × Vec3 → ℝ,
        IsMild3DSolOn 14 S h → IsMild3DSolOn 14 S k →
        (∀ s ∈ Icc (0 : ℝ) S,
          weightedSupENN3D 14 (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D 14 (k s) ≤ ENNReal.ofReal P) →
        (∫ z, ang z.2 ^ 2 * |h 0 z - k 0 z|) ≤ δ →
        (∀ t ≥ 0, fluxNorm3D (fun z => h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)) ≤
          ENNReal.ofReal δ) →
        ∀ s ∈ Icc (0 : ℝ) S, fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal ε := by
  have hp : (6 : ℝ) < 14 := by norm_num
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨Cq, hCq, hs⟩ := @lem_L1stab hZ4 (14 : ℝ) (by norm_num)
  obtain ⟨C, hC, hprod⟩ :=
    c_averaged_production hZ4 hZ5 hp hP hT (ε / 2) hhalf
  let E := Real.exp (Cq * P * T)
  have hE : 0 < E := Real.exp_pos _
  have hden : 0 < 1 + C * E := by positivity
  let δ := (ε / 2) / (1 + C * E)
  have hδ : 0 < δ := div_pos hhalf hden
  have hD : 0 ≤ E * δ := mul_nonneg hE.le hδ.le
  have hsmall : δ + (ε / 2 + C * (E * δ)) ≤ ε := by
    have hmul : δ * (1 + C * E) = ε / 2 :=
      div_mul_cancel₀ (ε / 2) hden.ne'
    apply le_of_eq
    calc
      δ + (ε / 2 + C * (E * δ)) = ε / 2 + δ * (1 + C * E) := by ring
      _ = ε := by rw [hmul]; ring
  refine ⟨δ, hδ, ?_⟩
  intro S hS hST h k hh hk hb hinit hfree
  have hzero : cError (h 0) (k 0) ≤ δ := hinit
  have herr : ∀ t ∈ Icc (0 : ℝ) S, cError (h t) (k t) ≤ E * δ := by
    intro t ht
    have hstab := hs S P hS.le hP h k hh.meas hk.meas
      (fun s hs' z => ⟨hh.nonneg s hs' z, hk.nonneg s hs' z⟩) hb
      (by
        filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
        exact fun s hs' => ⟨(hz s hs').2, (hz' s hs').2⟩) t ht
    have htime : Real.exp (Cq * P * t) ≤ E :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ht.2.trans hST) (mul_nonneg hCq.le hP))
    calc
      cError (h t) (k t) ≤
          Real.exp (Cq * P * t) * cError (h 0) (k 0) := hstab
      _ ≤ Real.exp (Cq * P * t) * δ :=
        mul_le_mul_of_nonneg_left hzero (Real.exp_pos _).le
      _ ≤ E * δ := mul_le_mul_of_nonneg_right htime hδ.le
  intro t ht
  let a := fun z : Torus3 × Vec3 =>
    h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)
  have hma : Measurable a :=
    ((c_slice_meas hh.meas 0).sub (c_slice_meas hk.meas 0)).comp
      (c_shift_mp (-t)).measurable
  have ha : fluxNorm3D a ≤ ENNReal.ofReal δ := hfree t ht.1
  have hd : ∀ᵐ z : Torus3 × Vec3 ∂volume,
      |h t z - k t z| ≤ |a z| + |cGenerated h k t z| :=
    c_generated_bound hh hk ht
  have hgf := (hprod S (E * δ) hS hST hD h k hh hk hb herr t ht).1
  refine (c_flux_dom (d := fun z => h t z - k t z)
    (b := cGenerated h k t) hma hd).trans ?_
  refine (add_le_add ha hgf).trans ?_
  rw [← ENNReal.ofReal_add hδ.le
    (add_nonneg hhalf.le (mul_nonneg hC.le hD))]
  exact ENNReal.ofReal_le_ofReal hsmall

end BoltzmannRelaxation.PartII
