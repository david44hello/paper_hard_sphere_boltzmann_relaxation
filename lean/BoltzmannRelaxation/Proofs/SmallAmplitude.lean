-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TransversePeriods
public import BoltzmannRelaxation.Proofs.CoverDescent
import all BoltzmannRelaxation.Proofs.FiniteTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma datum_pos {p : ℝ} {g : Torus3 × Vec3 → ℝ} (hg : Datum p g) :
    0 < weightedNorm3D p g := by
  by_contra! hn
  have hz := c_ae_bound le_rfl (c_sup_le hg.finite.ne hn)
  have he : g =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hz] with z hs
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hs (Real.rpow_pos_of_pos (ang_pos _) _))
  exact hg.mass.ne' ((integral_congr_ae he).trans (integral_zero _ _))

private lemma multiplicity {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {K : ℕ} (hs : a ≤ 1 / ((K:ℝ)+1)) :
    ∃ k : ℕ, 0 < k ∧ K ≤ k ∧ 1 ≤ (k:ℝ)*a ∧ (k:ℝ)*a ≤ 2 := by
  let k := ⌈1/a⌉₊
  have h1 : 1 ≤ (k:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have h2 : (k:ℝ)*a ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/a)).le ha.le
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at h
    exact h.trans (by linarith)
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hK : (K:ℝ) ≤ k := by
    have h := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp hs
    apply le_of_mul_le_mul_right _ ha
    linarith only [h1,h,ha]
  exact ⟨k,hk,by exact_mod_cast hK,h1,h2⟩

set_option maxHeartbeats 900000 in
/-- Theorem 2.8. Uniform relaxation at small amplitude, with decay time
inversely proportional to the weighted size of the datum. -/
theorem thm_small_proof (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p κ : ℝ} (hp : 6 < p) (hκ : 1 ≤ κ) :
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧
      ∀ g : Torus3 × Vec3 → ℝ, Datum p g → weightedNorm3D p g ≤ δ →
      weightedNorm3D p g ≤ κ * mass3D g →
      Relaxes p (C * weightedNorm3D p g) (r * weightedNorm3D p g) g := by
  have hk0 := zero_lt_one.trans_le hκ
  obtain ⟨K,C,r,hC,hr,huniform⟩ := uniform_periods hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3
    hLocal hp (by norm_num : (0:ℝ) < 2) (by positivity : 0 < 1/κ)
  refine ⟨min 1 (1/((K:ℝ)+1)),C,r/2,by positivity,hC,half_pos hr,?_⟩
  intro g hg hsmall hmass
  let a := weightedNorm3D p g
  have ha : 0 < a := datum_pos hg
  obtain ⟨k,hk,hK,h1,h2⟩ := multiplicity ha (le_min_iff.mp hsmall).1 (le_min_iff.mp hsmall).2
  have hk' : 0 < (k:ℝ) := by positivity
  have hmass' : 1/κ ≤ mass3D (magnify k g) := by
    rw [cover_mass hk hg.meas]
    apply (div_le_iff₀ hk0).mpr
    rw [mul_assoc,mul_comm (mass3D g)]
    exact h1.trans (mul_le_mul_of_nonneg_left hmass hk'.le)
  have hb : weightedSupENN3D p (magnify k g) ≤ ENNReal.ofReal 2 :=
    ((cover_sup_iff hk hg.meas).mpr (c_sup_le hg.finite.ne (le_refl a))).trans
      (ENNReal.ofReal_le_ofReal h2)
  have hd : Datum p (magnify k g) :=
    ⟨measurable_const.mul (hg.meas.comp (cover_mp hk).measurable),
      fun z => mul_nonneg hk'.le (hg.nonneg _),(by positivity : 0 < 1/κ).trans_le hmass',
      hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hper (y : Torus3) (hy : k • y = 0) (z : Torus3 × Vec3) :
      magnify k g (z.1+y,z.2) = magnify k g z := by
    simp only [magnify,cover,smul_add,hy,add_zero]
  have hmagn := huniform k hK _ hd hb hmass' hper
  have hrel := descend_relaxation hZ4 hZ5 hCIP hGLPS3 hp hk hC hr hg hmagn
  have hc' : C/k ≤ C*a := by
    apply (div_le_iff₀ hk').mpr
    linarith only [mul_le_mul_of_nonneg_left h1 hC.le]
  have hr' : r/2*a ≤ r/k := by
    apply (le_div_iff₀ hk').mpr
    linarith only [mul_le_mul_of_nonneg_left h2 hr.le]
  exact (ft_relaxes (div_pos hC hk') (div_pos hr hk') hc' hr' hg hrel).2

end BoltzmannRelaxation.PartII
