-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- All solutions sufficiently close to a background Maxwellian stay in a prescribed larger neighborhood. -/
lemma near_uniform (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {m θ δ : ℝ} {u : Vec3} (hm : 0 < m) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN3D 12 (fun z => g z - maxwellian m u θ z.2) ≤ ENNReal.ofReal r →
      ∃ k : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol 12 k ∧ k 0 = g ∧
        ∀ t ≥ 0, weightedSupENN3D 12 (fun z => k t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal δ := by
  have hq : (6 : ℝ) < 12 := by norm_num
  obtain ⟨r₀, lam, C, hr₀, hlam, hC, hnear⟩ :=
    prop_near hZ4 hZ5 hCIP hGLPS3 12 m θ u hq hm hθ
  let ε : ℝ := δ / (C + 1)
  have hCp : 0 < C + 1 := add_pos hC zero_lt_one
  have hε : 0 < ε := div_pos hδ hCp
  have hsum : C * ε + ε = δ := by
    calc
      C * ε + ε = ε * (C + 1) := by ring
      _ = δ := div_mul_cancel₀ δ hCp.ne'
  obtain ⟨r₁, hr₁, hprep⟩ :=
    near_prepare_data 12 m θ u hq hm hθ ε hε
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro g hg hgn hsmall
  have hg₀ :
      weightedSupENN3D 12 (fun z => g z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal r₀ :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hg₁ :
      weightedSupENN3D 12 (fun z => g z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal r₁ :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨k, mk, uk, θk, hk, hk₀, _, hmo, hdecay⟩ :=
    hnear g hg hgn hg₀
  obtain ⟨m', u', θ', hmo', hmax, hinit⟩ :=
    hprep g hg hg₁
  obtain ⟨hem, heu, heθ⟩ := c_moments_unique hmo hmo'
  subst m'
  subst u'
  subst θ'
  have hmaxsup :
      weightedSupENN3D 12
        (fun z => maxwellian mk uk θk z.2 - maxwellian m u θ z.2) ≤
          ENNReal.ofReal ε := by
    apply c_bound_of_ae
    exact Filter.Eventually.of_forall fun z => hmax z.2
  have hinitnorm :
      weightedNorm3D 12 (fun z => g z - maxwellian mk uk θk z.2) ≤ ε :=
    c_norm_le hε.le hinit
  refine ⟨k, hk, hk₀, ?_⟩
  intro t ht
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    calc
      Real.exp (-lam * t) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
      _ = 1 := Real.exp_zero
  have hfactor : C * Real.exp (-lam * t) ≤ C := by
    calc
      C * Real.exp (-lam * t) ≤ C * 1 :=
        mul_le_mul_of_nonneg_left hexp hC.le
      _ = C := mul_one C
  have hnorm :
      weightedNorm3D 12 (fun z => k t z - maxwellian mk uk θk z.2) ≤ C * ε := by
    calc
      weightedNorm3D 12 (fun z => k t z - maxwellian mk uk θk z.2) ≤
          C * Real.exp (-lam * t) *
            weightedNorm3D 12 (fun z => g z - maxwellian mk uk θk z.2) :=
        hdecay t ht
      _ ≤ C * Real.exp (-lam * t) * ε :=
        mul_le_mul_of_nonneg_left hinitnorm
          (mul_nonneg hC.le (Real.exp_pos _).le)
      _ ≤ C * ε := mul_le_mul_of_nonneg_right hfactor hε.le
  have hfin : weightedSupENN3D 12 (k t) ≠ ⊤ :=
    c_finite (c_global_on hk ht) (t := t) ⟨ht, le_rfl⟩
  have hdiff :
      weightedSupENN3D 12 (fun z => k t z - maxwellian mk uk θk z.2) ≠ ⊤ :=
    c_diff_finite (u := uk) (by norm_num : (0 : ℝ) ≤ 12)
      hmo.hm0 hmo.htemp hfin
  have hsup :
      weightedSupENN3D 12 (fun z => k t z - maxwellian mk uk θk z.2) ≤
        ENNReal.ofReal (C * ε) :=
    c_sup_le hdiff hnorm
  calc
    weightedSupENN3D 12 (fun z => k t z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal (C * ε + ε) :=
      c_triangle (p := 12) (g := k t)
        (k := fun z => maxwellian mk uk θk z.2)
        (l := fun z => maxwellian m u θ z.2)
        (mul_nonneg hC.le hε.le) hε.le hsup hmaxsup
    _ = ENNReal.ofReal δ := congrArg ENNReal.ofReal hsum

end BoltzmannRelaxation.PartII
