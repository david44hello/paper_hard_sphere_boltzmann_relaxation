-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.Track
public import BoltzmannRelaxation.Proofs.NearUniform
public import BoltzmannRelaxation.Proofs.Gaussian
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A common Gaussian estimate for a neighborhood in weighted L¹ with uniformly
small velocity moments of all freely transported differences. -/
theorem uniform_family (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {m θ K₀ β₀ : ℝ} {u : Vec3}
    (hm : 0 < m) (hθ : 0 < θ) (hK : 0 < K₀) (hβ : 0 < β₀)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSol 12 f)
    (hi : ∀ᵐ z ∂volume, f 0 z ≤ K₀ * Real.exp (-β₀ * ‖z.2‖ ^ 2))
    (hconv : Tendsto (fun t => weightedNorm3D 12 (fun z => f t z - maxwellian m u θ z.2))
        atTop (𝓝 0)) :
    ∃ δ K β : ℝ, 0 < δ ∧ 0 < K ∧ 0 < β ∧
      ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
        (∀ᵐ z ∂volume, g z ≤ K₀ * Real.exp (-β₀ * ‖z.2‖ ^ 2)) →
        (∫ z, ang z.2 ^ 2 * |g z - f 0 z|) ≤ δ →
        (∀ t ≥ 0, fluxNorm3D (fun z => g (shift3D (-t) z) - f 0 (shift3D (-t) z)) ≤
          ENNReal.ofReal δ) →
        ∃ h : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol 12 h ∧ h 0 = g ∧
          ∀ t ≥ 0, ∀ᵐ z ∂volume, h t z ≤ K * Real.exp (-β * ‖z.2‖ ^ 2) := by
  obtain ⟨ρ, c, hρ, hc, hlow⟩ := loss_lower u hm hθ
  obtain ⟨R, P, hR, hP, hpol, hlate⟩ := eventual_polynomial hf hm hθ hconv hρ
  obtain ⟨A₀, ha₀, ha⟩ := gaussian_weighted_bound (by norm_num : (0:ℝ) ≤ 14) hK hβ
  let A := max 1 (max (P / 2) A₀)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hbound : ∀ g : CPhase → ℝ, (∀ z, 0 ≤ g z) →
      (∀ᵐ z ∂volume, g z ≤ K₀ * Real.exp (-β₀ * ‖z.2‖ ^ 2)) →
      weightedSupENN3D 14 g ≤ ENNReal.ofReal A := by
    intro g hn hg
    apply c_bound_of_ae
    filter_upwards [hg] with z hz
    rw [abs_of_nonneg (hn z)]
    exact (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (ang_pos _).le _)).trans
      ((ha _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hf14 := c_persist hZ4 (by norm_num : (6:ℝ) < 14) (by norm_num : (6:ℝ) < 12)
    (by norm_num) hf (ne_of_lt ((hbound _ (hf.nonneg 0 le_rfl) hi).trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨r, hr, hnear⟩ := near_uniform hZ4 hZ5 hCIP hGLPS3 (u := u) hm hθ hρ
  obtain ⟨U, hU, hu⟩ := c_exp_small (add_nonneg hA0.le hA0.le) hc
    (show 0 < r / 4 by positivity)
  obtain ⟨T, hTR, hsmall⟩ := ((eventually_ge_atTop (U + R)).and
    (hconv.eventually (gt_mem_nhds (show 0 < r / 2 by positivity)))).exists
  have hT : 0 < T := by linarith
  have hex : Real.exp (-c * (T - R)) * (A + A) < r / 4 := by
    rw [mul_comm]
    exact hu _ (by linarith)
  have hlines := eventual_loss_lines (c := c) (T := R) hf.meas (fun t ht =>
    hlow (f t) (c_slice_meas hf.meas t) (hf.nonneg t (hR.trans ht)) (hlate t ht))
  have hfA : ∀ t ≥ 0, weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal A :=
    fun t ht => (hpol t ht).trans (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨δ, W, hδ, hW, htrack⟩ := track hZ4 hZ5 hf14 hA hR hc hT
    (show 0 < r / 4 by positivity) hfA (by
      filter_upwards [hlines, ae_char_duhamel_f hA0.le hf hfA] with z hz hz'
      exact ⟨fun t ht => (hz'.2 t ht).1, hz⟩)
  obtain ⟨B, hB, hMax⟩ := c_max_sup (by norm_num : (0:ℝ) ≤ 12) hm hθ u
  let P' := 2 * (W + ρ + B)
  have hP' : 0 < P' := by unfold P'; positivity
  obtain ⟨K, β, hk, hb, _, hgauss⟩ :=
    gauss_family hZ5 hK hβ hP' (show 0 < T + 1 / c by positivity)
  refine ⟨δ, K, β, hδ, hk, hb, ?_⟩
  intro g hgm hgn hgi hd hfree
  obtain ⟨h, hh, he, hwh, hdiff⟩ := htrack g hgm hgn (hbound g hgn hgi) hd hfree
  have hfin := c_diff_finite (u := u) (by norm_num : (0:ℝ) ≤ 12) hm hθ
    (ne_of_lt ((hfA T hT.le).trans_lt ENNReal.ofReal_lt_top))
  have hclose : weightedSupENN3D 12 (fun z => h T z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal r := by
    have hfclose := c_sup_le hfin (le_of_lt (show weightedNorm3D 12
        (fun z => f T z - maxwellian m u θ z.2) < r / 2 from hsmall))
    exact (c_triangle (by positivity) (by positivity) hdiff hfclose).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨k, hk', he', hkclose⟩ := hnear (h T) (c_slice_meas hh.meas T)
    (hh.nonneg T ⟨hT.le,le_rfl⟩) hclose
  let q := cJoin T h k
  have hq := c_join_global hT.le hh hk' he'
  have hq0 : q 0 = g := (c_join_left hT.le).trans he
  have hqbound : ∀ t ≥ 0, weightedSupENN3D 12 (q t) ≤ ENNReal.ofReal (P' / 2) := by
    intro t ht
    unfold q
    rcases le_total t T with a|a
    · rw [c_join_left a]
      exact (hwh t ⟨ht,a⟩).trans (ENNReal.ofReal_le_ofReal (by unfold P'; linarith))
    · rw [c_join_right he' a]
      exact (c_add_back hρ.le hB (hkclose _ (sub_nonneg.mpr a)) hMax).trans
        (ENNReal.ofReal_le_ofReal (by unfold P'; linarith))
  have hql := eventual_loss_lines (c := c) (T := T) hq.meas (by
    intro t ht
    apply hlow (q t) (c_slice_meas hq.meas t) (hq.nonneg t (hT.le.trans ht))
    unfold q
    rw [c_join_right he' ht]
    exact hkclose _ (sub_nonneg.mpr ht))
  refine ⟨q, hq, hq0, hgauss q hq hqbound (by rwa [hq0]) ?_⟩
  filter_upwards [hql, ae_char_duhamel_f (by positivity) hq hqbound] with z hl hchar
  apply damping_tail hT.le hc _ (fun t ht => (hchar.2 t ht).1) hl
  exact fun t ht => integral_nonneg fun v => mul_nonneg (norm_nonneg _) (hq.nonneg t ht _)

end BoltzmannRelaxation.PartII
