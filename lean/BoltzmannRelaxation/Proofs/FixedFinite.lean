-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ApproxFinite
public import BoltzmannRelaxation.Proofs.LocalAverage

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma comparison_difference (hZ4 : ZhuGainLossZ4) {p T : ℝ}
    (hp : 6 < p) (hT : 0 ≤ T) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : IsMild3DSolOn p T f) {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    perturbation f h t =ᵐ[volume] (fun z => comparison f h t z - f t z) := by
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae
    (comparison_paths hZ4 hp hT hf hn)] with z hz
  have he := (hz t ht).1
  rw [c_shift_add, neg_add_cancel, c_shift_zero] at he
  exact eq_sub_of_add_eq' he.symm

/-- The estimates on the fixed torus used in the finite-time assertion of Section 8. -/
lemma weak_comparison (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hf : IsMild3DSolOn p T f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    let k := fun n => comparison f (h n)
    let N := fun n => residual (k n) f
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, ApproxOn p T B (k n) (N n)) ∧
      (∀ t ∈ Icc (0:ℝ) T, WeakTo (fun n => k n t) (f t)) ∧
      Tendsto (fun n => defectMass T (N n)) atTop (𝓝 0) := by
  intro k N
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hW := add_nonneg hA' (add_nonneg hA' hA')
  have hkb (n) (t) (ht : t ∈ Icc (0:ℝ) T) := comparison_bound hf ht hA' (hb n) hc
  have hfb (t) (ht : t ∈ Icc (0:ℝ) T) :=
    (hc t ht).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (add_nonneg hA' hA')))
  have hkm (n) : Measurable (Function.uncurry (k n)) := meas_comparison hf.meas (hm n)
  have hkn (n) (t) (z) : 0 ≤ k n t z := le_max_left _ _
  obtain ⟨B,hB,hnb⟩ := residual_bound hZ4 hp hW
  have hd (n) := comparison_difference hZ4 hp hT.le hf (hn n)
  refine ⟨B,hB,?_,?_,?_⟩
  · intro n
    refine ⟨hkm n,fun t _ => hkn n t,meas_residual (hkm n) hf.meas,?_,?_⟩
    · exact fun t ht => hnb (k n) f t (hkm n) hf.meas (hkn n t) (hf.nonneg t ht)
        (hkb n t ht) (hfb t ht)
    · filter_upwards [comparison_paths hZ4 hp hT.le hf (hn n)] with z hz
      exact fun t ht => (hz t ht).2.2.2
  · intro t ht φ hφ hs
    have hi : Integrable φ volume := by
      letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
      exact hφ.integrable_of_hasCompactSupport hs
    have hw' := perturbation_weak hf hp hm hA' hb (hc 0 ⟨le_rfl,hT.le⟩) hw t ht φ hi
    refine hw'.congr' ?_
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [hd n t ht] with z hz
    exact congrArg (fun y => y * φ z) hz
  · apply residual_vanishes hZ4 hZ5 hBD hp hT hW k f hkm hf.meas
      (fun n t _ => hkn n t) hf.nonneg hkb hfb
    have ha := perturbation_average hZ4 hGLPS hp hT hA' hf hm hn hb hc hw
    have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (T*z.1,z.2)) :=
      (measurable_const.mul measurable_fst).prodMk measurable_snd
    refine AverageZero.congr (g := fun n t z => k n (T*t) z - f (T*t) z) ha
      (fun n => (meas_perturbation hf.meas (hm n)).comp hmap)
      (fun n => ((hkm n).sub hf.meas).comp hmap) ?_
    intro n t ht
    exact hd n _ ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩

/-- Corollary 8.5 for a fixed transport operator on the unit three-torus. -/
theorem finite_unit_torus_proof (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    {p T M : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hf : IsMild3DSolOn p T f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)) :
    ∃ (P : ℝ) (u : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, IsMild3DSolOn p T (u n) ∧ u n 0 = h n ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (u n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => u n t) (f t) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  let A := max 1 (max M C)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' := zero_le_one.trans hA
  have hb' (n) := (hb n).trans (ENNReal.ofReal_le_ofReal
    (show M ≤ A from (le_max_left _ _).trans (le_max_right _ _)))
  have hc' (t) (ht : t ∈ Icc (0:ℝ) T) := (hc t ht).trans (ENNReal.ofReal_le_ofReal
    (show C ≤ A from (le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨B,hB,ha,hw',he⟩ := weak_comparison hZ4 hZ5 hBD hGLPS hp hT hA hf hm hn hb' hc' hw
  have hW : 1 ≤ A + (A+A) := hA.trans (le_add_of_nonneg_right (add_nonneg hA' hA'))
  obtain ⟨P,u,hP,hu,hlim⟩ := finite_of_approx hZ4 hZ5 hp hT hW hB
    (fun n => comparison f (h n)) (fun n => residual (comparison f (h n)) f) f hf.meas
    (fun t ht => (hc' t ht).trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (add_nonneg hA' hA')))) ha
    (fun n t ht => comparison_bound hf ht hA' (hb' n) hc') hw' he
  refine ⟨P,u,hP,?_,hlim⟩
  filter_upwards [hu] with n hnu
  exact ⟨hnu.1,hnu.2.1.trans (comparison_initial f (hn n)),hnu.2.2⟩

end BoltzmannRelaxation.PartII
