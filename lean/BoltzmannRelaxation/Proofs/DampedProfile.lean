-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ResidualMass
public import BoltzmannRelaxation.Proofs.DampedLine
public import BoltzmannRelaxation.Proofs.WeakTests
public import BoltzmannRelaxation.Proofs.WeakShift
public import BoltzmannRelaxation.Proofs.WeakTime

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Attenuation from the known solution along a backward characteristic. -/
noncomputable def attenuate (f : ℝ → Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  Real.exp (-(∫ s in Icc (0:ℝ) t, nuAt f (s, shift3D s (shift3D (-t) z))))

noncomputable def perturbation (f : ℝ → Torus3 × Vec3 → ℝ) (h : Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  attenuate f t z * (h (shift3D (-t) z) - f 0 (shift3D (-t) z))

noncomputable def comparison (f : ℝ → Torus3 × Vec3 → ℝ) (h : Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  max 0 (f t z + perturbation f h t z)

lemma comparison_initial (f : ℝ → Torus3 × Vec3 → ℝ)
    {h : Torus3 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ h z) : comparison f h 0 = h := by
  funext z
  simp [comparison, perturbation, attenuate, c_shift_zero, max_eq_right (hn z)]

lemma backward_meas : Measurable (fun z : ℝ × Torus3 × Vec3 => shift3D (-z.1) z.2) :=
  core_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd)

lemma meas_attenuate {f : ℝ → Torus3 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (attenuate f)) := by
  let A := fun z : (ℝ × Torus3 × Vec3) × ℝ =>
    nuAt f (z.2, shift3D z.2 (shift3D (-z.1.1) z.1.2))
  have hm : Measurable A := (meas_nuAt hf).comp (measurable_snd.prodMk
    (core_shift3D_meas.comp (measurable_snd.prodMk (backward_meas.comp measurable_fst))))
  exact Real.continuous_exp.measurable.comp
    (measurable_setIntegral_Icc (F := A) measurable_const measurable_fst hm).neg

lemma meas_perturbation {f : ℝ → Torus3 × Vec3 → ℝ} {h : Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) :
    Measurable (Function.uncurry (perturbation f h)) :=
  (meas_attenuate hf).mul ((hh.sub (c_slice_meas hf 0)).comp backward_meas)

lemma meas_comparison {f : ℝ → Torus3 × Vec3 → ℝ} {h : Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable h) :
    Measurable (Function.uncurry (comparison f h)) :=
  measurable_const.max (hf.add (meas_perturbation hf hh))

lemma attenuate_le {p t T : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T) (z : Torus3 × Vec3) :
    |attenuate f t z| ≤ 1 := by
  unfold attenuate
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg s ⟨hs.1,hs.2.trans ht.2⟩ _)

lemma perturbation_bound {p t T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {h : Torus3 × Vec3 → ℝ} (hf : IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T)
    (hA : 0 ≤ A) (hb : weightedSupENN3D p h ≤ ENNReal.ofReal A)
    (hc : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A) :
    weightedSupENN3D p (perturbation f h t) ≤ ENNReal.ofReal (A + A) := by
  apply c_bound_of_ae
  have hdiff := c_ae_bound (add_nonneg hA hA) (c_sub_bound hA hA hb hc)
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hdiff] with z hz
  unfold perturbation
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (attenuate_le hf ht z))
    (Real.rpow_nonneg (ang_pos z.2).le p)).trans hz

lemma comparison_bound {p t T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {h : Torus3 × Vec3 → ℝ} (hf : IsMild3DSolOn p T f) (ht : t ∈ Icc (0:ℝ) T)
    (hA : 0 ≤ A) (hb : weightedSupENN3D p h ≤ ENNReal.ofReal A)
    (hc : ∀ s ∈ Icc (0:ℝ) T, weightedSupENN3D p (f s) ≤ ENNReal.ofReal A) :
    weightedSupENN3D p (comparison f h t) ≤ ENNReal.ofReal (A + (A + A)) := by
  have hg := perturbation_bound hf ht hA hb (hc 0 ⟨le_rfl,ht.1.trans ht.2⟩)
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA (hc t ht),c_ae_bound (add_nonneg hA hA) hg] with z hz hw
  unfold comparison
  rw [abs_of_nonneg (le_max_left _ _)]
  have h : max 0 (f t z + perturbation f h t z) ≤ |f t z| + |perturbation f h t z| :=
    max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_le_add (le_abs_self _) (le_abs_self _))
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (ang_pos z.2).le p)).trans
  rw [mul_add]
  exact add_le_add hz hw

lemma perturbation_weak {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ}
    {h : ℕ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSolOn p T f) (hp : 6 < p)
    (hm : ∀ n, Measurable (h n)) (hA : 0 ≤ A)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : weightedSupENN3D p (f 0) ≤ ENNReal.ofReal A) (hw : WeakTo h (f 0)) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, perturbation f (h n) t z * ψ z) atTop (𝓝 0) := by
  have hdiff : ∀ n, ∀ᵐ z ∂volume, |h n z - f 0 z| ≤ A + A := by
    intro n
    filter_upwards [c_ae_bound (add_nonneg hA hA) (c_sub_bound hA hA (hb n) hc)] with z hz
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (one_le_ang z.2)
      (show 0 ≤ p by linarith))).trans hz
  have htest := weak_tests hw (add_nonneg hA hA) hm (c_slice_meas hf.meas 0) hdiff
  intro t ht
  exact weak_shift (g := fun n z => h n z - f 0 z) htest t (attenuate f t)
    (c_slice_meas (meas_attenuate hf.meas) t) (attenuate_le hf ht)

end BoltzmannRelaxation.PartII
