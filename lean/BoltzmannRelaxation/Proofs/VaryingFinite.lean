-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchFinite
public import BoltzmannRelaxation.Proofs.UniformPlanar
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.UniformPlanar

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1800000

/-- Corollary 8.5 for a planar initial datum and convergent transverse
speeds. Here f is any solution for the limiting speed on the stated interval. -/
theorem finite_varying_proof (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBoundedDiagonal)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (a n).factor ≤ 2)
    {p T M : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hf : @v_IsMild3DSolOn b p T f)
    {g : Torus1 × Vec3 → ℝ} (h0 : f 0 = liftPlanar g) (hg : 0 < mass1D g)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)) :
    ∃ (P : ℝ) (u : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, @v_IsMild3DSolOn (a n) p T (u n) ∧ u n 0 = h n ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (u n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => u n t) (f t) := by
  have he (z : Torus1 × Vec3) : f 0 ((fun _ => z.1),z.2) = g z := by rw [h0]; rfl
  have hgm : Measurable g := by
    rw [← funext he]
    exact (c_slice_meas hf.meas 0).comp
      ((measurable_pi_lambda (fun _ => measurable_fst)).prodMk measurable_snd)
  have hgn (z) : 0 ≤ g z := (hf.nonneg 0 ⟨le_rfl,hT.le⟩ _).trans_eq (he z)
  have hgb : weightedSupENN1D p g < ⊤ := by
    rw [lift_sup_eq p hgm,← h0]
    exact lt_top_iff_ne_top.mpr (v_c_finite hf ⟨le_rfl,hT.le⟩)
  obtain ⟨m,u,θ,hd⟩ := planar_parameters hp hgm hgn hgb hg
  obtain ⟨w,hsol,hw0⟩ := planar_solution hZ6 hd
  let F := fun t => liftPlanar (w t)
  have hF (s : Stretch) : @v_IsMild3DSolOn s p T F := v_c_lift_sol hsol hT.le
  have hF0 : F 0 = f 0 := (congrArg liftPlanar hw0).trans h0.symm
  have hpar : ParallelProfile F := by
    intro t x y v hy
    simp only [F,liftPlanar,hy]
  have heq := v_c_local_unique hZ4 hp hT.le (hF b) hf hF0
  obtain ⟨P,U,hP,hu,hlim⟩ := v_finite_parallel (a := a) (b := b)
    hZ4 hZ5 hBD hGLPS ha ha2 hp hT hF hpar hm hn hb (hF0.symm ▸ hw)
  refine ⟨P,U,hP,hu,?_⟩
  intro t ht φ hφ hs
  refine (hlim t ht φ hφ hs).congr fun n => ?_
  apply integral_congr_ae
  filter_upwards [heq t ht] with z hz
  rw [hz]


end BoltzmannRelaxation.PartII
