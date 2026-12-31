-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FixedFinite

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Approximation on every fixed time interval. The bound P may depend on T
but is chosen before the desired accuracy D. -/
def Reached (p W : ℝ) (k : ℕ → ℝ → Torus3 × Vec3 → ℝ)
    (N : ℕ → ℝ × Torus3 × Vec3 → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ P : ℝ, W ≤ P ∧ ∀ D : ℝ, 0 < D →
    ∀ᶠ n in atTop, ∃ (B : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ),
      ApproxOn p T B (k n) (N n) ∧ IsMild3DSolOn p T h ∧ h 0 = k n 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k n t z|) ≤ D

lemma weak_reached (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    {p A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hA : 1 ≤ A) (hf : IsMild3DSol p f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    Reached p (A + (A+A)) (fun n => comparison f (h n))
      (fun n => residual (comparison f (h n)) f) := by
  intro T hT
  let N := fun n => residual (comparison f (h n)) f
  have hft := c_global_on hf hT.le
  have hc' := fun t (ht : t ∈ Icc (0:ℝ) T) => hc t ht.1
  obtain ⟨B,hB,ha,_,he⟩ := weak_comparison hZ4 hZ5 hBD hGLPS hp hT hA hft hm hn hb hc' hw
  have hA' := zero_le_one.trans hA
  have hW : 1 ≤ A + (A+A) := hA.trans (le_add_of_nonneg_right (add_nonneg hA' hA'))
  obtain ⟨P,R,δ,hP,hR,hδ,hreach⟩ := reach_approximation hZ4 hZ5 hp hT hW hB
  have hev : ∀ᶠ n in atTop, defectMass T (N n) ≤ ENNReal.ofReal δ :=
    he.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have hlim : Tendsto (fun n => R * (defectMass T (N n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp he).const_mul R
  refine ⟨P,hP,?_⟩
  intro D hD
  filter_upwards [hev,hlim.eventually (ge_mem_nhds hD)] with n hn' hnd
  obtain ⟨g,hg,hg0,hgb,hgi⟩ := hreach _ _ (ha n)
    (fun t ht => comparison_bound hft ht hA' (hb n) hc') hn'
  exact ⟨B,g,ha n,hg,hg0,hgb,fun t ht => (hgi t ht).trans hnd⟩

/-- A bound obtained on the short interval applies to any longer solution
from the same data. This lets the two waiting times be chosen successively. -/
lemma Reached.early (hZ4 : ZhuGainLossZ4) {p W : ℝ}
    {k : ℕ → ℝ → Torus3 × Vec3 → ℝ} {N : ℕ → ℝ × Torus3 × Vec3 → ℝ}
    (hr : Reached p W k N) (hp : 6 < p) {a : ℝ} (ha : 0 < a) :
    ∃ P : ℝ, W ≤ P ∧ ∀ᶠ n in atTop, ∀ T ≥ a, ∀ h : ℝ → Torus3 × Vec3 → ℝ,
      IsMild3DSolOn p T h → h 0 = k n 0 →
        weightedSupENN3D p (h a) ≤ ENNReal.ofReal P := by
  obtain ⟨P,hP,hgood⟩ := hr a ha
  refine ⟨P,hP,?_⟩
  filter_upwards [hgood 1 zero_lt_one] with n hn
  obtain ⟨_,g,_,hg,he,hb,_⟩ := hn
  intro T hT h hh hh0
  rw [c_sup_congr (c_local_unique hZ4 hp ha.le (c_restrict hh hT) hg
    (hh0.trans he.symm) a ⟨ha.le,le_rfl⟩)]
  exact hb a ⟨ha.le,le_rfl⟩

end BoltzmannRelaxation.PartII
