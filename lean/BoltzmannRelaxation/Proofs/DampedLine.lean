-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PartG

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Add the damped initial perturbation along one characteristic. -/
lemma damped_line {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) {f P N : ℝ → ℝ}
    (hn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ N s) (hp : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ P s)
    (hi : IntervalIntegrable N volume 0 T) (hj : IntervalIntegrable P volume 0 T)
    (hk : IntervalIntegrable (fun s => N s * f s) volume 0 T)
    (hf : ∀ r ∈ Icc (0 : ℝ) T, f r = f 0 + ∫ s in (0:ℝ)..r, P s - N s * f s) :
    let g := fun r => Real.exp (-(∫ s in Icc (0:ℝ) r, N s)) * (x - f 0)
    let k := fun r => max 0 (f r + g r)
    (∀ r ∈ Icc (0:ℝ) T, k r = f r + g r) ∧
    ∀ r ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => N s * g s) volume 0 r ∧
      g r = (x - f 0) + ∫ s in (0:ℝ)..r, -(N s * g s) ∧
      IntervalIntegrable (fun s => P s - N s * k s) volume 0 r ∧
      k r = x + ∫ s in (0:ℝ)..r, P s - N s * k s := by
  intro g k
  have hsub (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
    fun _ hs => ⟨hs.1, hs.2.trans hr.2⟩
  have hres (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) {F : ℝ → ℝ}
      (hF : IntervalIntegrable F volume 0 T) :
      IntervalIntegrable F volume 0 r := by
    apply hF.mono_set
    first
    | rw [uIoc_of_le hr.1, uIoc_of_le hT]
    | rw [uIcc_of_le hr.1, uIcc_of_le hT]
    exact fun _ hs => ⟨hs.1, hs.2.trans hr.2⟩
  have hfg : ∀ r ∈ Icc (0 : ℝ) T,
      f r + g r = x * Real.exp (-(∫ s in Icc (0 : ℝ) r, N s)) +
        ∫ s in Icc (0 : ℝ) r, Real.exp (-(∫ τ in Icc s r, N τ)) * P s := by
    intro r hr
    have hfr := duhamel_eq_ac (y := f) (P := P) (N := N) hr.1
      (fun s hs => hn s (hsub r hr hs))
      (hres r hr hi) (hres r hr hj) (hres r hr hk)
      (fun s hs => hf s (hsub r hr hs))
    change f r + Real.exp (-(∫ s in Icc (0 : ℝ) r, N s)) * (x - f 0) = _
    rw [hfr]
    ring
  have hke : ∀ r ∈ Icc (0 : ℝ) T, k r = f r + g r := by
    intro r hr
    change max 0 (f r + g r) = f r + g r
    apply max_eq_right
    rw [hfg r hr]
    refine add_nonneg (mul_nonneg hx (Real.exp_pos _).le) ?_
    apply setIntegral_nonneg measurableSet_Icc
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le (hp s (hsub r hr hs))
  refine ⟨hke, ?_⟩
  intro r hr
  have hNr : ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ N s :=
    fun s hs => hn s (hsub r hr hs)
  have hNi := hres r hr hi
  have hPi := hres r hr hj
  have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 r :=
    continuous_const.intervalIntegrable _ _
  have hg := ac_of_duhamel_eq (g := g) (g0 := x - f 0)
    (P := fun _ => 0) (N := N) hr.1 hNr hNi hzero (by
      intro s _
      simp [g, mul_comm])
  have hkr := ac_of_duhamel_eq (g := k) (g0 := x)
    (P := P) (N := N) hr.1 hNr hNi hPi (by
      intro s hs
      exact (hke s (hsub r hr hs)).trans (hfg s (hsub r hr hs)))
  refine ⟨hg.1, ?_, hPi.sub hkr.1, hkr.2⟩
  simpa only [zero_sub] using hg.2

end BoltzmannRelaxation.PartII
