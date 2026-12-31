-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ApproxReach
public import BoltzmannRelaxation.Proofs.RemainderWeak

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The fixed-torus assertion in Corollary 8.5 follows from comparison
profiles with vanishing residual. Early indices can use arbitrary functions. -/
theorem finite_of_approx (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p T A B : ℝ} (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (k : ℕ → ℝ → Torus3 × Vec3 → ℝ) (N : ℕ → ℝ × Torus3 × Vec3 → ℝ)
    (f : ℝ → Torus3 × Vec3 → ℝ)
    (hf : Measurable (Function.uncurry f))
    (hf' : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hk : ∀ n, ApproxOn p T B (k n) (N n))
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k n t) ≤ ENNReal.ofReal A)
    (hw : ∀ t ∈ Icc (0:ℝ) T, WeakTo (fun n => k n t) (f t))
    (he : Tendsto (fun n => defectMass T (N n)) atTop (𝓝 0)) :
    ∃ (P : ℝ) (h : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, IsMild3DSolOn p T (h n) ∧ h n 0 = k n 0 ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => h n t) (f t) := by
  classical
  obtain ⟨P,R,δ,hP,hR,hδ,hreach⟩ := reach_approximation hZ4 hZ5 hp hT hA hB
  have hP' : 0 < P := zero_lt_one.trans_le (hA.trans hP)
  have hev : ∀ᶠ n in atTop, defectMass T (N n) ≤ ENNReal.ofReal δ :=
    he.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have hall : ∀ n, ∃ h : ℝ → Torus3 × Vec3 → ℝ,
      Measurable (Function.uncurry h) ∧
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
      (defectMass T (N n) ≤ ENNReal.ofReal δ →
        IsMild3DSolOn p T h ∧ h 0 = k n 0 ∧
        ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k n t z|) ≤
          R * (defectMass T (N n)).toReal) := by
    intro n
    by_cases hd : defectMass T (N n) ≤ ENNReal.ofReal δ
    · obtain ⟨h,hh,h0,hs,hi⟩ := hreach _ _ (hk n) (hb n) hd
      exact ⟨h,hh.meas,hs,fun _ => ⟨hh,h0,hi⟩⟩
    · exact ⟨k n,(hk n).meas,fun t ht => (hb n t ht).trans (ENNReal.ofReal_le_ofReal hP),
        fun h => (hd h).elim⟩
  choose h hm hsup heq using hall
  refine ⟨P,h,hP',?_,?_⟩
  · filter_upwards [hev] with n hn
    exact ⟨(heq n hn).1,(heq n hn).2.1,hsup n⟩
  intro t ht
  apply remainder_weak hp (fun n => c_slice_meas (hm n) t)
    (fun n => c_slice_meas (hk n).meas t) (c_slice_meas hf t) hP'.le
    (fun n => hsup n t ht)
    (fun n => (hb n t ht).trans (ENNReal.ofReal_le_ofReal hP))
    ((hf' t ht).trans (ENNReal.ofReal_le_ofReal hP)) _ (hw t ht)
  have hlim : Tendsto (fun n => R * (defectMass T (N n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp he).const_mul R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (hev.mono fun n hn => (heq n hn).2.2 t ht)

end BoltzmannRelaxation.PartII
