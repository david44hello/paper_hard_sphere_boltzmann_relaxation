-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.WeakDefs
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma ft_difference_bound {p M : ℝ} {h g : Torus3 × Vec3 → ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hg : Datum p g)
    (hh : weightedSupENN3D p h ≤ ENNReal.ofReal M) :
    ∀ᵐ z ∂volume, |h z - g z| ≤ M + weightedNorm3D p g := by
  have hG := c_norm_nonneg p g
  have hg' : weightedSupENN3D p g ≤ ENNReal.ofReal (weightedNorm3D p g) :=
    c_sup_le hg.finite.ne le_rfl
  have hsub := c_sub_bound hM hG hh hg'
  filter_upwards [c_ae_bound (add_nonneg hM hG) hsub] with z hz
  have hw : 1 ≤ ang z.2 ^ p := Real.one_le_rpow (one_le_ang z.2) hp
  calc
    |h z - g z| = 1 * |h z - g z| := (one_mul _).symm
    _ ≤ ang z.2 ^ p * |h z - g z| :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ M + weightedNorm3D p g := hz

private lemma ft_relaxes {p C rate D r : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hC : 0 < C) (hrate : 0 < rate) (hCD : C ≤ D) (hr : r ≤ rate)
    (hg : Datum p g) (hrel : Relaxes p C rate g) :
    Good p g ∧ Relaxes p D r g := by
  obtain ⟨f, m, u, θ, hf, hf0, hm, hu, hb⟩ := hrel
  constructor
  · refine ⟨hg, f, m, u, θ, hf, hf0, hm, ?_⟩
    refine c_decay_tendsto (q := p) (m := m) (u := u) (θ := θ)
      (h := f) (a := 0) hrate hC.le ?_
    intro t ht
    rw [sub_zero]
    exact c_norm_le (mul_nonneg hC.le (Real.exp_pos _).le) (hb t ht)
  · refine ⟨f, m, u, θ, hf, hf0, hm, hu, ?_⟩
    intro t ht
    apply (hb t ht).trans
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-rate * t) ≤ Real.exp (-r * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) ht)
    exact mul_le_mul hCD hexp (Real.exp_pos _).le (hC.le.trans hCD)

set_option maxHeartbeats 800000 in
/-- A sequential estimate implies the finite-test neighborhood, with constants uniform throughout it. -/
lemma finite_tests {p M : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hM : 0 < M) (hg : Datum p g)
    (hdense : ∃ φ : ℕ → Torus3 × Vec3 → ℝ, (∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) ∧
      ∀ (W : ℝ), 0 ≤ W → ∀ (h : ℕ → Torus3 × Vec3 → ℝ) (g : Torus3 × Vec3 → ℝ),
        (∀ n, Measurable (h n)) → Measurable g →
        (∀ n, ∀ᵐ z ∂volume, |h n z - g z| ≤ W) →
        (∀ j, Tendsto (fun n => ∫ z, (h n z - g z) * φ j z) atTop (𝓝 0)) →
        WeakTo h g)
    (hs : ∀ h : ℕ → Torus3 × Vec3 → ℝ,
      (∀ n, Datum p (h n)) → (∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M) →
      WeakTo h g → Stabilizes p h) : TestNeighborhood p M g := by
  classical
  obtain ⟨φ, hφ, hd⟩ := hdense
  by_contra hno
  let B : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hB : ∀ n, 0 < B n := by
    intro n
    dsimp [B]
    positivity
  have hBtop : Tendsto B atTop atTop := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono ?_ hcast
    intro n
    exact le_add_of_nonneg_right zero_le_one
  have hinv : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hBtop
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (B n)⁻¹ < ε :=
    (tendsto_order.1 hinv).2
  have hbad : ∀ n : ℕ, ∃ h : Torus3 × Vec3 → ℝ,
      Datum p h ∧
      weightedSupENN3D p h ≤ ENNReal.ofReal M ∧
      (∀ j : Fin n, |∫ z, (h z - g z) * φ j.val z| ≤ (B n)⁻¹) ∧
      ¬ (Good p h ∧ Relaxes p (B n) (B n)⁻¹ h) := by
    intro n
    by_contra hn
    apply hno
    refine ⟨n, fun j => φ j.val, (B n)⁻¹, B n, (B n)⁻¹,
      fun j => hφ j.val, inv_pos.mpr (hB n), hB n, inv_pos.mpr (hB n), ?_⟩
    intro h hh hm ht
    by_contra hf
    exact hn ⟨h, hh, hm, ht, hf⟩
  choose h hdata hsup htest hfail using hbad
  have hlim : ∀ j, Tendsto
      (fun n => ∫ z, (h n z - g z) * φ j z) atTop (𝓝 0) := by
    intro j
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [eventually_gt_atTop j, hsmall ε hε] with n hj hn
    rw [Real.dist_eq, sub_zero]
    exact (htest n ⟨j, hj⟩).trans_lt hn
  have hp0 : 0 ≤ p := by linarith
  have hw : WeakTo h g := by
    refine hd (M + weightedNorm3D p g)
      (add_nonneg hM.le (c_norm_nonneg p g)) h g
      (fun n => (hdata n).meas) hg.meas ?_ hlim
    intro n
    exact ft_difference_bound hp0 hM.le hg (hsup n)
  obtain ⟨C, rate, hC, hrate, hev⟩ := hs h hdata hsup hw
  have hlarge : ∀ᶠ n in atTop, C ≤ B n :=
    hBtop.eventually (eventually_ge_atTop C)
  obtain ⟨n, hn, hCn, hrn⟩ :=
    (hev.and (hlarge.and (hsmall rate hrate))).exists
  exact hfail n (ft_relaxes hC hrate hCn hrn.le (hdata n) hn)

end BoltzmannRelaxation.PartII
