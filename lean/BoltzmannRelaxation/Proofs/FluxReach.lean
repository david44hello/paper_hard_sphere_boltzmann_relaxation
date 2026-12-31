-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/- The norm at weight p can be continued up to T under a bootstrap
   hypothesis on the first velocity moment alone. -/

lemma flux_constant {p : ℝ} (hp : 5 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ), 0 ≤ A → ∀ g : (Torus3 × Vec3) → ℝ,
      weightedSupENN3D p g ≤ ENNReal.ofReal A →
      fluxNorm3D g ≤ ENNReal.ofReal (K * A) := by
  let J := ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)
  have hJ : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  refine ⟨J + 1, by linarith, ?_⟩
  intro A hA g hg
  have hdom := c_weight_dom hA hg
  change ∀ᵐ z : (Torus3 × Vec3) ∂((volume : Measure Torus3).prod (volume : Measure Vec3)),
    ang z.2 ^ 2 * |g z| ≤ A * ang z.2 ^ ((2 : ℝ) - p) at hdom
  unfold fluxNorm3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hdom] with x hx
  have hi := (c_kernel_aux hp).1.const_mul A
  calc
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g (x, v)|)) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (A * ang v ^ ((2 : ℝ) - p)) := by
          apply lintegral_mono_ae
          filter_upwards [hx] with v hv
          apply ENNReal.ofReal_le_ofReal
          have hv' : ang v ≤ ang v ^ 2 := by
            nlinarith [one_le_ang v]
          exact (mul_le_mul_of_nonneg_right hv' (abs_nonneg _)).trans hv
    _ = ENNReal.ofReal (∫ v : Vec3, A * ang v ^ ((2 : ℝ) - p)) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal hi
            (ae_of_all _ fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _))
    _ ≤ ENNReal.ofReal ((J + 1) * A) := by
          rw [integral_const_mul]
          apply ENNReal.ofReal_le_ofReal
          change A * J ≤ (J + 1) * A
          nlinarith

lemma flux_reach
    (hZ4 : ZhuGainLossZ4) {p T A L : ℝ}
    (hp : 6 < p) (hT : 0 < T)
    (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ M : ℝ, A ≤ M ∧
      ∀ h0 : (Torus3 × Vec3) → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal A →
        (∀ S : ℝ, 0 < S → S ≤ T →
          ∀ h : ℝ → (Torus3 × Vec3) → ℝ, IsMild3DSolOn p S h → h 0 = h0 →
            (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
            ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal L) →
        ∃ h : ℝ → (Torus3 × Vec3) → ℝ, IsMild3DSolOn p T h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ M := by
  obtain ⟨η, C, hη, hη', hC, hlocal, hgrowth⟩ := lem_Cloc hZ4 p hp
  have hA0 : 0 ≤ A := by linarith
  let B := max A (η⁻¹ * A * Real.exp (η⁻¹ * C * (L * T)))
  have hAB : A ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hA.trans hAB
  have hB0 : 0 ≤ B := hA0.trans hAB
  obtain ⟨τ, hτ, hloc⟩ := hlocal B hB
  let M := max B (2 * B / η)
  have hBM : B ≤ M := le_max_left _ _
  have hM : 2 * B / η ≤ M := le_max_right _ _
  refine ⟨M, hAB.trans hBM, ?_⟩
  intro h0 hm hn hb hcontrol
  have hboot : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → (Torus3 × Vec3) → ℝ, IsMild3DSolOn p S h → h 0 = h0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro S hS hST h hh he hbound t ht
    have hq' := hcontrol S hS hST h hh he hbound
    have hfi := c_flux_integral_bound (h := h) ht.1 hL
      (fun s hs => hq' s ⟨hs.1, hs.2.trans ht.2⟩)
    have hfi' : cFluxInt h t ≤ L * T :=
      hfi.trans (mul_le_mul_of_nonneg_left (ht.2.trans hST) hL)
    have h00 : weightedNorm3D p (h 0) ≤ A := by
      rw [he]
      exact c_norm_le hA0 hb
    have hexp : Real.exp (η⁻¹ * C * cFluxInt h t) ≤
        Real.exp (η⁻¹ * C * (L * T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfi' (by positivity))
    refine (hgrowth S h hS.le hh t ht).trans ?_
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h00 (by positivity))
      hexp (Real.exp_pos _).le (by positivity)
  have hind : ∀ n : ℕ, ∀ S : ℝ, 0 < S → S ≤ T → S ≤ (n : ℝ) * τ →
      ∃ h : ℝ → (Torus3 × Vec3) → ℝ, IsMild3DSolOn p S h ∧ h 0 = h0 ∧
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro S hS _ hSn
      simp only [Nat.cast_zero, zero_mul] at hSn
      exact False.elim ((not_le_of_gt hS) hSn)
    | succ n ih =>
      intro S hS hST hSn
      rw [Nat.cast_succ, add_mul, one_mul] at hSn
      by_cases hsmall : S ≤ τ
      · obtain ⟨h, hh, he, hbound, _⟩ := hloc h0 hm hn
          (hb.trans (ENNReal.ofReal_le_ofReal hAB))
        have hh' := c_restrict hh hsmall
        refine ⟨h, hh', he, hboot S hS hST h hh' he ?_⟩
        intro t ht
        exact (hbound t ⟨ht.1, ht.2.trans hsmall⟩).trans hM
      · let a := S - τ
        have ha : 0 < a := sub_pos.mpr (lt_of_not_ge hsmall)
        have haS : a ≤ S := sub_le_self _ hτ.le
        have han : a ≤ (n : ℝ) * τ := by unfold a; linarith
        obtain ⟨h, hh, he, hbound⟩ := ih a ha (haS.trans hST) han
        have hat : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
        have hac := c_sup_le (c_finite hh hat) (hbound a hat)
        obtain ⟨k, hk, hk0, hkb, _⟩ := hloc (h a) (c_slice_meas hh.meas a)
          (hh.nonneg a hat) hac
        have hsum : a + τ = S := sub_add_cancel _ _
        have hj := c_join_on ha.le hτ.le hh hk hk0
        rw [hsum] at hj
        have hj0 : cJoin a h k 0 = h0 := (c_join_left ha.le).trans he
        refine ⟨cJoin a h k, hj, hj0, hboot S hS hST _ hj hj0 ?_⟩
        intro t ht
        rcases le_total t a with hta | hat'
        · rw [c_join_left hta]
          exact (hbound t ⟨ht.1, hta⟩).trans hBM
        · rw [c_join_right hk0 hat']
          exact (hkb (t - a) ⟨sub_nonneg.mpr hat', by linarith [ht.2]⟩).trans hM
  obtain ⟨n, hn'⟩ := exists_nat_gt (T / τ)
  obtain ⟨h, hh, he, hbound⟩ := hind n T hT le_rfl ((div_lt_iff₀ hτ).mp hn').le
  exact ⟨h, hh, he, fun t ht => (hbound t ht).trans hBM⟩

end BoltzmannRelaxation.PartII
