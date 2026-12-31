-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FluxReach
public import BoltzmannRelaxation.Proofs.LateLines
import all BoltzmannRelaxation.Proofs.LateLines

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A late small source and damping imply a uniformly small first moment.
The waiting time is fixed before the horizon and its a priori bound. -/
lemma late_flux (hZ5 : ZhuCarlemanZ5) {p q ε c : ℝ}
    (hp : 6 < p) (hq : 5 < q) (hqp : q ≤ p) (hε : 0 < ε) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 ≤ A → ∃ L : ℝ, 0 < L ∧
      ∀ T P : ℝ, 0 < T → 0 ≤ P → ∃ D : ℝ, 0 < D ∧
      ∀ (a B : ℝ) (h k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
        0 ≤ a → IsMild3DSolOn p T h → ApproxOn p T B k N →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        weightedSupENN3D p (fun z => h a z - k a z) ≤ ENNReal.ofReal A →
        (∀ s ∈ Icc a T, ∀ᵐ z ∂volume, c ≤ nuAt k (s,z) ∧
          |N (s,z)| ≤ c * (b * ang z.2 ^ (-q))) →
        (∀ s ∈ Icc (0:ℝ) T, (∫ z, ang z.2 ^ 2 * |h s z - k s z|) ≤ D) →
        ∀ t ∈ Icc (a+L) T, fluxNorm3D (fun z => h t z - k t z) ≤ ENNReal.ofReal ε := by
  obtain ⟨K,hK,hflux⟩ := flux_constant hq
  let b := (ε/4)/K
  have hb : 0 < b := by unfold b; positivity
  have hKb : K*b = ε/4 := mul_div_cancel₀ _ hK.ne'
  let U : Torus3 × Vec3 → ℝ := fun z => (b+b) * ang z.2 ^ (-q)
  have hU : ∀ z, 0 ≤ U z := fun z => mul_nonneg (add_nonneg hb.le hb.le)
    (Real.rpow_nonneg (ang_pos _).le _)
  have hmU : Measurable U :=
    measurable_const.mul ((c_ang_meas.comp measurable_snd).pow_const _)
  have hfU : fluxNorm3D U ≤ ENNReal.ofReal (ε/2) := by
    have hk : K*(b+b) = ε/2 := by linarith
    rw [← hk]
    apply hflux _ (add_nonneg hb.le hb.le)
    apply c_bound_of_ae
    filter_upwards with z
    rw [abs_of_nonneg (hU z)]
    unfold U
    rw [mul_left_comm,← Real.rpow_add (ang_pos _),add_neg_cancel,Real.rpow_zero,mul_one]
  refine ⟨b,hb,?_⟩
  intro A hA
  obtain ⟨L,hL,hl⟩ := c_exp_small hA hc hb
  refine ⟨L,hL,?_⟩
  intro T P hT hP
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,havg⟩ := c_spatial_average hp (add_nonneg hP hP) hT hε4
  obtain ⟨C,hC,hline⟩ := damped_remainder hZ5 (q := q)
    hp hP hT hA hc hb.le hδ
  obtain ⟨W,hW,hspace⟩ := havg C hC
  let D := (ε/4)/W
  have hD : 0 < D := div_pos hε4 hW
  refine ⟨D,hD,?_⟩
  intro a B h k N ha hh hk hbound hstart hlate herr t ht
  have hat : a ≤ t := (le_add_of_nonneg_right hL.le).trans ht.1
  have h0t := ha.trans hat
  have ht' := show t ∈ Icc a T from ⟨hat,ht.2⟩
  have hline' := hline a B ha h k N hh hk hbound hstart hlate t ht'
  have htime : Real.exp (-(c*(t-a))) * A ≤ b := by
    rw [mul_comm, ← neg_mul]
    exact (hl _ (by linarith [ht.1] : L ≤ t-a)).le
  let d := fun s z => h s z - k s z
  let g := fun z => max (|d t z| - U z) 0
  have hng (z) : 0 ≤ g z := le_max_right _ _
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hfg : fluxNorm3D g ≤ ENNReal.ofReal (ε/2) := by
    have hf := hspace t D h0t ht.2 hD.le d (hh.meas.sub hk.meas)
      (fun s hs => c_sub_bound hP hP (hbound s (hsub hs)).1 (hbound s (hsub hs)).2)
      (fun s hs => herr s (hsub hs)) g
    rw [show W * D = ε/4 from mul_div_cancel₀ _ hW.ne',show ε/4+ε/4 = ε/2 by ring] at hf
    apply hf
    · filter_upwards with z
      rw [abs_of_nonneg (hng z)]
      exact max_le (sub_le_self _ (hU z)) (abs_nonneg _)
    · filter_upwards [hline'] with z hz
      have htr : 0 ≤ cTravel d t z := integral_nonneg fun _ => ENNReal.toReal_nonneg
      rw [abs_of_nonneg (hng z)]
      refine max_le ?_ (add_nonneg hδ.le (mul_nonneg hC.le htr))
      apply sub_le_iff_le_add'.mpr
      apply hz.trans
      apply add_le_add_left
      unfold U
      rw [add_mul, ← mul_assoc]
      exact add_le_add (mul_le_mul htime
        (Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (neg_le_neg hqp))
        (Real.rpow_nonneg (ang_pos _).le _) hb.le) le_rfl
  have hfd : fluxNorm3D (d t) ≤ fluxNorm3D U + fluxNorm3D g := by
    apply c_flux_dom hmU
    filter_upwards with z
    rw [abs_of_nonneg (hU z), abs_of_nonneg (hng z)]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  apply (hfd.trans (add_le_add hfU hfg)).trans
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

end BoltzmannRelaxation.PartII
