-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PlanarSubseq
import all BoltzmannRelaxation.Proofs.PlanarSubseq

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


lemma envelope_integrable {p : ℝ} (hp : 6 < p) :
    Integrable (fun z : Torus3 × Vec3 => ang z.2 ^ (-p)) volume := by
  have hi := (c_kernel_aux (p := 2 + p) (by linarith)).2
  rw [show (2 : ℝ) - (2 + p) = -p by ring] at hi
  exact hi

lemma envelope_bound {p M : ℝ} (hM : 0 ≤ M)
    {g : Torus3 × Vec3 → ℝ}
    (hb : weightedSupENN3D p g ≤ ENNReal.ofReal M) :
    ∀ᵐ z ∂volume, ‖g z‖ ≤ M * ang z.2 ^ (-p) := by
  filter_upwards [c_ae_bound hM hb] with z hz
  rw [Real.norm_eq_abs]
  exact core_weight_unwrap hz

lemma envelope_int {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g)
    (hb : weightedSupENN3D p g ≤ ENNReal.ofReal M) :
    Integrable g volume :=
  ((envelope_integrable hp).const_mul M).mono' hg.aestronglyMeasurable (envelope_bound hM hb)

/-- Weighted compactness with convergence for all bounded measurable tests.
The pointwise bound on the limit is useful when taking a spatial average. -/
lemma spatial_subsequence {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M)
    (g : ℕ → Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n)) (hn : ∀ n z, 0 ≤ g n z)
    (hb : ∀ n, weightedSupENN3D p (g n) ≤ ENNReal.ofReal M)
    (hm : ∀ n, m0 ≤ mass3D (g n)) :
    ∃ (σ : ℕ → ℕ) (f : Torus3 × Vec3 → ℝ),
      StrictMono σ ∧ Measurable f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ M * ang z.2 ^ (-p)) ∧
      Integrable f volume ∧ m0 ≤ mass3D f ∧
      ∀ φ : Torus3 × Vec3 → ℝ, Measurable φ → ∀ C : ℝ, (∀ z, ‖φ z‖ ≤ C) →
        Tendsto (fun n => ∫ z, g (σ n) z * φ z) atTop (𝓝 (∫ z, f z * φ z)) := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  let w := fun z : Torus3 × Vec3 => ang z.2 ^ (-p)
  have hw : Measurable w := (c_ang_meas.comp measurable_snd).pow_const _
  have hwi : Integrable w volume := envelope_integrable hp
  have hwn (z) : 0 ≤ w z := Real.rpow_nonneg (ang_pos _).le _
  let h : ℕ → Torus3 × Vec3 → ℝ := fun n z => min M (ang z.2 ^ p * g n z)
  have hhm (n : ℕ) : Measurable (h n) :=
    measurable_const.min (((c_ang_meas.comp measurable_snd).pow_const _).mul (hg n))
  have hhb (n : ℕ) (z) : 0 ≤ h n z ∧ h n z ≤ M :=
    ⟨le_min hM.le (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (hn n z)),min_le_left _ _⟩
  have he (n) : (fun z => h n z * w z) =ᵐ[volume] g n := by
    filter_upwards [c_ae_bound hM.le (hb n)] with z hz
    rw [abs_of_nonneg (hn n z)] at hz
    change min M (ang z.2 ^ p * g n z) * ang z.2 ^ (-p) = g n z
    rw [min_eq_right hz,mul_right_comm,← Real.rpow_add (ang_pos _),
      add_neg_cancel,Real.rpow_zero,one_mul]
  obtain ⟨σ,H,hσ,hHm,hHb,hweak⟩ :=
    weak_star (μ := (volume : Measure (Torus3 × Vec3))) hM.le h hhm hhb
  let f := fun z => H z * w z
  have hfi : Integrable f volume := ps_bdd_mul hHm hwi (C := M) (by
    intro z
    rw [Real.norm_of_nonneg (hHb z).1]
    exact (hHb z).2)
  refine ⟨σ,f,hσ,hHm.mul hw,fun z => ⟨mul_nonneg (hHb z).1 (hwn z),
    mul_le_mul_of_nonneg_right (hHb z).2 (hwn z)⟩,hfi,?_,?_⟩
  · apply ge_of_tendsto (hweak w hwi)
    filter_upwards with n
    rw [integral_congr_ae (he (σ n))]
    exact hm (σ n)
  intro φ hφ C hC
  have hi := ps_bdd_mul hφ hwi hC
  have ht := hweak _ hi
  have heq : (∫ z, H z * (φ z * w z)) = (∫ z, f z * φ z) := by
    apply integral_congr_ae
    filter_upwards with z
    unfold f
    ring
  rw [heq] at ht
  refine ht.congr' ?_
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [he (σ n)] with z hz
  rw [← hz]
  ring

end BoltzmannRelaxation.PartII
