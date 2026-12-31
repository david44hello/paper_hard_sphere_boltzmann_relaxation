-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TubeAverage
public import BoltzmannRelaxation.Proofs.CoverPeriods
public import BoltzmannRelaxation.Proofs.PlanarGood
import all BoltzmannRelaxation.Proofs.PlanarGood
import all BoltzmannRelaxation.Proofs.PlanarSubseq

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1700000 in
lemma transverse_limit {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M)
    {k : ℕ → ℕ} (hk : ∀ n, 0 < k n) (ht : Tendsto k atTop atTop)
    (g : ℕ → Torus3 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n)) (hn : ∀ n z, 0 ≤ g n z)
    (hb : ∀ n, weightedSupENN3D p (g n) ≤ ENNReal.ofReal M)
    (hm : ∀ n, m0 ≤ mass3D (g n))
    (hper : ∀ n y, k n • y = (0:Torus3) → ∀ z, g n (z.1+side y,z.2) = g n z) :
    ∃ (σ : ℕ → ℕ) (a : Torus1 × Vec3 → ℝ),
      StrictMono σ ∧ Measurable a ∧ (∀ z, 0 ≤ a z) ∧
      weightedSupENN1D p a ≤ ENNReal.ofReal M ∧ m0 ≤ mass1D a ∧
      WeakTo (fun n => g (σ n)) (liftPlanar a) := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
  obtain ⟨σ,f,hσ,hf,hb',hi,hm',hw⟩ := spatial_subsequence hp hM g hg hn hb hm
  let a := transverseAverage f
  have ha : Measurable a := transverse_average_meas hf
  have hAn (z : Torus1 × Vec3) : 0 ≤ a z := integral_nonneg fun y => (hb' _).1
  have hAb (z : Torus1 × Vec3) : a z ≤ M * ang z.2 ^ (-p) := by
    let G := fun y : Torus3 => f ((fun i => if i = 0 then z.1 else y i),z.2)
    have hu : ∀ y : Torus3, ‖G y‖ ≤ M * ang z.2 ^ (-p) := by
      intro y
      unfold G
      rw [Real.norm_of_nonneg (hb' _).1]
      exact (hb' _).2
    have h := norm_integral_le_of_norm_le
      (integrable_const (μ := (volume : Measure Torus3)) (M * ang z.2 ^ (-p)))
      (ae_of_all _ hu)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,G,a,transverseAverage] using h)
  have hab : weightedSupENN1D p a ≤ ENNReal.ofReal M := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with z
    apply ENNReal.ofReal_le_ofReal
    change ang z.2 ^ p * |a z| ≤ M
    rw [abs_of_nonneg (hAn _)]
    apply (mul_le_mul_of_nonneg_left (hAb z) (Real.rpow_nonneg (ang_pos _).le p)).trans
    rw [mul_left_comm,← Real.rpow_add (ang_pos _),add_neg_cancel,Real.rpow_zero,mul_one]
  have ham : m0 ≤ mass1D a := by
    have hav := tube_average (φ := fun _ => 1) hp hM.le hf hb' measurable_const (C := 1)
      (fun z => by simp)
    have he : mass3D f = mass3D (liftPlanar a) := by
      simpa [mass3D,a] using hav
    exact hm'.trans_eq (he.trans (lift_integral ha))
  refine ⟨σ,a,hσ,ha,hAn,hab,ham,?_⟩
  intro φ hφ hs
  obtain ⟨C,hC⟩ := ps_test_bound hφ hs
  have hside : Continuous side := by
    apply continuous_pi
    intro i
    by_cases h : i = 0
    · simp only [side,if_pos h]
      exact continuous_const
    · simp only [side,if_neg h]
      exact continuous_apply i
  have heq (y : Torus3) :
      (∫ z : Torus3 × Vec3, f z * φ (z.1+side y,z.2)) = ∫ z, f z * φ z := by
    obtain ⟨d,hz,hd⟩ := cover_periods (k := fun n => k (σ n)) (fun n => hk (σ n))
      (ht.comp hσ.tendsto_atTop) y
    exact limiting_period hp hM.le (fun n => g (σ n)) (fun n => hg (σ n))
      (fun n => hb (σ n)) hw (fun n => side (d n)) ((hside.tendsto _).comp hd) (fun n => hper _ _ (hz n)) hφ hs
  have he : (∫ z, f z * φ z) = ∫ z, liftPlanar a z * φ z := by
    have hav := tube_average hp hM.le hf hb' hφ.measurable hC
    simp_rw [heq] at hav
    simpa [a] using hav
  have hlim := hw _ hφ.measurable C hC
  rw [he] at hlim
  have hh := hlim.sub (tendsto_const_nhds (x := ∫ z, liftPlanar a z * φ z))
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards with n
  have hni : Integrable (fun z => g (σ n) z * φ z) volume := by
    simpa only [mul_comm] using ps_bdd_mul hφ.measurable
      (envelope_int hp hM.le (hg (σ n)) (hb (σ n))) hC
  have hai : Integrable (fun z => liftPlanar a z * φ z) volume := by
    have hma : Measurable (liftPlanar a) := ha.comp c_projection.measurable
    simpa only [mul_comm] using ps_bdd_mul hφ.measurable
      (envelope_int hp hM.le hma (c_lift_bound hab)) hC
  rw [← integral_sub hni hai]
  apply integral_congr_ae
  filter_upwards with z
  exact (sub_mul _ _ _).symm



end BoltzmannRelaxation.PartII
