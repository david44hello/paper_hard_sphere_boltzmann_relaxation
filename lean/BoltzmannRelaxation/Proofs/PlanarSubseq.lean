-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.WeakCompact
public import BoltzmannRelaxation.Proofs.WeakDefs
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Near

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma ps_snd_integrable {X : Type*} [MeasureSpace X]
    [IsFiniteMeasure (volume : Measure X)]
    {w : Vec3 → ℝ} (hw : Measurable w) (hi : Integrable w volume) :
    Integrable (fun z : X × Vec3 => w z.2) volume := by
  have hm : Measurable (fun z : X × Vec3 => w z.2) :=
    hw.comp measurable_snd
  change Integrable (fun z : X × Vec3 => w z.2)
    ((volume : Measure X).prod (volume : Measure Vec3))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  exact ⟨ae_of_all _ fun _ => hi, integrable_const (∫ v, ‖w v‖)⟩

private lemma ps_bdd_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} {C : ℝ}
    (ha : Measurable a) (hi : Integrable b μ) (hb : ∀ x, ‖a x‖ ≤ C) :
    Integrable (fun x => a x * b x) μ := by
  refine (hi.norm.const_mul C).mono'
    (ha.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖a x * b x‖ ≤ C * ‖b x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private lemma ps_prod_snd {X : Type*} [MeasureSpace X]
    [IsFiniteMeasure (volume : Measure X)]
    {F : X × Vec3 → ℝ} (hi : Integrable F volume) :
    (∫ z, F z) = ∫ v : Vec3, ∫ x : X, F (x, v) := by
  exact integral_prod_symm (μ := (volume : Measure X))
    (ν := (volume : Measure Vec3)) F hi

private lemma ps_swap {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [IsFiniteMeasure (volume : Measure X)]
    [IsFiniteMeasure (volume : Measure Y)]
    (F : X → Y → ℝ) (hm : Measurable (Function.uncurry F))
    {C : ℝ} (hb : ∀ x y, ‖F x y‖ ≤ C) :
    (∫ x, ∫ y, F x y) = ∫ y, ∫ x, F x y := by
  have hi : Integrable (Function.uncurry F)
      ((volume : Measure X).prod (volume : Measure Y)) := by
    refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => hb z.1 z.2
  exact (integral_prod (Function.uncurry F) hi).symm.trans
    (integral_prod_symm (Function.uncurry F) hi)

private def ps_replace (x : Torus3) (y : Torus1) : Torus3 :=
  (fun _ : Fin 3 => -x 0 + y) + x

private lemma ps_replace_zero (x : Torus3) (y : Torus1) :
    ps_replace x y 0 = y := by
  change (-x 0 + y) + x 0 = y
  rw [add_comm (-x 0), add_assoc, neg_add_cancel, add_zero]

private lemma ps_replace_cont {X : Type*} [TopologicalSpace X]
    {x : X → Torus3} {y : X → Torus1}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => ps_replace (x z) (y z)) := by
  apply continuous_pi
  intro i
  change Continuous (fun z => (-x z 0 + y z) + x z i)
  exact (((continuous_apply (0 : Fin 3)).comp hx).neg.add hy).add
    ((continuous_apply i).comp hx)

set_option maxHeartbeats 800000 in
private lemma ps_average {F : Torus3 → ℝ} {C : ℝ}
    (hm : Measurable F) (hb : ∀ x, ‖F x‖ ≤ C) :
    (∫ x, F x) = ∫ y : Torus1, ∫ x : Torus3, F (ps_replace x y) := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) :=
    ⟨by simp [Torus1]⟩
  letI : IsProbabilityMeasure (volume : Measure Torus3) :=
    ⟨c_torus_volume⟩
  have hs : Continuous (fun z : Torus1 × Torus3 =>
      (fun _ : Fin 3 => z.1) + z.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : Torus1 × Torus3 => z.1 + z.2 i)
    fun_prop
  have hr : Continuous (fun z : Torus3 × Torus1 =>
      ps_replace z.1 z.2) :=
    ps_replace_cont continuous_fst continuous_snd
  have ht (y : Torus1) :
      (∫ x : Torus3, F ((fun _ : Fin 3 => y) + x)) = ∫ x, F x :=
    integral_add_left_eq_self F (fun _ : Fin 3 => y)
  have hu (x : Torus3) :
      (∫ y : Torus1, F (ps_replace x y)) =
        ∫ y : Torus1, F ((fun _ : Fin 3 => y) + x) :=
    integral_add_left_eq_self
      (fun y : Torus1 => F ((fun _ : Fin 3 => y) + x)) (-x 0)
  calc
    (∫ x, F x) =
        ∫ y : Torus1, ∫ x : Torus3, F ((fun _ : Fin 3 => y) + x) := by
          simp [ht, Measure.real]
    _ = ∫ x : Torus3, ∫ y : Torus1, F ((fun _ : Fin 3 => y) + x) :=
      ps_swap (fun (y : Torus1) (x : Torus3) =>
        F ((fun _ : Fin 3 => y) + x))
        (hm.comp hs.measurable) (fun _ _ => hb _)
    _ = ∫ x : Torus3, ∫ y : Torus1, F (ps_replace x y) := by
      exact integral_congr_ae (ae_of_all _ fun x => (hu x).symm)
    _ = ∫ y : Torus1, ∫ x : Torus3, F (ps_replace x y) :=
      ps_swap (fun (x : Torus3) (y : Torus1) => F (ps_replace x y))
        (hm.comp hr.measurable) (fun _ _ => hb _)

private lemma ps_test_bound {φ : Torus3 × Vec3 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C := by
  have hk : IsCompact (tsupport φ) := hc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : φ z = 0
  · simp [hz]
  · have hz' : z ∈ Function.support φ := hz
    exact (hC z (subset_closure hz')).trans (le_max_left _ _)

private noncomputable def ps_avg (φ : Torus3 × Vec3 → ℝ)
    (z : Torus1 × Vec3) : ℝ :=
  ∫ x : Torus3, φ (ps_replace x z.1, z.2)

private lemma ps_avg_meas {φ : Torus3 × Vec3 → ℝ}
    (hφ : Continuous φ) :
    Measurable (ps_avg φ) := by
  have hr : Continuous (fun z : (Torus1 × Vec3) × Torus3 =>
      ps_replace z.2 z.1.1) := by
    apply ps_replace_cont <;> fun_prop
  have ht : Continuous (fun z : (Torus1 × Vec3) × Torus3 =>
      (ps_replace z.2 z.1.1, z.1.2)) :=
    hr.prodMk (continuous_snd.comp continuous_fst)
  exact c_integral_meas (X := Torus1 × Vec3) (volume : Measure Torus3)
    (g := fun z => φ (ps_replace z.2 z.1.1, z.1.2))
    (hφ.comp ht).measurable

private lemma ps_avg_bound {φ : Torus3 × Vec3 → ℝ} {C : ℝ}
    (hφ : Continuous φ) (hC : ∀ z, ‖φ z‖ ≤ C)
    (z : Torus1 × Vec3) :
    ‖ps_avg φ z‖ ≤ C := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) :=
    ⟨c_torus_volume⟩
  have hr : Continuous (fun x : Torus3 => ps_replace x z.1) :=
    ps_replace_cont continuous_id continuous_const
  have ht : Continuous (fun x : Torus3 => φ (ps_replace x z.1, z.2)) :=
    hφ.comp (hr.prodMk continuous_const)
  have hi : Integrable (fun x : Torus3 => φ (ps_replace x z.1, z.2)) volume := by
    refine (integrable_const C).mono' ht.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => hC _
  unfold ps_avg
  calc
    ‖∫ x : Torus3, φ (ps_replace x z.1, z.2)‖ ≤
        ∫ x : Torus3, ‖φ (ps_replace x z.1, z.2)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _x : Torus3, C :=
      integral_mono hi.norm (integrable_const C) (fun x => hC _)
    _ = C := by simp [Measure.real]

set_option maxHeartbeats 1000000 in
private lemma ps_test {M : ℝ} (hM : 0 ≤ M)
    {w : Vec3 → ℝ} (hw : Measurable w) (hi : Integrable w volume)
    {φ : Torus3 × Vec3 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ ψ : Torus1 × Vec3 → ℝ, Integrable ψ volume ∧
      ∀ a : Torus1 × Vec3 → ℝ, Measurable a → (∀ z, ‖a z‖ ≤ M) →
        Integrable (fun z : Torus3 × Vec3 =>
          liftPlanar a z * (φ z * w z.2)) volume ∧
        (∫ z : Torus3 × Vec3, liftPlanar a z * (φ z * w z.2)) =
          ∫ z : Torus1 × Vec3, a z * ψ z := by
  letI : IsProbabilityMeasure (volume : Measure Torus3) :=
    ⟨c_torus_volume⟩
  obtain ⟨C, hC⟩ := ps_test_bound hφ hc
  let ψ : Torus1 × Vec3 → ℝ := fun z => ps_avg φ z * w z.2
  have hψ : Integrable ψ volume :=
    ps_bdd_mul (ps_avg_meas hφ)
      (ps_snd_integrable (X := Torus1) hw hi) (ps_avg_bound hφ hC)
  refine ⟨ψ, hψ, ?_⟩
  intro a ha hb
  have ham : Measurable (liftPlanar a) :=
    ha.comp c_projection.measurable
  have hab : ∀ z, ‖liftPlanar a z‖ ≤ M :=
    fun z => hb (z.1 0, z.2)
  have hfull : Integrable (fun z : Torus3 × Vec3 =>
      liftPlanar a z * (φ z * w z.2)) volume :=
    ps_bdd_mul ham
      (ps_bdd_mul hφ.measurable
        (ps_snd_integrable (X := Torus3) hw hi) hC) hab
  have hplane : Integrable (fun z : Torus1 × Vec3 => a z * ψ z) volume :=
    ps_bdd_mul ha hψ hb
  refine ⟨hfull, ?_⟩
  refine (ps_prod_snd hfull).trans (Eq.trans ?_ (ps_prod_snd hplane).symm)
  apply integral_congr_ae
  filter_upwards with v
  let F : Torus3 → ℝ :=
    fun x => a (x 0, v) * (φ (x, v) * w v)
  have hfm : Measurable F := by
    have h₁ : Measurable (fun x : Torus3 => (x 0, v)) := by fun_prop
    have h₂ : Measurable (fun x : Torus3 => (x, v)) := by fun_prop
    exact (ha.comp h₁).mul ((hφ.measurable.comp h₂).mul measurable_const)
  have hfb : ∀ x, ‖F x‖ ≤ M * (C * ‖w v‖) := by
    intro x
    change ‖a (x 0, v) * (φ (x, v) * w v)‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hb (x 0, v))
      (mul_le_mul_of_nonneg_right (hC (x, v)) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
  change (∫ x : Torus3, F x) =
    ∫ y : Torus1, a (y, v) * (ps_avg φ (y, v) * w v)
  refine (ps_average hfm hfb).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  simp only [F, ps_replace_zero, ps_avg, integral_const_mul, integral_mul_const]

private lemma ps_kernel {p : ℝ} (hp : 6 < p) :
    Integrable (fun v : Vec3 => ang v ^ (-p)) volume := by
  have hi := (c_kernel_aux (p := 2 + p) (by linarith)).1
  rw [show (2 : ℝ) - (2 + p) = -p by ring] at hi
  exact hi

private lemma ps_ae_clip {p M : ℝ} (hM : 0 ≤ M)
    {g : Torus1 × Vec3 → ℝ} (hn : ∀ z, 0 ≤ g z)
    (hb : weightedSupENN1D p g ≤ ENNReal.ofReal M) :
    (fun z : Torus1 × Vec3 =>
      min M (ang z.2 ^ p * g z) * ang z.2 ^ (-p)) =ᵐ[volume] g := by
  filter_upwards [c_ae_sup
    (fun z : Torus1 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |g z|))
    volume] with z hz
  have hle : ang z.2 ^ p * |g z| ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM).mp (hz.trans hb)
  rw [abs_of_nonneg (hn z)] at hle
  change min M (ang z.2 ^ p * g z) * ang z.2 ^ (-p) = g z
  rw [min_eq_right hle, mul_right_comm, ← Real.rpow_add (ang_pos z.2),
    add_neg_cancel, Real.rpow_zero, one_mul]

private lemma ps_limit_bound {p M : ℝ} {H : Torus1 × Vec3 → ℝ}
    (hH : ∀ z, 0 ≤ H z ∧ H z ≤ M) :
    weightedSupENN1D p (fun z => H z * ang z.2 ^ (-p)) ≤
      ENNReal.ofReal M := by
  unfold weightedSupENN1D
  refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
  filter_upwards with z
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ H z * ang z.2 ^ (-p) :=
    mul_nonneg (hH z).1 (Real.rpow_nonneg (ang_pos z.2).le _)
  change ang z.2 ^ p * |H z * ang z.2 ^ (-p)| ≤ M
  rw [abs_of_nonneg hn, mul_left_comm, ← Real.rpow_add (ang_pos z.2),
    add_neg_cancel, Real.rpow_zero, mul_one]
  exact (hH z).2

set_option maxHeartbeats 1600000 in
/-- In a bounded planar class of positive mass the weak limit can itself be chosen planar. -/
lemma planar_subseq {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0)
    (g : ℕ → Torus1 × Vec3 → ℝ)
    (hg : ∀ n, Measurable (g n)) (hn : ∀ n z, 0 ≤ g n z)
    (hb : ∀ n, weightedSupENN1D p (g n) ≤ ENNReal.ofReal M)
    (hm : ∀ n, m0 ≤ mass1D (g n)) :
    ∃ (σ : ℕ → ℕ) (f : Torus1 × Vec3 → ℝ),
      StrictMono σ ∧ Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      weightedSupENN1D p f ≤ ENNReal.ofReal M ∧ m0 ≤ mass1D f ∧
      WeakTo (fun n => liftPlanar (g (σ n))) (liftPlanar f) := by
  let w : Vec3 → ℝ := fun v => ang v ^ (-p)
  have hpw (q : ℝ) : Measurable (fun v : Vec3 => ang v ^ q) :=
    c_ang_meas.pow measurable_const
  have hw : Measurable w := hpw (-p)
  have hwi : Integrable w volume := ps_kernel hp
  have hwn (v : Vec3) : 0 ≤ w v :=
    Real.rpow_nonneg (ang_pos v).le _
  let h : ℕ → Torus1 × Vec3 → ℝ :=
    fun n z => min M (ang z.2 ^ p * g n z)
  have hhm (n : ℕ) : Measurable (h n) :=
    measurable_const.min (((hpw p).comp measurable_snd).mul (hg n))
  have hhb (n : ℕ) (z : Torus1 × Vec3) :
      0 ≤ h n z ∧ h n z ≤ M := by
    refine ⟨le_min hM.le ?_, min_le_left _ _⟩
    exact mul_nonneg (Real.rpow_nonneg (ang_pos z.2).le _) (hn n z)
  have hclip (n : ℕ) :
      (fun z : Torus1 × Vec3 => h n z * w z.2) =ᵐ[volume] g n :=
    ps_ae_clip hM.le (hn n) (hb n)
  obtain ⟨σ, H, hσ, hHm, hHb, hweak⟩ :=
    weak_star (μ := (volume : Measure (Torus1 × Vec3))) hM.le h hhm hhb
  let f : Torus1 × Vec3 → ℝ := fun z => H z * w z.2
  have hfm : Measurable f :=
    hHm.mul (hw.comp measurable_snd)
  have hfn (z : Torus1 × Vec3) : 0 ≤ f z :=
    mul_nonneg (hHb z).1 (hwn z.2)
  have hfb : weightedSupENN1D p f ≤ ENNReal.ofReal M :=
    ps_limit_bound (p := p) hHb
  have hmass : m0 ≤ mass1D f := by
    change m0 ≤ ∫ z : Torus1 × Vec3, H z * w z.2
    refine ge_of_tendsto
      (hweak (fun z => w z.2) (ps_snd_integrable (X := Torus1) hw hwi)) ?_
    filter_upwards with k
    rw [integral_congr_ae (hclip (σ k))]
    exact hm (σ k)
  refine ⟨σ, f, hσ, hfm, hfn, hfb, hmass, ?_⟩
  intro φ hφ hc
  obtain ⟨ψ, hψ, htest⟩ := ps_test hM.le hw hwi hφ hc
  have hnorm (n : ℕ) (z : Torus1 × Vec3) : ‖h n z‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hhb n z).1]
    exact (hhb n z).2
  have hHnorm (z : Torus1 × Vec3) : ‖H z‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hHb z).1]
    exact (hHb z).2
  obtain ⟨hHi, hHe⟩ := htest H hHm hHnorm
  have ht := (hweak ψ hψ).sub
    (tendsto_const_nhds (x := ∫ z : Torus1 × Vec3, H z * ψ z))
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards with k
  obtain ⟨hki, hke⟩ := htest (h (σ k)) (hhm (σ k)) (hnorm (σ k))
  change ((∫ z : Torus1 × Vec3, h (σ k) z * ψ z) -
      ∫ z : Torus1 × Vec3, H z * ψ z) =
    ∫ z : Torus3 × Vec3, (liftPlanar (g (σ k)) z - liftPlanar f z) * φ z
  rw [← hke, ← hHe, ← integral_sub hki hHi]
  have hclip' : ∀ᵐ y : Torus1 × Vec3 ∂volume,
      h (σ k) y * w y.2 = g (σ k) y :=
    hclip (σ k)
  have hfull : ∀ᵐ z : Torus3 × Vec3 ∂volume,
      liftPlanar (h (σ k)) z * w z.2 = liftPlanar (g (σ k)) z :=
    c_projection.quasiMeasurePreserving.ae hclip'
  apply integral_congr_ae
  filter_upwards [hfull] with z hz
  have hfz : liftPlanar f z = liftPlanar H z * w z.2 := rfl
  rw [← hz, hfz]
  ring

end BoltzmannRelaxation.PartII
