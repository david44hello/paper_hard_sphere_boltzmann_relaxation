-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.BoundedDiagonal
import all BoltzmannRelaxation.Proofs.BoundedDiagonal
import all BoltzmannRelaxation.Proofs.WeakTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology



set_option maxHeartbeats 1800000

private abbrev CrossSection := Fin 2 → Torus1
private abbrev PlanarPhase := ℝ × Torus1 × Vec3
private noncomputable abbrev stripMeasure : Measure PlanarPhase :=
  (volume.restrict (Ioo (0:ℝ) 1)).prod volume

private noncomputable def splitTransverse :
    (ℝ × Torus3 × Vec3) ≃ᵐ (PlanarPhase × CrossSection) :=
  let split : Torus3 ≃ᵐ Torus1 × CrossSection :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Torus1) 0
  let phase : (Torus3 × Vec3) ≃ᵐ ((Torus1 × Vec3) × CrossSection) :=
    (split.prodCongr (.refl Vec3)).trans <|
      MeasurableEquiv.prodAssoc.trans <|
        ((MeasurableEquiv.refl Torus1).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm
  ((MeasurableEquiv.refl ℝ).prodCongr phase).trans MeasurableEquiv.prodAssoc.symm

private lemma split_preserves :
    MeasurePreserving splitTransverse stMeasure (stripMeasure.prod volume) := by
  have hs : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Torus1) 0)
      (volume : Measure Torus3) ((volume : Measure Torus1).prod (volume : Measure CrossSection)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Torus1) 0
  have h1 := hs.prod (MeasurePreserving.id (volume : Measure Vec3))
  have h2 := measurePreserving_prodAssoc (volume : Measure Torus1)
    (volume : Measure CrossSection) (volume : Measure Vec3)
  have h3 := (MeasurePreserving.id (volume : Measure Torus1)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure CrossSection)) (ν := (volume : Measure Vec3)))
  have h4 := (measurePreserving_prodAssoc (volume : Measure Torus1)
    (volume : Measure Vec3) (volume : Measure CrossSection)).symm
  have h5 := (MeasurePreserving.id (volume.restrict (Ioo (0:ℝ) 1))).prod
    (h4.comp (h3.comp (h2.comp h1)))
  exact (measurePreserving_prodAssoc (volume.restrict (Ioo (0:ℝ) 1))
    (volume : Measure (Torus1 × Vec3)) (volume : Measure CrossSection)).symm.comp h5

private lemma split_integral {ψ : ℝ × Torus3 × Vec3 → ℝ} (hψ : Integrable ψ stMeasure)
    {f : PlanarPhase → ℝ} {W : ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ W) :
    (∫ z : ℝ × Torus3 × Vec3, f (z.1,z.2.1 0,z.2.2) * ψ z ∂stMeasure) =
      ∫ z, f z * (∫ y : CrossSection, ψ (splitTransverse.symm (z,y))) ∂stripMeasure := by
  let u := fun z : PlanarPhase × CrossSection => f z.1 * ψ (splitTransverse.symm z)
  have hi : Integrable u (stripMeasure.prod volume) :=
    (weak_test_mul (hf.comp measurable_fst) (Eventually.of_forall fun z => hb z.1)
      (split_preserves.symm.integrable_comp_of_integrable hψ)).1
  trans ∫ z, u z ∂(stripMeasure.prod volume)
  · rw [← split_preserves.integral_comp splitTransverse.measurableEmbedding u]
    simp only [u,MeasurableEquiv.symm_apply_apply]
    rfl
  · rw [integral_prod u hi]
    simp only [u, ← integral_const_mul]

private lemma lift_weak_zero {W : ℝ} (f : ℕ → PlanarPhase → ℝ)
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n z, |f n z| ≤ W)
    (hw : ∀ ψ : PlanarPhase → ℝ, Integrable ψ stripMeasure →
      Tendsto (fun n => ∫ z, f n z * ψ z ∂stripMeasure) atTop (𝓝 0))
    (ψ : ℝ × Torus3 × Vec3 → ℝ) (hψ : Integrable ψ stMeasure) :
    Tendsto (fun n => ∫ z : ℝ × Torus3 × Vec3,
      f n (z.1,z.2.1 0,z.2.2) * ψ z ∂stMeasure) atTop (𝓝 0) := by
  have hu := (split_preserves.symm.integrable_comp_of_integrable hψ).integral_prod_left
  exact (hw _ hu).congr' (Eventually.of_forall fun n =>
    (split_integral hψ (hm n) (hb n)).symm)

private lemma planar_bound {W : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : ∀ t z, 0 ≤ f t z ∧ f t z ≤ W) (z : PlanarPhase) :
    |Function.uncurry f z| ≤ W := by
  change |f z.1 z.2| ≤ W
  rw [abs_of_nonneg (hf z.1 z.2).1]
  exact (hf z.1 z.2).2

private lemma planar_moment {W : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) (hb : ∀ t z, 0 ≤ f t z ∧ f t z ≤ W)
    {φ : Vec3 → ℝ} (hi : Integrable φ) (t : ℝ) (x : Torus1) :
    Integrable (fun v => f t (x,v) * φ v) := by
  refine (weak_test_mul (B := W) (d := fun v => f t (x,v)) ?_ ?_ hi).1
  · exact hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  · exact Eventually.of_forall fun v => planar_bound hb (t,x,v)

private lemma planar_moment_meas {f : ℝ → Torus1 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) {φ : Vec3 → ℝ} (hφ : Continuous φ) :
    Measurable (fun tx : ℝ × Torus1 => ∫ v, f tx.1 (tx.2,v) * φ v) := by
  have h : Measurable (fun z : (ℝ × Torus1) × Vec3 => f z.1.1 (z.1.2,z.2) * φ z.2) :=
    (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      (hφ.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable



private lemma planar_size {W : ℝ} {φ : Vec3 → ℝ} (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (g : ℕ → ℝ → Torus1 × Vec3 → ℝ)
    (hb : ∀ n t z, 0 ≤ g n t z ∧ g n t z ≤ W) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n in atTop,
      momentSize 1 φ (fun t => liftPlanar (g n t)) ≤ B ∧
      momentSize 1 φ (fun _ _ => 0) ≤ B := by
  have hi : Integrable (fun v => (W * φ v)^2) := by
    apply (show Continuous (fun v => (W * φ v)^2) by fun_prop).integrable_of_hasCompactSupport
    simp only [sq]
    exact HasCompactSupport.mul_right (HasCompactSupport.mul_left (f := fun _ => W) hcs)
  have hf := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at hf
  refine ⟨_,hf,Eventually.of_forall fun n => ⟨size_of_bound zero_lt_one hφ _ ?_,?_⟩⟩
  · exact fun t _ => Eventually.of_forall fun z => planar_bound (hb n) (t,z.1 0,z.2)
  · simp [momentSize]

private lemma planar_integrable {W : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) (hb : ∀ t z, 0 ≤ f t z ∧ f t z ≤ W)
    {φ : Vec3 → ℝ} (hi : Integrable φ) :
    Integrable (fun tx : ℝ × Torus3 => ∫ v, f tx.1 (tx.2 0,v) * φ v) txMeasure := by
  let : IsFiniteMeasure txMeasure := ⟨txMeasure_univ.trans_lt ENNReal.one_lt_top⟩
  have h : Measurable (fun z : (ℝ × Torus3) × Vec3 => f z.1.1 (z.1.2 0,z.2)) :=
    hm.comp (measurable_fst.fst.prodMk (((measurable_pi_apply 0).comp measurable_fst.snd).prodMk
      measurable_snd))
  exact (weak_test_mul h (Eventually.of_forall fun z => planar_bound hb (z.1.1,z.1.2 0,z.2))
    (hi.comp_snd txMeasure)).1.integral_prod_left

private lemma planar_weak {W : ℝ} {g : ℕ → ℝ → Torus1 × Vec3 → ℝ}
    {G : ℝ → Torus1 × Vec3 → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (g n))) (hM : Measurable (Function.uncurry G))
    (hb : ∀ n t z, 0 ≤ g n t z ∧ g n t z ≤ W) (hB : ∀ t z, 0 ≤ G t z ∧ G t z ≤ W)
    (hw : ∀ ψ : PlanarPhase → ℝ, Integrable ψ stripMeasure →
      Tendsto (fun n => ∫ z, g n z.1 z.2 * ψ z ∂stripMeasure) atTop
        (𝓝 (∫ z, G z.1 z.2 * ψ z ∂stripMeasure)))
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (ψ : ℝ × Torus3 → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun n => ∫ x : ℝ × Torus3, ψ x *
      (∫ v, (g n x.1 (x.2 0,v) - G x.1 (x.2 0,v)) * φ v) ∂txMeasure) atTop (𝓝 0) := by
  let d := fun n (z : PlanarPhase) => g n z.1 z.2 - G z.1 z.2
  have hd (n : ℕ) : Measurable (d n) := (hm n).sub hM
  have hbd (n : ℕ) (z : PlanarPhase) : |d n z| ≤ W + W :=
    (abs_sub _ _).trans (add_le_add (planar_bound (hb n) z) (planar_bound hB z))
  have hwd (u : PlanarPhase → ℝ) (hu : Integrable u stripMeasure) :
      Tendsto (fun n => ∫ z, d n z * u z ∂stripMeasure) atTop (𝓝 0) := by
    have h := (hw u hu).sub_const (∫ z, G z.1 z.2 * u z ∂stripMeasure)
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [d, sub_mul]
    exact (integral_sub
      (weak_test_mul (hm n) (Eventually.of_forall (planar_bound (hb n))) hu).1
      (weak_test_mul hM (Eventually.of_forall (planar_bound hB)) hu).1).symm
  let f := fun n t (z : Torus3 × Vec3) => d n (t,z.1 0,z.2)
  have hl (n : ℕ) : Measurable (Function.uncurry (f n)) := (hd n).comp
    (measurable_fst.prodMk (c_projection.measurable.comp measurable_snd))
  have hu := weak_scalar (T := 1) (B := W + W) zero_lt_one hl
    (fun n t _ => Eventually.of_forall fun z => hbd n (t,z.1 0,z.2))
    (by simpa only [one_mul] using lift_weak_zero d hd hbd hwd) hφ hcs ψ hψ
  simpa only [one_mul] using hu


/-- The free-transport estimate on the circle follows from fixed-speed
averaging on the three-torus. The two unused coordinates have mass one. -/
theorem planar_averaging (hav : GLPSFixedMoments) : GLPSPlanar := by
  intro W _ g G hm hM hb hB he hw φ χ hφ hcs hc ht
  let F := fun n t => liftPlanar (g n t)
  have hl (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    (hm n).comp (measurable_fst.prodMk (c_projection.measurable.comp measurable_snd))
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hcs
  let H := fun tx : ℝ × Torus3 => ∫ v, G tx.1 (tx.2 0,v) * φ v
  have hshift (t : ℝ) (z : Torus3 × Vec3) :
      ((diagonalShift (fun _ => 1) t z).1 0, z.2) = shift1D t (z.1 0,z.2) := by
    simp only [diagonalShift,shift1D,one_mul]
  have he' (n : ℕ) : ∀ᵐ z ∂volume, ∀ t ∈ Icc (0:ℝ) 1,
      IntervalIntegrable (fun _ => (0:ℝ)) volume 0 t ∧
      F n t (diagonalShift (fun _ => 1) t z) = F n 0 z + ∫ _s in (0:ℝ)..t, (0:ℝ) := by
    filter_upwards [c_projection.quasiMeasurePreserving.ae (he n)] with z hz
    intro t h
    refine ⟨intervalIntegrable_const, ?_⟩
    simp only [F,liftPlanar,show (diagonalShift (fun _ => 1) t z).2 = z.2 from rfl,
      hshift, intervalIntegral.integral_zero, add_zero]
    exact hz t h
  have hr (n : ℕ) (x : ℝ × Torus1) :
      (∫ v, (g n x.1 (x.2,v) - G x.1 (x.2,v)) * φ v) =
      (∫ v, g n x.1 (x.2,v) * φ v) - ∫ v, G x.1 (x.2,v) * φ v := by
    simp only [sub_mul]
    exact integral_sub (planar_moment (hm n) (hb n) hi _ _) (planar_moment hM hB hi _ _)
  have hw' : ∀ ψ : PlanarPhase → ℝ, Integrable ψ stripMeasure →
      Tendsto (fun n => ∫ z, g n z.1 z.2 * ψ z ∂stripMeasure) atTop
        (𝓝 (∫ z, G z.1 z.2 * ψ z ∂stripMeasure)) := by
    unfold stripMeasure
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hw
  have hweak (ψ : ℝ × Torus3 → ℝ) (hψ : Continuous ψ) := planar_weak hm hM hb hB hw' hφ hcs ψ hψ
  have step (n : ℕ) (x : ℝ × Torus3) :
      (∫ v, F n (1*x.1) (x.2,v) * φ v) - H x =
      ∫ v, (g n x.1 (x.2 0,v) - G x.1 (x.2 0,v)) * φ v := by
    rw [one_mul]
    exact (hr n (x.1,x.2 0)).symm
  have hh := (diagonal_moments hav (d := fun _ _ => 1)
    (fun _ _ => ⟨le_rfl,by norm_num⟩) zero_lt_one F (fun _ _ _ => 0) hl
    (fun _ => measurable_const) he' hφ hcs (planar_size hφ hcs g hb)
    H (planar_integrable hM hB hi) (by simpa only [step] using hweak) χ hc ht).2
  let : IsProbabilityMeasure (volume : Measure Torus1) := ⟨by simp [Torus1]⟩
  have hmp : MeasurePreserving (fun x : ℝ × Torus3 => (x.1,x.2 0)) txMeasure
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure Torus1)) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure Torus1)) 0)
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [step]
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  let u := fun x : ℝ × Torus1 => ENNReal.ofReal (|χ x.1| *
      |∫ v, (g n x.1 (x.2,v) - G x.1 (x.2,v)) * φ v|)
  have hu : Measurable u := by
    simp only [u,hr]
    exact ((continuous_abs.measurable.comp (hc.continuous.measurable.comp measurable_fst)).mul
      (continuous_abs.measurable.comp ((planar_moment_meas (hm n) hφ).sub
        (planar_moment_meas hM hφ)))).ennreal_ofReal
  exact hmp.lintegral_comp hu


end BoltzmannRelaxation.PartII
