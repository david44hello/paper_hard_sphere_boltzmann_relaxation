-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Covering of the unit three-torus that leaves velocity unchanged. -/
def cover (k : ℕ) (z : Torus3 × Vec3) : Torus3 × Vec3 := (k • z.1, z.2)

noncomputable def magnify (k : ℕ) (g : Torus3 × Vec3 → ℝ) (z : Torus3 × Vec3) : ℝ :=
  (k:ℝ) * g (cover k z)

lemma cover_mp {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (cover k) (volume : Measure (Torus3 × Vec3)) volume := by
  have h : MeasurePreserving (fun x : Torus1 => k • x) volume volume := by
    simpa only [natCast_zsmul] using
      Measure.measurePreserving_zsmul (volume : Measure Torus1) (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0)
  have h' : MeasurePreserving (fun x : Torus3 => k • x) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => (volume : Measure Torus1))
      (fun _ : Fin 3 => (volume : Measure Torus1)) (f := fun _ x => k • x) (fun _ => h)
  exact h'.prod (MeasurePreserving.id (volume : Measure Vec3))

lemma cover_shift (k : ℕ) (s : ℝ) (z : Torus3 × Vec3) :
    cover k (shift3D s z) = shift3D (k*s) (cover k z) := by
  refine Prod.ext ?_ rfl
  funext i
  change k • (z.1 i + ((s*z.2 i : ℝ) : Torus1)) =
      k • z.1 i + (((k:ℝ)*s*z.2 i : ℝ) : Torus1)
  rw [smul_add,← AddCircle.coe_nsmul, nsmul_eq_mul, mul_assoc]

lemma cover_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → E} (hg : Measurable g) :
    (∫ z, g (cover k z)) = ∫ z, g z := by
  have he := integral_map (cover_mp hk).measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := Measure.map (cover k) volume))
  rw [(cover_mp hk).map_eq] at he
  exact he.symm

lemma cover_sup (p : ℝ) {k : ℕ} (hk : 0 < k)
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    weightedSupENN3D p (magnify k g) =
      ENNReal.ofReal k * weightedSupENN3D p g := by
  let w := fun z : Torus3 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |g z|)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (((c_ang_meas.comp measurable_snd).pow_const _).mul (continuous_abs.measurable.comp hg))
  have he : essSup w volume = essSup (w ∘ cover k) volume := by
    conv_lhs => rw [← (cover_mp hk).map_eq]
    exact essSup_map_measure hw.aemeasurable (cover_mp hk).measurable.aemeasurable
  change _ = _ * essSup w volume
  rw [he, ← ENNReal.essSup_const_mul]
  unfold weightedSupENN3D
  apply congrArg (fun a : Torus3 × Vec3 → ℝ≥0∞ => essSup a volume)
  funext z
  simp only [w, Function.comp_apply, magnify,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  rw [mul_left_comm,ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  rfl

lemma cover_mass {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    mass3D (magnify k g) = k * mass3D g := by
  unfold mass3D magnify
  rw [integral_const_mul,cover_integral hk hg]

lemma cover_moments {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → ℝ} (hg : Measurable g)
    {m θ : ℝ} {u : Vec3} (hx : HasMoments3D (magnify k g) m u θ) :
    HasMoments3D g (m/k) u θ := by
  have hk' : 0 < (k:ℝ) := by positivity
  have he : energy3D (magnify k g) = k * energy3D g := by
    unfold energy3D
    have h := cover_integral hk (g := fun z => ‖z.2‖ ^ 2 * g z) ((measurable_snd.norm.pow_const 2).mul hg)
    rw [← h,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
  have hp : momentum3D (magnify k g) = (k:ℝ) • momentum3D g := by
    unfold momentum3D
    have h := cover_integral hk (g := fun z => g z • z.2) (hg.smul measurable_snd)
    rw [← h,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_smul _ _ _)
  refine ⟨div_pos hx.hm0 hk',hx.htemp,?_,?_,?_⟩
  · exact (eq_div_iff hk'.ne').mpr
      ((mul_comm _ _).trans ((cover_mass hk hg).symm.trans hx.eq_mass))
  · have h := congrArg (fun v : Vec3 => (k:ℝ)⁻¹ • v) (hp.symm.trans hx.eq_momentum)
    simpa only [inv_smul_smul₀ hk'.ne',smul_smul,div_eq_inv_mul] using h
  · have h := he.symm.trans hx.eq_energy
    field_simp
    linarith only [h]

end BoltzmannRelaxation.PartII
