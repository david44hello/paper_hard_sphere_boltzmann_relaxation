-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.DiagonalAverage

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1200000

structure VelocityScale where
  d : Fin 3 → ℝ
  range : ∀ i, d i ∈ Icc (1:ℝ) 2

namespace VelocityScale

variable (a : VelocityScale)

lemma pos (i) : 0 < a.d i := zero_lt_one.trans_le (a.range i).1

noncomputable def J : ℝ := ∏ i, a.d i

lemma one_le_J : 1 ≤ a.J := by
  rw [J,Fin.prod_univ_three]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (a.range 0).1 (a.range 1).1) (a.range 2).1

lemma J_pos : 0 < a.J := zero_lt_one.trans_le a.one_le_J

noncomputable def D : Vec3 ≃ₗ[ℝ] Vec3 :=
  { toFun := fun v => WithLp.toLp 2 (fun i => a.d i * v i)
    invFun := fun v => WithLp.toLp 2 (fun i => v i / a.d i)
    map_add' := by intro x y; ext i; exact mul_add _ _ _
    map_smul' := by
      intro r x; ext i
      change a.d i * (r * x i) = r * (a.d i * x i)
      ring
    left_inv := fun v => by ext i; exact mul_div_cancel_left₀ (v i) (a.pos i).ne'
    right_inv := fun v => by ext i; exact mul_div_cancel₀ (v i) (a.pos i).ne' }

lemma norm_D (v : Vec3) : ‖a.D v‖ ≤ 2 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖a.d i * v i‖ ^ 2 ≤ _
  rw [norm_mul,mul_pow,Real.norm_of_nonneg (a.pos i).le]
  gcongr
  · exact (a.pos i).le
  · exact (a.range i).2

lemma det_inv : LinearMap.det (a.D.symm : Vec3 →ₗ[ℝ] Vec3) = a.J⁻¹ := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  rw [← LinearMap.det_conj _ e,← LinearMap.det_toMatrix']
  have he : LinearMap.toMatrix' ((e : Vec3 →ₗ[ℝ] _) ∘ₗ
      (a.D.symm : Vec3 →ₗ[ℝ] Vec3) ∘ₗ (e.symm : _ →ₗ[ℝ] Vec3)) =
      Matrix.diagonal (fun i => (a.d i)⁻¹) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change ((Pi.single j (1:ℝ) : Fin 3 → ℝ) i) / (a.d i) = _
    by_cases h : i = j <;> simp [h]
  rw [he, Matrix.det_diagonal,Finset.prod_inv_distrib]
  rfl

noncomputable def back : Vec3 ≃ᵐ Vec3 :=
  a.D.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

noncomputable def coord : Torus3 × Vec3 ≃ᵐ Torus3 × Vec3 :=
  (MeasurableEquiv.refl _).prodCongr a.back

lemma map_back : Measure.map a.back volume = ENNReal.ofReal a.J • (volume : Measure Vec3) := by
  change Measure.map (a.D.symm : Vec3 →ₗ[ℝ] Vec3) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume a.D.symm.isUnit_det'.ne_zero,
    a.det_inv,inv_inv,abs_of_pos a.J_pos]

lemma map_coord :
    Measure.map a.coord volume = ENNReal.ofReal a.J • (volume : Measure (Torus3 × Vec3)) := by
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map id a.back) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id a.back.measurable,Measure.map_id,
    a.map_back,Measure.prod_smul_right]

lemma coord_ae : QuasiMeasurePreserving a.coord volume volume :=
  ⟨a.coord.measurable.aemeasurable,by rw [a.map_coord]; intro s hs; simp [Measure.smul_apply,hs]⟩

lemma moment (h : Vec3 → ℝ) : (∫ v, h (a.back v) / a.J) = ∫ v, h v := by
  rw [integral_div,← integral_map_equiv a.back h,a.map_back,integral_smul_measure,
    ENNReal.toReal_ofReal a.J_pos.le,smul_eq_mul,mul_div_cancel_left₀ _ a.J_pos.ne']

lemma sq_bound (h : Torus3 × Vec3 → ℝ) :
    (∫⁻ z, ENNReal.ofReal ((h (a.coord z) / a.J)^2)) ≤
      ∫⁻ z, ENNReal.ofReal ((h z)^2) := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (a.J⁻¹) * ENNReal.ofReal ((h (a.coord z))^2) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr a.J_pos.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv,mul_pow,mul_comm]
      have he : (a.J⁻¹)^2 ≤ a.J⁻¹ := by
        rw [sq]
        exact mul_le_of_le_one_right (inv_nonneg.mpr a.J_pos.le) (inv_le_one_of_one_le₀ a.one_le_J)
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_map_equiv (fun z => ENNReal.ofReal (h z ^ 2)) a.coord,
        a.map_coord,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr a.J_pos.le),inv_mul_cancel₀ a.J_pos.ne',
        ENNReal.ofReal_one,one_mul]

lemma coord_shift (t : ℝ) (z : Torus3 × Vec3) :
    a.coord (shift3D t z) = diagonalShift a.d t (a.coord z) := by
  refine Prod.ext ?_ rfl
  funext i
  change z.1 i + ((t * z.2 i : ℝ) : Torus1) =
    z.1 i + ((t * (a.d i * (z.2 i / a.d i)) : ℝ) : Torus1)
  rw [mul_div_cancel₀ _ (a.pos i).ne']

end VelocityScale

end BoltzmannRelaxation.PartII
