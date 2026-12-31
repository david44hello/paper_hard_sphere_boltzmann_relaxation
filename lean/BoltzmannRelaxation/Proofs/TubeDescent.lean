-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TubeExtension
public import BoltzmannRelaxation.Proofs.TubeCover
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchContinuation

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1700000

/-- Pull back each local solution and use uniqueness on the larger torus.
This gives an a priori bound on all time intervals in the narrow tube. -/
lemma tube_descent (hZ4 : ZhuGainLossZ4)
    {p C r : ℝ} {k : ℕ} {g : Torus3 × Vec3 → ℝ}
    (a b : Stretch) (he : k * a.factor = b.factor)
    (hp : 6 < p) (hk : 0 < k) (hC : 0 < C) (hr : 0 < r)
    (hg : Datum p g) (hrel : @v_Relaxes a p C r (tubeLift k g)) :
    @v_Relaxes b p C r g := by
  obtain ⟨F,m,u,θ,hF,hF0,hmom,_,hdec⟩ := hrel
  have hm := tube_moments hk hg.meas hmom
  have decay (t) (ht : 0 ≤ t) (h : ℝ → Torus3 × Vec3 → ℝ)
      (hh : @v_IsMild3DSolOn b p t h) (h0 : h 0 = g) :
      weightedSupENN3D p (fun z => h t z - maxwellian m u θ z.2) ≤
        ENNReal.ofReal (C * Real.exp (-r * t)) := by
    have heq := v_c_local_unique (speed := a) hZ4 hp ht (tube_solution hk a b he hh)
      (v_c_global_on (speed := a) hF ht) ((congrArg (tubeLift k) h0).trans hF0.symm)
      t ⟨ht,le_rfl⟩
    have hm' : Measurable (fun z => h t z - maxwellian m u θ z.2) :=
      (c_slice_meas hh.meas t).sub (by unfold maxwellian; fun_prop)
    have hc : tubeLift k (fun z => h t z - maxwellian m u θ z.2) =ᵐ[volume]
        (fun z => F t z - maxwellian m u θ z.2) := by
      filter_upwards [heq] with z hz
      exact congrArg (fun y => y - maxwellian m u θ z.2) hz
    rw [← tube_sup p hk hm',c_sup_congr hc]
    exact hdec t ht
  obtain ⟨B,hB,hM⟩ := c_max_sup (by linarith : 0 ≤ p) hm.hm0 hm.htemp u
  have bound (T) (hT : 0 ≤ T) (h : ℝ → Torus3 × Vec3 → ℝ)
      (hh : @v_IsMild3DSolOn b p T h) (he0 : h 0 = g) :
      weightedSupENN3D p (h T) ≤ ENNReal.ofReal (max 1 (C+B)) := by
    have hv : Real.exp (-r*T) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hT)
    have hb := (decay T hT h hh he0).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC.le hv))
    exact (c_add_back hC.le hB hb hM).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨h,hh,h0⟩ := stretch_continuation (speed := b) hZ4 hp (le_max_left _ _) hg bound
  refine ⟨h,m,u,θ,hh,h0,hm,?_,?_⟩
  · exact fun w hw hw0 => v_c_global_unique (speed := b) hZ4 hp hw hh (hw0.trans h0.symm)
  · exact fun t ht => decay t ht h (v_c_global_on (speed := b) hh ht) h0

end BoltzmannRelaxation.PartII
