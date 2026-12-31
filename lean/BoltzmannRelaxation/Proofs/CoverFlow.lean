-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.CoverDefs

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


noncomputable def enlarge (k : ℕ) (h : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) :=
  magnify k (h (k*t))

lemma enlarge_start (k : ℕ) (h : ℝ → Torus3 × Vec3 → ℝ) :
    enlarge k h 0 = magnify k (h 0) := by simp only [enlarge,mul_zero]

private lemma d_Q_scale (c : ℝ) (g : Vec3 → ℝ) (v : Vec3) :
    Q (fun w => c * g w) v = c * (c * Q g v) := by
  have hp : Qplus (fun w => c * g w) (fun w => c * g w) v =
      c * (c * Qplus g g v) := by
    unfold Qplus
    have e (w : Vec3) (σ : Sphere2) :
        ‖v - w‖ *
          (c * g (vPost v w σ.1) * (c * g (wPost v w σ.1))) =
        c * (c * (‖v - w‖ *
          (g (vPost v w σ.1) * g (wPost v w σ.1)))) := by
      ring
    simp_rw [e, integral_const_mul]
  have hn : nu (fun w => c * g w) v = c * nu g v := by
    unfold nu
    have e (w : Vec3) : ‖v - w‖ * (c * g w) = c * (‖v - w‖ * g w) := by
      ring
    simp_rw [e, integral_const_mul]
  unfold Q
  rw [hp, hn]
  ring

private lemma cover_flow (k : ℕ) (s : ℝ) (z : Torus3 × Vec3)
    (h : ℝ → Torus3 × Vec3 → ℝ) :
    Q (fun w => enlarge k h s ((shift3D s z).1,w)) z.2 =
      (k:ℝ) * (k * Q (fun w => h (k*s) ((shift3D (k*s) (cover k z)).1,w)) (cover k z).2) := by
  have he := congrArg Prod.fst (cover_shift k s z)
  change k • (shift3D s z).1 = _ at he
  rw [← he]
  exact d_Q_scale _ (fun w => h (k*s) (k • (shift3D s z).1,w)) z.2

set_option maxHeartbeats 700000 in
lemma enlarge_sol {p T : ℝ} {k : ℕ} (hk : 0 < k)
    {h : ℝ → Torus3 × Vec3 → ℝ} (hh : IsMild3DSolOn p T h) :
    IsMild3DSolOn p (T/k) (enlarge k h) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have htime : ∀ t ∈ Icc (0:ℝ) (T/k), (k:ℝ)*t ∈ Icc (0:ℝ) T :=
    fun t ht => ⟨mul_nonneg hk'.le ht.1,(le_div_iff₀' hk').mp ht.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact measurable_const.mul (hh.meas.comp
      ((measurable_const.mul measurable_fst).prodMk ((cover_mp hk).measurable.comp measurable_snd)))
  · exact fun t ht z => mul_nonneg hk'.le (hh.nonneg _ (htime t ht) _)
  · obtain ⟨A,hA,hb⟩ := hh.bounded
    refine ⟨k*A,mul_nonneg hk'.le hA,?_⟩
    intro t ht
    unfold enlarge
    rw [cover_sup p hk (c_slice_meas hh.meas _),ENNReal.ofReal_mul hk'.le]
    exact mul_le_mul_right (hb _ (htime t ht)) _
  filter_upwards [(cover_mp hk).quasiMeasurePreserving.ae hh.mild_eq] with z hz
  intro t ht
  let q := fun s => Q (fun w => h s ((shift3D s (cover k z)).1,w)) (cover k z).2
  have hi : IntervalIntegrable q volume 0 (k*t) := (hz _ (htime t ht)).1
  have he : h (k*t) (shift3D (k*t) (cover k z)) =
      h 0 (cover k z) + ∫ s in (0:ℝ)..(k*t), q s := (hz _ (htime t ht)).2
  simp_rw [cover_flow]
  constructor
  · have hcomp : IntervalIntegrable (fun s => q (k*s)) volume 0 t := by
      simpa only [zero_div,mul_div_cancel_left₀ _ hk'.ne'] using
        hi.comp_mul_left (c := (k:ℝ))
    exact (hcomp.const_mul k).const_mul k
  · change k * h (k*t) (cover k (shift3D t z)) =
      k * h (k*0) (cover k z) +
        ∫ s in (0:ℝ)..t, (k:ℝ) * (k * q (k*s))
    rw [cover_shift,he,mul_zero,mul_add,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left q hk'.ne',
      mul_zero,smul_eq_mul,mul_inv_cancel_left₀ hk'.ne']

lemma cover_sup_iff {p A : ℝ} {k : ℕ} (hk : 0 < k)
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    weightedSupENN3D p (magnify k g) ≤ ENNReal.ofReal ((k:ℝ)*A) ↔
      weightedSupENN3D p g ≤ ENNReal.ofReal A := by
  rw [cover_sup p hk hg,ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  exact ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (k:ℝ))).ne' ENNReal.ofReal_ne_top

end BoltzmannRelaxation.PartII
