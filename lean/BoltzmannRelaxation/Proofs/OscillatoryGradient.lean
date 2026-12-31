-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TubeCover
public import BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1200000

/-- A continuous spatial derivative on each coordinate circle. -/
def CircleDerivative (g : SpacePoint → ℝ) (dg : SpacePoint → Vec3) : Prop :=
  ∀ (i : Fin 3) (z : SpacePoint),
    Continuous (fun t : ℝ => dg ((axis i t, (0 : Vec3)) + z) i) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => g ((axis i s, (0 : Vec3)) + z))
      (dg ((axis i t, (0 : Vec3)) + z) i) t

lemma CircleDerivative.weak {g : SpacePoint → ℝ} {dg : SpacePoint → Vec3}
    (hd : CircleDerivative g dg) : WeakGradient g dg := by
  intro i φ hc hp
  filter_upwards with z
  let f := fun t : ℝ => g ((axis i t, (0 : Vec3)) + z)
  let d := fun t : ℝ => dg ((axis i t, (0 : Vec3)) + z) i
  obtain ⟨hdc,hfd⟩ := hd i z
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hfd t).continuousAt
  have hper : Function.Periodic f 1 := by
    intro t
    have he : axis i (t + 1) = axis i t := by
      funext j
      by_cases h : j = i <;> simp [axis,h,AddCircle.coe_add,Torus1]
    simp only [f,he]
  obtain ⟨hφ,hφ'⟩ := contDiff_one_iff_deriv.mp hc
  have h1 : Continuous (fun t => d t * φ t) := hdc.mul hc.continuous
  have h2 : Continuous (fun t => f t * deriv φ t) := hf.mul hφ'
  have he := d_periodic_ftc (hper.mul hp)
    (fun t => (hfd t).mul (hφ t).hasDerivAt) (h1.add h2)
  change (∫ t in Ioc (0 : ℝ) 1, d t * φ t + f t * deriv φ t) = 0 at he
  rw [integral_add (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (h2.integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at he
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)

def tubeFactor (k : ℕ) (i : Fin 3) : ℝ := if i = 0 then 1 else k

def tubeGradient (k : ℕ) (dg : SpacePoint → Vec3) (z : SpacePoint) : Vec3 :=
  WithLp.toLp 2 fun i => dg (tubeMap k z) i * tubeFactor k i

private lemma tube_axis (k : ℕ) (i : Fin 3) (z : SpacePoint) (t : ℝ) :
    tubeMap k ((axis i t, (0 : Vec3)) + z) =
      (axis i (t * tubeFactor k i), (0 : Vec3)) + tubeMap k z := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases hi : j = i
  · subst j
    by_cases hz : i = 0 <;>
      simp [tubeMap,transverse,axis,tubeFactor,hz,smul_add,← AddCircle.coe_nsmul,
        nsmul_eq_mul,mul_comm]
  · by_cases hz : j = 0
    · subst j
      simp [tubeMap,transverse,axis,hi]
    · simp [tubeMap,transverse,axis,hi,hz]

lemma CircleDerivative.lift {g : SpacePoint → ℝ} {dg : SpacePoint → Vec3}
    (hd : CircleDerivative g dg) (k : ℕ) :
    CircleDerivative (tubeLift k g) (tubeGradient k dg) := by
  intro i z
  let a := tubeFactor k i
  obtain ⟨hc,hf⟩ := hd i (tubeMap k z)
  constructor
  · change Continuous (fun t : ℝ => dg (tubeMap k ((axis i t, (0 : Vec3)) + z)) i * a)
    simp_rw [tube_axis]
    exact (hc.comp (continuous_id'.mul continuous_const)).mul continuous_const
  · intro t
    have he := (hf (t*a)).comp t ((hasDerivAt_id' t).mul_const a)
    simpa only [tubeLift,Function.comp_def,tubeGradient,WithLp.ofLp_toLp,tube_axis,
      one_mul,a] using he

lemma tube_gradient_norm {k : ℕ} (hk : 0 < k) (dg : SpacePoint → Vec3) (z : SpacePoint) :
    ‖tubeGradient k dg z‖ ≤ k * ‖dg (tubeMap k z)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖dg (tubeMap k z) i * tubeFactor k i‖ ^ 2 ≤ _
  rw [norm_mul,mul_pow,mul_comm]
  gcongr
  unfold tubeFactor
  split
  · rw [norm_one]
    exact_mod_cast hk
  · exact le_of_eq (Real.norm_of_nonneg (Nat.cast_nonneg _))

lemma tube_gradient_meas {k : ℕ} (hk : 0 < k) {dg : SpacePoint → Vec3} (hd : Measurable dg) :
    Measurable (tubeGradient k dg) := by
  let A : Vec3 → Vec3 := fun v => WithLp.toLp 2 (fun i => v i * tubeFactor k i)
  have hc : Continuous A := by unfold A; fun_prop
  exact hc.measurable.comp (hd.comp (tube_mp hk).measurable)

lemma tube_gradient_estimate {k : ℕ} (hk : 0 < k) {g : SpacePoint → ℝ} {dg : SpacePoint → Vec3}
    (hn : ∀ z, 0 ≤ g z) {K β : ℝ}
    (hb : ∀ᵐ z ∂volume, g z + ‖dg z‖ ≤ K * Real.exp (-β * ‖z.2‖ ^ 2)) :
    ∀ᵐ z ∂volume, tubeLift k g z + ‖tubeGradient k dg z‖ ≤
      (k * K) * Real.exp (-β * ‖z.2‖ ^ 2) := by
  filter_upwards [(tube_mp hk).quasiMeasurePreserving.ae hb] with z hz
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [mul_assoc]
  exact (add_le_add (le_mul_of_one_le_left (hn _) hk1) (tube_gradient_norm hk dg z)).trans
    ((mul_add (k:ℝ) _ _).symm.le.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)))

end BoltzmannRelaxation.PartII
