-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.FixedMoments
public import BoltzmannRelaxation.Proofs.VelocityScale

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1200000

namespace VelocityScale

variable (a : VelocityScale)

noncomputable def pull (φ : Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (t : ℝ) (z : Torus3 × Vec3) : ℝ :=
  (f t (a.coord z) * φ (a.back z.2)) / a.J

lemma pull_meas {φ : Vec3 → ℝ} (hφ : Continuous φ) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (a.pull φ f)) :=
  ((hf.comp (measurable_fst.prodMk (a.coord.measurable.comp measurable_snd))).mul
    (hφ.measurable.comp (a.back.measurable.comp measurable_snd.snd))).div_const _

lemma pull_support {R : ℝ} {φ : Vec3 → ℝ} (hs : ∀ v, φ v ≠ 0 → ‖v‖ ≤ R)
    (f : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) (z : Torus3 × Vec3) (hz : 2*R < ‖z.2‖) :
    a.pull φ f t z = 0 := by
  have he : φ (a.back z.2) = 0 := by
    by_contra h
    have hh := (a.norm_D _).trans (mul_le_mul_of_nonneg_left (hs _ h) zero_le_two)
    change ‖a.D (a.D.symm z.2)‖ ≤ 2*R at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hz.not_ge hh
  simp [pull,he]

lemma pull_transport {T : ℝ} {f S : ℝ → Torus3 × Vec3 → ℝ}
    (he : ∀ᵐ z ∂volume, ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => S s (diagonalShift a.d s z)) volume 0 t ∧
      f t (diagonalShift a.d t z) = f 0 z + ∫ s in (0:ℝ)..t, S s (diagonalShift a.d s z))
    (φ : Vec3 → ℝ) :
    ∀ᵐ z ∂volume, ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => a.pull φ S s (shift3D s z)) volume 0 t ∧
      a.pull φ f t (shift3D t z) = a.pull φ f 0 z +
        ∫ s in (0:ℝ)..t, a.pull φ S s (shift3D s z) := by
  filter_upwards [a.coord_ae.ae he] with z hz
  intro t ht
  obtain ⟨hi,heq⟩ := hz t ht
  simp only [pull,coord_shift,show ∀ s, (shift3D s z).2 = z.2 from fun _ => rfl,heq]
  constructor
  · exact (hi.mul_const _).div_const _
  · rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const,add_mul,add_div]

lemma pull_norm (T : ℝ) (φ : Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ) :
    (∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((a.pull φ f (T*t) z)^2)) ≤
      ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z : Torus3 × Vec3,
        ENNReal.ofReal ((f (T*t) z * φ z.2)^2) :=
  lintegral_mono fun t => a.sq_bound (fun z => f (T*t) z * φ z.2)

end VelocityScale

noncomputable def momentSize (T : ℝ) (φ : Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z : Torus3 × Vec3, ENNReal.ofReal ((f (T*t) z * φ z.2)^2)

/-- Change velocities separately in each member of the sequence. The
Jacobian gives exact equality of the scalar moments and can only improve
the squared norm. Fixed-speed averaging now suffices. -/
lemma diagonal_moments (hav : GLPSFixedMoments)
    {d : ℕ → Fin 3 → ℝ} (hd : ∀ n i, d n i ∈ Icc (1:ℝ) 2)
    {T : ℝ} (hT : 0 < T)
    (f S : ℕ → ℝ → Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (f n)))
    (hs : ∀ n, Measurable (Function.uncurry (S n)))
    (he : ∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => S n s (diagonalShift (d n) s z)) volume 0 t ∧
      f n t (diagonalShift (d n) t z) = f n 0 z + ∫ s in (0:ℝ)..t, S n s (diagonalShift (d n) s z))
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (hb : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n in atTop,
      momentSize T φ (f n) ≤ B ∧ momentSize T φ (S n) ≤ B)
    (H : ℝ × Torus3 → ℝ) (hH : Integrable H txMeasure) :
    let err := fun n (tx : ℝ × Torus3) => (∫ v, f n (T*tx.1) (tx.2,v) * φ v) - H tx
    (∀ ψ : ℝ × Torus3 → ℝ, Continuous ψ →
      Tendsto (fun n => ∫ x, ψ x * err n x ∂txMeasure) atTop (𝓝 0)) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0:ℝ) 1 →
      Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal ((χ x.1 * err n x)^2) ∂txMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal (|χ x.1| * |err n x|) ∂txMeasure) atTop (𝓝 0) := by
  let a : ℕ → VelocityScale := fun n => ⟨d n,hd n⟩
  obtain ⟨R,hR⟩ := hcs.isBounded.subset_closedBall (0 : Vec3)
  let L := max 1 R
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hu (v : Vec3) (hv : φ v ≠ 0) : ‖v‖ ≤ L := by
    have h := hR (subset_tsupport φ hv)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h.trans (le_max_right _ _)
  let F := fun n => (a n).pull φ (f n)
  let G := fun n => (a n).pull φ (S n)
  obtain ⟨B,hB,hb'⟩ := hb
  have hh := hav T (2*L) hT (by positivity) F G
    (fun n => (a n).pull_meas hφ (hm n)) (fun n => (a n).pull_meas hφ (hs n))
    (fun n t z hz => ⟨(a n).pull_support hu _ t z hz,(a n).pull_support hu _ t z hz⟩)
    (fun n => (a n).pull_transport (he n) φ)
    ⟨B,hB,hb'.mono fun n hn =>
      ⟨((a n).pull_norm T φ (f n)).trans hn.1,((a n).pull_norm T φ (S n)).trans hn.2⟩⟩ H hH
  have hid (n : ℕ) (tx : ℝ × Torus3) :
      (∫ v, F n (T*tx.1) (tx.2,v)) = ∫ v, f n (T*tx.1) (tx.2,v) * φ v :=
    (a n).moment (fun v => f n (T*tx.1) (tx.2,v) * φ v)
  simpa only [hid] using hh

end BoltzmannRelaxation.PartII
