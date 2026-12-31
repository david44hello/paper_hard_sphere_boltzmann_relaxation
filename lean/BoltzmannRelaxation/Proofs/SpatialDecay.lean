-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.UniformFamily
public import BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma sp_scaled_mass {a : ℝ} (ha : 0 < a)
    {f : SpacePoint → ℝ} (hm : mass3D f = a)
    {p : SpacePoint → ℝ}
    (hp : p =ᵐ[volume] fun x => a⁻¹ * f x) :
    (∫ x, p x) = 1 := by
  rw [integral_congr_ae hp, integral_const_mul]
  change a⁻¹ * mass3D f = 1
  rw [hm, inv_mul_cancel₀ ha.ne']

private lemma sp_scaled_dist {a : ℝ} (ha : 0 < a)
    {f g p q : SpacePoint → ℝ}
    (hp : p =ᵐ[volume] fun x => a⁻¹ * f x)
    (hq : q =ᵐ[volume] fun x => a⁻¹ * g x) :
    (∫ x, |p x - q x|) = a⁻¹ * ∫ y, |f y - g y| := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp, hq] with x hx hy
  rw [hx, hy, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]

private lemma sp_solution_mass (hZ4 : ZhuGainLossZ4) {a : ℝ}
    {f : SpacePath} (hf : IsMild3DSol 12 f)
    {p : SpacePoint → ℝ} (hp : mass3D p = 1)
    (hi : f 0 = fun z => a * p z) (t : ℝ) (ht : 0 ≤ t) :
    mass3D (f t) = a := by
  have hm : mass3D (f t) = mass3D (f 0) := by
    simpa only [mass3D, one_mul] using c_test_conservation hZ4 (by norm_num) hf c_test_one t ht
  rw [hm, hi]
  unfold mass3D at *
  rw [integral_const_mul, hp, mul_one]

private lemma sp_stability
    (hZ4 : ZhuGainLossZ4) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ R : ℝ, ∀ (f g : SpacePath),
      IsMild3DSol 12 f → IsMild3DSol 12 g →
      (∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
      (∀ t ≥ 0, ∀ᵐ x ∂volume, g t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) →
      ∀ t ≥ 0, (∫ x, |f t x - g t x|) ≤
        Real.exp (R * t) * ∫ x : SpacePoint, ang x.2 ^ 2 * |f 0 x - g 0 x| := by
  obtain ⟨B, hB, hpoly⟩ := d_poly_gauss hb
  obtain ⟨Cq, _, hstab⟩ := lem_L1stab hZ4 12 (by norm_num)
  let P := A * B
  have hP : 0 ≤ P := mul_nonneg hA.le hB.le
  have hsup (f : SpacePath) (hf : IsMild3DSol 12 f)
      (hbd : ∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2))
      (t : ℝ) (ht : 0 ≤ t) :
      weightedSupENN3D 12 (f t) ≤ ENNReal.ofReal P := by
    apply d_gauss_weighted_bound Prod.snd (f t) hA.le hpoly
    filter_upwards [hbd t ht] with x hx
    rw [abs_of_nonneg (hf.nonneg t ht x)]
    exact hx
  refine ⟨Cq * P, ?_⟩
  intro f g hf hg hfb hgb t ht
  let W (s : ℝ) (x : SpacePoint) := ang x.2 ^ 2 * |f s x - g s x|
  have h := hstab t P ht hP f g hf.meas hg.meas
    (fun s hs x => ⟨hf.nonneg s hs.1 x, hg.nonneg s hs.1 x⟩)
    (fun s hs => ⟨hsup f hf hfb s hs.1, hsup g hg hgb s hs.1⟩)
    (by
      filter_upwards [hf.mild_eq, hg.mild_eq] with x hx hy
      intro s hs
      exact ⟨(hx s hs.1).2, (hy s hs.1).2⟩)
    t ⟨ht, le_rfl⟩
  have hi : Integrable (W t) := by
    apply sp_weight_int ((c_slice_meas hf.meas t).sub (c_slice_meas hg.meas t))
      (add_nonneg hA.le hA.le) hb
    filter_upwards [hfb t ht, hgb t ht] with x hx hy
    have hs := abs_sub_le (f t x) 0 (g t x)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hf.nonneg t ht x),
      abs_of_nonneg (hg.nonneg t ht x)] at hs
    rw [add_mul]
    exact hs.trans (add_le_add hx hy)
  refine le_trans (d_integral_mono_nonneg (fun _ => abs_nonneg _) hi ?_) h
  intro x
  have hw : 1 ≤ ang x.2 ^ 2 := one_le_pow₀ (one_le_ang _)
  exact le_mul_of_one_le_left (abs_nonneg _) hw


private lemma sp_decay (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {a temp : ℝ} {u : Vec3} {f : SpacePath}
    (hf : IsMild3DSol 12 f) (hd : HasMoments3D (f 0) a u temp)
    (hc : Tendsto (fun t => weightedNorm3D 12 (fun z => f t z - maxwellian a u temp z.2))
        atTop (𝓝 0)) :
    let M := fun x : SpacePoint => maxwellian a u temp x.2
    mass3D M = a ∧
      ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
        ∀ t ≥ 0, (∫ x, |f t x - M x|) ≤ C * Real.exp (-lam * t) := by
  intro M
  have hp : (6 : ℝ) < 12 := by norm_num
  constructor
  · letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
    unfold mass3D
    rw [Measure.volume_eq_prod]
    exact (integral_fun_snd (μ := (volume : Measure Torus3)) (maxwellian a u temp)).trans
      (by simp [integral_maxwellian hd.htemp])
  obtain ⟨l, hl⟩ := c_rates hZ4 hZ5 hCIP hGLPS3 hp
  obtain ⟨hc₁, hr⟩ := hl a u temp hd.hm0 hd.htemp
  obtain ⟨C, hC, hb⟩ := c_late_decay hZ4 hp hc₁ hr hf hd hc
  let w := fun z : SpacePoint => ang z.2 ^ (-(12:ℝ))
  have hi : Integrable w := by
    simpa only [show (2:ℝ) - 14 = -12 by norm_num] using
      (c_kernel (by norm_num : (6:ℝ) < 14)).2
  have hw : 0 ≤ ∫ z, w z := integral_nonneg fun z => Real.rpow_nonneg (ang_pos _).le _
  refine ⟨C * ((∫ z, w z) + 1), _, by positivity, hc₁, ?_⟩
  intro t ht
  have hfin := c_diff_finite (u := u) (by norm_num : (0:ℝ) ≤ 12) hd.hm0 hd.htemp
    (c_finite (c_global_on hf ht) (show t ∈ Icc (0 : ℝ) t from ⟨ht, le_rfl⟩))
  let L := C * Real.exp (-l a u temp * t)
  have hL : 0 ≤ L := by unfold L; positivity
  have hle : ∀ᵐ z ∂volume, |f t z - M z| ≤ L * w z := by
    filter_upwards [c_ae_bound hL (c_sup_le hfin (hb t ht))] with z hz
    unfold w
    rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
    exact hz
  have hM : Measurable M := by unfold M maxwellian; fun_prop
  have hint : Integrable (fun z => f t z - M z) :=
    (hi.const_mul L).mono' ((c_slice_meas hf.meas t).sub hM).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs] using hle)
  refine (integral_mono_ae hint.abs (hi.const_mul L) hle).trans ?_
  rw [integral_const_mul]
  unfold L
  nlinarith only [mul_pos hC (Real.exp_pos (-l a u temp * t))]

end BoltzmannRelaxation.PartII
