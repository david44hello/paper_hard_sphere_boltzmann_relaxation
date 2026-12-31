-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.OscillatoryGradient
public import BoltzmannRelaxation.Proofs.TransversePeriods
public import BoltzmannRelaxation.Proofs.UniformSequence
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.FiniteTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1800000

private lemma transverse_moments {g : SpacePoint → ℝ} {k : ℕ}
    (hk : 0 < k) (hg : Measurable g) {m θ : ℝ} {u : Vec3}
    (hd : HasMoments3D g m u θ) : HasMoments3D (tubeLift k g) m u θ := by
  refine ⟨hd.hm0,hd.htemp,(tube_mass hk hg).trans hd.eq_mass,?_,?_⟩
  · exact (tube_integral hk (g := fun z => g z • z.2) (hg.smul measurable_snd)).trans
      hd.eq_momentum
  · exact (tube_integral hk (g := fun z => ‖z.2‖ ^ 2 * g z)
      ((measurable_snd.norm.pow_const 2).mul hg)).trans hd.eq_energy

private lemma amplify_moments {g : SpacePoint → ℝ} {a θ : ℝ} {u : Vec3}
    (ha : 0 < a) (hd : HasMoments3D g 1 u θ) :
    HasMoments3D (fun z => a * g z) a u θ := by
  refine ⟨ha,hd.htemp,?_,?_,?_⟩
  · unfold mass3D
    rw [integral_const_mul,show (∫ z, g z) = 1 from hd.eq_mass,mul_one]
  · unfold momentum3D
    simp_rw [mul_smul]
    rw [integral_smul,show (∫ z, g z • z.2) = (1:ℝ) • u from hd.eq_momentum,one_smul]
  · unfold energy3D
    simp_rw [mul_left_comm (‖_‖ ^ 2) a]
    rw [integral_const_mul,show (∫ z, ‖z.2‖ ^ 2 * g z) =
      1 * (‖u‖ ^ 2 + 3 * θ) from hd.eq_energy,one_mul]

private lemma transverse_good
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2) (hLocal : GLPSLocalBounded)
    {K β m : ℝ} (hK : 0 < K) (hβ : 0 < β) (hm : 0 < m)
    {g : SpacePoint → ℝ} (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hmg : mass3D g = m)
    (hb : ∀ᵐ z ∂volume, g z ≤ K * Real.exp (-β * ‖z.2‖ ^ 2)) :
    ∀ᶠ k in atTop, Good 12 (tubeLift k g) := by
  obtain ⟨L,hL,hpoly⟩ := d_poly_gauss hβ
  have hsup : weightedSupENN3D 12 g ≤ ENNReal.ofReal (K * L) := by
    apply d_gauss_weighted_bound Prod.snd g hK.le hpoly
    simpa only [abs_of_nonneg (hn _)] using hb
  have hp : (6:ℝ) < 12 := by norm_num
  obtain ⟨N,C,r,hC,hr,hu⟩ := uniform_transverse_periods hZ2 hZ4 hZ5 hZ6 hGLPS hBD
    hCIP hGLPS3 hLocal hp (mul_pos hK hL) hm
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with k hN hk
  have he := (tube_mass hk hg).trans hmg
  have hbs := (tube_sup 12 hk hg).trans_le hsup
  have hd : Datum 12 (tubeLift k g) :=
    ⟨hg.comp (tube_mp hk).measurable,fun _ => hn _,hm.trans_eq he.symm,
      hbs.trans_lt ENNReal.ofReal_lt_top⟩
  have hres := hu k hN _ hd hbs he.ge (fun _ h => tube_period h g)
  exact (ft_relaxes hC hr le_rfl le_rfl hd hres).1

/-- The profiles after Theorem 2.10, in a more general form. Any fixed
unit-mass profile with Gaussian bounds on its value and continuous spatial
derivatives gives admissible profiles g(x₁,kx₂,kx₃,v) for all large k.
The bound for the derivative may grow with k. -/
theorem oscillatory_newton_data
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2) (hLocal : GLPSLocalBounded)
    {α K β temp : ℝ} {u : Vec3} (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β)
    {g : SpacePoint → ℝ} (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hm : HasMoments3D g 1 u temp)
    {dg : SpacePoint → Vec3} (hdg : Measurable dg) (hd : CircleDerivative g dg)
    (hb : ∀ᵐ z ∂volume, g z + ‖dg z‖ ≤ K * Real.exp (-β * ‖z.2‖ ^ 2)) :
    ∀ᶠ k in atTop,
      let n0 := tubeLift k g
      Measurable n0 ∧ (∀ z, 0 ≤ n0 z) ∧ HasMoments3D n0 1 u temp ∧
      (∃ (K0 β0 : ℝ) (dn0 : SpacePoint → Vec3), 0 < K0 ∧ 0 < β0 ∧
        Measurable dn0 ∧ WeakGradient n0 dn0 ∧
        ∀ᵐ z ∂volume, n0 z + ‖dn0 z‖ ≤ K0 * Real.exp (-β0 * ‖z.2‖ ^ 2)) ∧
      ∃ (p : ℝ) (f : ℝ → SpacePoint → ℝ), 6 < p ∧ IsMild3DSol p f ∧
        f 0 = (fun z => Real.pi * α * n0 z) ∧
        Tendsto (fun t => weightedNorm3D p
          (fun z => f t z - maxwellian (Real.pi * α) u temp z.2)) atTop (𝓝 0) := by
  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  have hev := transverse_good hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hLocal
    (mul_pos ha hK) hβ ha (measurable_const.mul hg) (fun z => mul_nonneg ha.le (hn z))
    (amplify_moments ha hm).eq_mass (by
      filter_upwards [hb] with z hz
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hz) ha.le)
  filter_upwards [hev,eventually_gt_atTop 0] with k hgood hk
  have hx := transverse_moments hk hg hm
  refine ⟨hg.comp (tube_mp hk).measurable,fun _ => hn _,hx,
    ⟨k*K,β,tubeGradient k dg,by positivity,hβ,tube_gradient_meas hk hdg,
      (hd.lift k).weak,tube_gradient_estimate hk hn hb⟩,?_⟩
  obtain ⟨_,f,m,v,θ,hf,h0,hmo,hconv⟩ := hgood
  obtain ⟨rfl,rfl,rfl⟩ := c_moments_unique (amplify_moments ha hx) hmo
  exact ⟨12,f,by norm_num,hf,h0,hconv⟩


end BoltzmannRelaxation.PartII
