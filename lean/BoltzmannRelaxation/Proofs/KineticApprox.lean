-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.ParticleFamily
public import BoltzmannRelaxation.Proofs.SpatialDecay
import all BoltzmannRelaxation.Proofs.ParticleFamily
import all BoltzmannRelaxation.Proofs.SpatialDecay
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.PartC

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma sp_scaled_moments {n : SpacePoint → ℝ} {u : Vec3} {temp a : ℝ}
    (ha : 0 < a) (hn : HasMoments3D n 1 u temp) :
    HasMoments3D (fun z => a * n z) a u temp := by
  refine ⟨ha, hn.htemp, ?_, ?_, ?_⟩
  · change (∫ z, a * n z) = a
    rw [integral_const_mul, show (∫ z, n z) = 1 from hn.eq_mass, mul_one]
  · unfold momentum3D
    simp_rw [mul_smul]
    rw [integral_smul]
    change a • momentum3D n = _
    rw [hn.eq_momentum, one_smul]
  · unfold energy3D
    simp_rw [mul_left_comm _ a]
    rw [integral_const_mul]
    change a * energy3D n = _
    rw [hn.eq_energy, one_mul]

set_option maxHeartbeats 3000000 in
private lemma sp_kinetic_approximation
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (α K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 : SpacePoint → ℝ) (dn0 : SpacePoint → Vec3)
    (hα : 0 < α) (hK0 : 0 < K0) (hβ0 : 0 < β0) (htemp : 0 < temp)
    (hdat : HasMoments3D n0 1 u temp)
    (hmeas : Measurable n0) (hnn : ∀ z, 0 ≤ n0 z)
    (hdmeas : Measurable dn0) (hderiv : WeakGradient n0 dn0)
    (hbound : ∀ᵐ z ∂volume, n0 z + ‖dn0 z‖ ≤ K0 * Real.exp (-β0 * ‖z.2‖ ^ 2))
    (p₀ : ℝ) (hp₀ : 6 < p₀) (f : SpacePath) (hf₀ : IsMild3DSol p₀ f)
    (hf0 : f 0 = fun x => Real.pi * α * n0 x)
    (hconv₀ : Tendsto (fun t => weightedNorm3D p₀ (fun z => f t z - maxwellian (Real.pi * α) u temp z.2))
      atTop (𝓝 0)) :
    ∃ (A β C2 C lam : ℝ)
      (p : ℕ → DPhase → ℝ)
      (n : ℕ → ℝ → DPhase → ℝ)
      (dp : ℕ → DPhase → Vec3)
      (g : ℝ → DPhase → ℝ),
      0 < A ∧ 0 < β ∧ 0 ≤ C2 ∧ 0 < C ∧ 0 < lam ∧
      DConv p (n0) ∧
      (∫ x, n0 x) = 1 ∧
      (∀ k, mass3D (p k) = 1 ∧ n k 0 = p k ∧
        IsSmoothDHMSol α (n k) ∧
        HasSpatialGrad3D (p k) (dp k) ∧ Continuous (dp k) ∧
        (∀ t ≥ 0, ∀ x, n k t x ≤ A * Real.exp (-β * ‖x.2‖ ^ 2)) ∧
        (∀ x, ‖dp k x‖ ≤ A * Real.exp (-β * ‖x.2‖ ^ 2))) ∧
      (∀ t ≥ 0, DConv (fun k => n k t) (g t) ∧
        (∀ k, (∫ x, n k t x) = 1) ∧
        (∀ x, 0 ≤ g t x) ∧
        (∫ x, g t x) = 1 ∧ Measurable (g t) ∧
        (∀ x : Torus3, (∫ v : Vec3, g t (x, v)) ≤ C2) ∧
        (∫ x : DPhase, |g t x - maxwellian 1 u temp x.2|) ≤
          C * Real.exp (-lam * t)) ∧
      (∫ x : DPhase, maxwellian 1 u temp x.2) = 1 := by
  classical
  let a := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα

  obtain ⟨A, b, r, dr, F, hA, hb, hf, hc, hfg, hconv, hall⟩ :=
    sp_family hZ4 hZ5 hCIP hGLPS3 a K0 β0 u temp n0 dn0
      ha hK0 hβ0 htemp hdat hmeas hnn hdmeas hderiv hbound p₀ hp₀ f hf₀ hf0 hconv₀
  have haA := mul_pos ha hA
  have hd : HasMoments3D (f 0) a u temp := by rw [hf0]; exact sp_scaled_moments ha hdat
  have hF (k : ℕ) : IsMild3DSol 12 (F k) :=
    (hall k).2.2.2.2.2.1
  have hF0 (k : ℕ) : F k 0 = fun x => a * r k x :=
    (hall k).2.2.2.2.2.2.1
  have hFg (k : ℕ) : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      F k t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2) :=
    (hall k).2.2.2.2.2.2.2
  have hsmooth (k : ℕ) :
      ∃ n : ℝ → DPhase → ℝ, IsSmoothDHMSol α n ∧
        n 0 = (r k) ∧
        (∀ t ≥ 0, ∀ x, n t x ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
        (∀ t ≥ 0, n t =ᵐ[volume] fun x => a⁻¹ * (F k t) x) := by
    obtain ⟨_, hrc, hdrc, hw, hrb, hsol, he, hg⟩ := hall k
    exact smooth_spatial hZ4 α A b A b hα hA hb hA hb (r k) (dr k) hrc hdrc hw hrb
      (F k) hsol he hg
  choose n hn using hsmooth
  let p := r
  let dp := dr
  let G (v : Vec3) := A * Real.exp (-b * ‖v‖ ^ 2)
  let C2 := ∫ v : Vec3, G v
  have hGi : Integrable G := (d_gauss_int hb).const_mul A
  have hGp (v : Vec3) : 0 ≤ G v := mul_nonneg hA.le (Real.exp_pos _).le
  have hC2 : 0 ≤ C2 := integral_nonneg hGp
  let g (t : ℝ) (x : DPhase) := min (a⁻¹ * (f t) x) (G x.2)
  have hge (t : ℝ) (ht : 0 ≤ t) :
      g t =ᵐ[volume] fun x => a⁻¹ * (f t) x := by
    filter_upwards [hfg t ht] with x hx
    apply min_eq_left
    rw [inv_mul_le_iff₀ ha]
    simpa only [G, mul_assoc] using hx
  have hgp (t : ℝ) (ht : 0 ≤ t) (x : DPhase) : 0 ≤ g t x :=
    le_min (mul_nonneg (inv_nonneg.mpr ha.le) (hf.nonneg t ht x))
      (hGp x.2)
  have hgm (t : ℝ) (ht : 0 ≤ t) : (∫ x, g t x) = 1 :=
    sp_scaled_mass ha (sp_solution_mass hZ4 hf hdat.eq_mass hf0 t ht) (hge t ht)
  have hnm (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : (∫ x, n k t x) = 1 :=
    sp_scaled_mass ha (sp_solution_mass hZ4 (hF k) (hall k).1 (hF0 k) t ht)
      ((hn k).2.2.2 t ht)
  have hm0 : (∫ x, n0 x) = 1 := hdat.eq_mass
  have hpm (k : ℕ) : mass3D (p k) = 1 := (hall k).1
  obtain ⟨R, hstab⟩ := sp_stability hZ4 haA hb
  have hinit (k : ℕ) :
      (∫ x : SpacePoint, ang x.2 ^ 2 * |F k 0 x - f 0 x|) =
        a * ∫ x : SpacePoint, ang x.2 ^ 2 * |r k x - n0 x| := by
    rw [hF0 k, hf0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    ring
  have hcv (t : ℝ) (ht : 0 ≤ t) : DConv (fun k => n k t) (g t) := by
    refine ⟨d_int_of_mass (hgm t ht), fun k => d_int_of_mass (hnm t ht k), ?_⟩
    have hlim := (tendsto_const_nhds (x := a⁻¹)).mul
      ((tendsto_const_nhds (x := Real.exp (R * t))).mul
        ((tendsto_const_nhds (x := a)).mul hconv))
    simp only [mul_zero] at hlim
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro k
    rw [sp_scaled_dist ha
      ((hn k).2.2.2 t ht) (hge t ht)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    have h := hstab (F k) f (hF k) hf (hFg k) hfg t ht
    rw [hinit k] at h
    exact h
  have hg0 : g 0 =ᵐ[volume] n0 := by
    filter_upwards [hge 0 le_rfl] with x hx
    rw [hx, hf0]
    exact inv_mul_cancel_left₀ ha.ne' _
  have hpcv : DConv p (n0) := by
    refine ⟨d_int_of_mass hm0, fun k => d_int_of_mass (hpm k), ?_⟩
    have he (k : ℕ) :
        (∫ x, |p k x - n0 x|) = ∫ x, |n k 0 x - g 0 x| := by
      rw [(hn k).2.1]
      apply integral_congr_ae
      filter_upwards [hg0] with x hx
      rw [hx]
    simp_rw [he]
    exact (hcv 0 le_rfl).2.2
  let M (x : SpacePoint) := maxwellian a u temp x.2
  obtain ⟨hMmass, C, lam, hC, hlam, hrelax⟩ := sp_decay hZ4 hZ5 hCIP hGLPS3 hf hd hc
  have hMe : (fun x : DPhase => maxwellian 1 u temp x.2) =ᵐ[volume]
      fun x => a⁻¹ * M x := by
    filter_upwards with x
    simp only [M, maxwellian, one_mul, mul_assoc,
      inv_mul_cancel_left₀ ha.ne']
  refine ⟨A, b, C2, a⁻¹ * C, lam, p, n, dp, g,
    hA, hb, hC2, mul_pos (inv_pos.mpr ha) hC, hlam, hpcv, hm0, ?_, ?_,
    sp_scaled_mass ha hMmass hMe⟩
  · intro k
    obtain ⟨_, _, hdrc, hder, hrb, _, _, _⟩ := hall k
    exact ⟨hpm k, (hn k).2.1, (hn k).1, hder, hdrc, (hn k).2.2.1, hrb⟩
  · intro t ht
    refine ⟨hcv t ht, hnm t ht, hgp t ht, hgm t ht, ?_, ?_, ?_⟩
    · have hm : Measurable (f t) := c_slice_meas hf.meas t
      have hG : Measurable (fun x : DPhase => G x.2) := by
        unfold G
        fun_prop
      exact (measurable_const.mul hm).min hG
    · intro x
      exact d_integral_mono_nonneg (fun v => hgp t ht (x, v)) hGi
        (fun _ => min_le_right _ _)
    · rw [sp_scaled_dist ha (hge t ht) hMe, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrelax t ht) (inv_nonneg.mpr ha.le)


end BoltzmannRelaxation.PartII
