-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.ApproximateFlux
public import BoltzmannRelaxation.Proofs.UniformFamily
import all BoltzmannRelaxation.Proofs.SpatialMollify
import all BoltzmannRelaxation.Proofs.SpatialKernel
import all BoltzmannRelaxation.Proofs.PartD
import all BoltzmannRelaxation.Proofs.ApproximateFlux

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma sp_family
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (a K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
    (n0 : SpacePoint → ℝ) (dn0 : SpacePoint → Vec3)
    (ha : 0 < a) (hK0 : 0 < K0) (hβ0 : 0 < β0) (htemp : 0 < temp)
    (hdat : HasMoments3D n0 1 u temp)
    (hmeas : Measurable n0) (hnn : ∀ z, 0 ≤ n0 z)
    (hdmeas : Measurable dn0) (hderiv : WeakGradient n0 dn0)
    (hbound : ∀ᵐ z ∂volume, n0 z + ‖dn0 z‖ ≤ K0 * Real.exp (-β0 * ‖z.2‖ ^ 2))
    (p₀ : ℝ) (hp₀ : 6 < p₀) (f : SpacePath) (hf₀ : IsMild3DSol p₀ f)
    (hf0 : f 0 = fun x => a * n0 x)
    (hconv₀ : Tendsto (fun t => weightedNorm3D p₀ (fun z => f t z - maxwellian a u temp z.2))
      atTop (𝓝 0)) :
    ∃ (A b : ℝ) (r : ℕ → SpacePoint → ℝ) (dr : ℕ → SpacePoint → Vec3) (F : ℕ → SpacePath),
      0 < A ∧ 0 < b ∧ IsMild3DSol 12 f ∧
      Tendsto (fun t => weightedNorm3D 12 (fun z => f t z - maxwellian a u temp z.2)) atTop (𝓝 0) ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume, f t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
      Tendsto (fun k => ∫ x : SpacePoint, ang x.2 ^ 2 * |r k x - n0 x|) atTop (𝓝 0) ∧
      ∀ k, mass3D (r k) = 1 ∧ Continuous (r k) ∧ Continuous (dr k) ∧
        HasSpatialGrad3D (r k) (dr k) ∧
        (∀ x, ‖dr k x‖ ≤ A * Real.exp (-b * ‖x.2‖ ^ 2)) ∧
        IsMild3DSol 12 (F k) ∧ F k 0 = (fun x => a * r k x) ∧
        (∀ t ≥ 0, ∀ᵐ x ∂volume, F k t x ≤ a * A * Real.exp (-b * ‖x.2‖ ^ 2)) := by
  have hnb : ∀ᵐ z ∂volume, |n0 z| ≤ K0 * Real.exp (-β0 * ‖z.2‖ ^ 2) := by
    filter_upwards [hbound] with z hz
    rw [abs_of_nonneg (hnn z)]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hz
  have hn : SMom n0 u (‖u‖ ^ 2 + 3 * temp) :=
    ⟨hmeas, hnn, d_int_of_mass hdat.eq_mass,
      sp_energy_integrable_gauss hK0.le hβ0 hmeas hnb, hdat.eq_mass,
      by simpa using hdat.eq_momentum, by simpa using hdat.eq_energy⟩
  obtain ⟨D, d, p, dp, e, hD, hd, _, hcv, hall⟩ :=
    spatial_mollify K0 β0 u temp n0 dn0 hK0 hβ0 hn hdmeas hderiv hbound
  have hi : ∀ᵐ z ∂volume, f 0 z ≤ a * K0 * Real.exp (-β0 * ‖z.2‖ ^ 2) := by
    filter_upwards [hnb] with z hz
    rw [hf0, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz) ha.le
  obtain ⟨hf, hconv⟩ := weight_twelve hZ4 hZ5 hp₀ ha htemp (mul_pos ha hK0) hβ0 hf₀ hi hconv₀
  let B := a * (K0 + D)
  let b₀ := min β0 d
  have hB : 0 < B := by unfold B; positivity
  have hb₀ : 0 < b₀ := lt_min hβ0 hd
  have hi' : ∀ᵐ z ∂volume, f 0 z ≤ B * Real.exp (-b₀ * ‖z.2‖ ^ 2) := by
    filter_upwards [hi] with z hz
    exact hz.trans (d_gauss_weaken (by positivity) (by unfold B; nlinarith)
      (min_le_left _ _) _)
  obtain ⟨δ, K, β, hδ, hK, hβ, hfamily⟩ :=
    uniform_family hZ4 hZ5 hCIP hGLPS3 ha htemp hB hb₀ hf hi' hconv
  have hpm : ∀ n, Measurable (p n) := fun n => (hall n).2.1.meas
  have hpg : ∀ n, HasSpatialGrad3D (p n) (dp n) := fun n => (hall n).2.2.2.2.1
  have hpb : ∀ n x, ‖dp n x‖ ≤ D * Real.exp (-d * ‖x.2‖ ^ 2) :=
    fun n x => (le_add_of_nonneg_left ((hall n).2.1.nn x)).trans ((hall n).2.2.2.2.2 x)
  have hev := approximate_flux hD hd ha hδ hpm hmeas hpg hpb hcv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hex (n : ℕ) : ∃ h : SpacePath, IsMild3DSol 12 h ∧ h 0 = (fun x => a * p (n + N) x) ∧
      ∀ t ≥ 0, ∀ᵐ x ∂volume, h t x ≤ K * Real.exp (-β * ‖x.2‖ ^ 2) := by
    have hnear := hN (n + N) (Nat.le_add_left N n)
    refine hfamily _ (measurable_const.mul (hpm _))
      (fun z => mul_nonneg ha.le ((hall _).2.1.nn z)) ?_ (by rw [hf0]; exact hnear.1)
      (by rw [hf0]; exact hnear.2)
    filter_upwards with x
    have hpx := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hall (n + N)).2.2.2.2.2 x)
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpx.trans
      (d_gauss_weaken hD.le (by linarith) (min_le_right _ _) _)) ha.le
  choose F hF using hex
  obtain ⟨L, l, hL, hl, _, hfg⟩ :=
    gaussian_of_convergence hZ4 hZ5 hp₀ ha htemp (mul_pos ha hK0) hβ0 hf₀ hi hconv₀
  let A := D + (K + L) / a
  let b := min d (min β l)
  have hA : 0 < A := by unfold A; positivity
  have hb : 0 < b := lt_min hd (lt_min hβ hl)
  have haA : K + L ≤ a * A := by
    unfold A
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨A, b, fun n => p (n + N), fun n => dp (n + N), F, hA, hb, hf, hconv, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hfg t ht] with x hx
    exact hx.trans (d_gauss_weaken hL.le (by linarith)
      ((min_le_right _ _).trans (min_le_right _ _)) _)
  · have hlim : Tendsto (fun n => ∫ x, ang x.2 ^ 2 * |p n x - n0 x|) atTop (𝓝 0) := by
      simp_rw [kin_abs]
      exact hcv.2.2
    exact hlim.comp (tendsto_add_atTop_nat N)
  · intro n
    obtain ⟨_, hm, hpc, hdpc, hg, _⟩ := hall (n + N)
    refine ⟨hm.mass, hpc, hdpc, hg, ?_, (hF n).1, (hF n).2.1, ?_⟩
    · intro x
      exact (hpb _ x).trans (d_gauss_weaken hD.le
        (le_add_of_nonneg_right (by positivity)) (min_le_left _ _) _)
    · intro t ht
      filter_upwards [(hF n).2.2 t ht] with x hx
      exact hx.trans (d_gauss_weaken hK.le (by linarith)
        ((min_le_right _ _).trans (min_le_left _ _)) _)

end BoltzmannRelaxation.PartII
