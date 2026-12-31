-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.KineticApprox
import all BoltzmannRelaxation.Proofs.KineticApprox
import all BoltzmannRelaxation.Proofs.PartD

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Theorem 2.10. The limiting Maxwellian has the moments of the unit-mass
profile. The absolute power is chosen before the profile and the collision rate.
The exponential constants are chosen before the observation window. -/
theorem newton_spatial
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (dhm : DHMInput) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (α : ℝ) (n0 : Torus3 × Vec3 → ℝ) (u : Vec3) (temp : ℝ),
        0 < α → Measurable n0 → (∀ z, 0 ≤ n0 z) → HasMoments3D n0 1 u temp →
        (∃ (K0 β0 : ℝ) (dn0 : Torus3 × Vec3 → Vec3), 0 < K0 ∧ 0 < β0 ∧
          Measurable dn0 ∧ WeakGradient n0 dn0 ∧
          ∀ᵐ z ∂volume, n0 z + ‖dn0 z‖ ≤ K0 * Real.exp (-β0 * ‖z.2‖ ^ 2)) →
        (∃ (p : ℝ) (f : ℝ → Torus3 × Vec3 → ℝ), 6 < p ∧ IsMild3DSol p f ∧
          f 0 = (fun z => Real.pi * α * n0 z) ∧
          Tendsto (fun t => weightedNorm3D p
            (fun z => f t z - maxwellian (Real.pi * α) u temp z.2)) atTop (𝓝 0)) →
        ∃ (C lam : ℝ), 0 < C ∧ 0 < lam ∧
        ∀ T : ℝ → ℝ,
        Tendsto T (nhdsWithin 0 (Ioi 0)) atTop →
        Tendsto (fun ε => T ε / Real.sqrt (Real.log |Real.log ε|))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (∀ ε ∈ Ioo (0 : ℝ) ε0,
            ∀ t ∈ Icc (0 : ℝ) (T ε),
              ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                (∫ z : Fin s → Torus3 × Vec3,
                  |dhm.corr n0 α ε t s z -
                    tensorPowVel (maxwellian 1 u temp) s z|)
                  ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t)) ∧
          (∀ s : ℕ, 1 ≤ s →
            Tendsto
              (fun ε => ∫ z : Fin s → Torus3 × Vec3,
                |dhm.corr n0 α ε (T ε) s z -
                  tensorPowVel (maxwellian 1 u temp) s z|)
              (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  classical
  obtain ⟨θ₀, hθ₀, hdhm⟩ := dhm.thm1
  let θ := min (θ₀ / 2) 1
  have hθ : 0 < θ := lt_min (by linarith) zero_lt_one
  have hθlt : θ < θ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ1 : θ ≤ 1 := min_le_right _ _
  refine ⟨θ, hθ, ?_⟩
  intro α n0 u temp hα hmeas hnn hdat hreg hgood
  obtain ⟨K0, β0, dn0, hK0, hβ0, hdmeas, hderiv, hbound⟩ := hreg
  obtain ⟨p₀, f, hp₀, hf₀, hf0, hconv₀⟩ := hgood
  have htemp := hdat.htemp
  obtain ⟨A, β, C2, C, lam, p, n, dp, g,
    hA, hβ, hC2, hC, hlam, hpconv, hm0, hfamily, hg, hMmass⟩ :=
    sp_kinetic_approximation hZ4 hZ5 hCIP hGLPS3 α K0 β0 u temp n0 dn0
      hα hK0 hβ0 htemp hdat hmeas hnn hdmeas hderiv hbound p₀ hp₀ f hf₀ hf0 hconv₀
  refine ⟨C, lam, hC, hlam, fun T hT hslow => ?_⟩
  obtain ⟨r, hr, hBG⟩ := hdhm α β A T hα hβ hA hslow
  let D := C2 * (4 * Real.pi / 3)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨δ, hδ, habs⟩ := d_absorb θ₀ θ D hθ hθlt hθ1 hD
  let ε0 := min r (min δ (1 / 2))
  have hε0 : 0 < ε0 := lt_min hr (lt_min hδ (by norm_num))
  let M : (Torus3 × Vec3) → ℝ := fun x => maxwellian 1 u temp x.2
  have hM : ∀ x, 0 ≤ M x :=
    fun x => (maxwellian_pos zero_lt_one htemp u x.2).le
  have hMi : Integrable M := d_int_of_mass hMmass
  have hpnonneg : ∀ k x, 0 ≤ p k x := by
    intro k x
    have hk := hfamily k
    have hnn := hk.2.2.1.2.2.1 0 le_rfl x
    rw [hk.2.1] at hnn
    exact hnn
  have hpmass : ∀ k, (∫ x, p k x) = 1 := fun k => (hfamily k).1
  have hn0 : ∀ x, 0 ≤ n0 x := hnn
  let E : ℝ → ℝ → ℕ → ℝ := fun ε t s =>
    ∫ z : Fin s → (Torus3 × Vec3),
      |dhm.corr n0 α ε t s z -
        tensorPowVel (maxwellian 1 u temp) s z|
  have hmain : ∀ ε ∈ Ioo (0 : ℝ) ε0,
      ∀ t ∈ Icc (0 : ℝ) (T ε),
        ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
          E ε t s ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t) := by
    intro ε hε t ht s hs hslog
    have he := hε.1
    have her : ε < r := (lt_min_iff.mp hε.2).1
    have hed : ε < δ := (lt_min_iff.mp (lt_min_iff.mp hε.2).2).1
    have hehalf : ε ≤ 1 / 2 :=
      (lt_min_iff.mp (lt_min_iff.mp hε.2).2).2.le
    obtain ⟨htconv, htmass, htpos, hgm, hgmeas, hgdens, hrelax⟩ :=
      hg t ht.1
    have hnt : ∀ k x, 0 ≤ n k t x :=
      fun k x => (hfamily k).2.2.1.2.2.1 t ht.1 x
    have hcorr := d_corr_conv dhm α ε t s hα he ht.1
      hpconv hpnonneg hn0 hpmass hm0
    have hten := d_conv_tensor htconv hnt htpos htmass hgm s
    have hind := d_conv_indicator hten (d_admissible_meas s ε)
    have hstep3 :
        (∫ z : Fin s → (Torus3 × Vec3),
          |dhm.corr n0 α ε t s z -
            (admissibleSet s ε).indicator (tensorPow3D (g t) s) z|) ≤
          ε ^ θ₀ := by
      apply d_limit_comparison hcorr hind
      intro k
      obtain ⟨hm, hnzero, hsol, hgrad, hcont, hng, hdg⟩ := hfamily k
      exact hBG (p k) (n k) (dp k) hm hnzero hsol hgrad hcont hng hdg
        ε ⟨he, her⟩ t ht s hs hslog
    have hstep4 := l1_admissible_complement_le s C2 ε hC2 he hehalf
      (g t) hgmeas htpos htconv.1 hgm hgdens
    have hstep5 := l1_tensorPow_sub_le s (g t) M htpos hM
      htconv.1 hMi hgm hMmass
    have hstep4' :
        (∫ z : Fin s → (Torus3 × Vec3),
          |(admissibleSet s ε).indicator (tensorPow3D (g t) s) z -
            tensorPow3D (g t) s z|) ≤ D * (s : ℝ) ^ 2 * ε ^ 3 := by
      simpa only [D, abs_sub_comm] using hstep4
    have hstep5' :
        (∫ z : Fin s → (Torus3 × Vec3),
          |tensorPow3D (g t) s z - tensorPow3D M s z|) ≤
          C * (s : ℝ) * Real.exp (-lam * t) := by
      calc
        _ ≤ (s : ℝ) * (∫ x, |g t x - M x|) := hstep5
        _ ≤ (s : ℝ) * (C * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_left hrelax (Nat.cast_nonneg s)
        _ = _ := by ring
    have hMten := d_tensor_int s (g := M) hMmass
    have htri₁ := d_l1_triangle hcorr.1 hind.1 hMten
    have htri₂ := d_l1_triangle hind.1 hten.1 hMten
    have ha := habs ε ⟨he, hed⟩ s hslog
    change (∫ z : Fin s → (Torus3 × Vec3),
      |dhm.corr n0 α ε t s z - tensorPow3D M s z|) ≤ _
    calc
      _ ≤ (∫ z : Fin s → (Torus3 × Vec3),
          |dhm.corr n0 α ε t s z -
            (admissibleSet s ε).indicator (tensorPow3D (g t) s) z|) +
          ∫ z : Fin s → (Torus3 × Vec3),
            |(admissibleSet s ε).indicator (tensorPow3D (g t) s) z -
              tensorPow3D M s z| := htri₁
      _ ≤ ε ^ θ₀ + (D * (s : ℝ) ^ 2 * ε ^ 3 +
          C * (s : ℝ) * Real.exp (-lam * t)) :=
        add_le_add hstep3 (htri₂.trans (add_le_add hstep4' hstep5'))
      _ ≤ _ := by
        rw [← add_assoc]
        exact add_le_add_left ha _
  refine ⟨ε0, hε0, hmain, ?_⟩
  intro s hs
  exact d_fixed_limit θ C lam ε0 hθ hlam hε0 T hT E
    (fun ε t s => integral_nonneg (fun _ => abs_nonneg _)) hmain s hs

end BoltzmannRelaxation.PartII
