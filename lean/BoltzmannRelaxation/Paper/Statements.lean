-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
import BoltzmannRelaxation.Proofs.Barrier
import BoltzmannRelaxation.Proofs.PartA_Main
import BoltzmannRelaxation.Proofs.PartG
import BoltzmannRelaxation.Proofs.PartB_Near
import BoltzmannRelaxation.Proofs.PartC
import BoltzmannRelaxation.Proofs.PartD

@[expose] public section

/-!
# Main statements

Formal statements matching Theorems 2.1 (`thm:A`), 2.2 (`thm:B`), 2.3 (`thm:C`), 2.4 (`thm:G`),
2.5 (`thm:D`), and Lemma 4.1 (`lem:barrier`) of version 2 of
*Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From
Equilibrium They Start*.
-/

namespace BoltzmannRelaxation

open MeasureTheory
open scoped ENNReal

/-- **Lemma 4.1 (`lem:barrier`, Section 4):**
There are `R₂ ≥ 1` and an absolute constant `C > 0` such that for every `R ≥ R₂`, `C_* ≥ 0`,
every measurable `h : ℝ³ → ℝ` with `0 ≤ h ≤ Ψ_R`, and every `v ∈ ℝ³` with `|v| ≥ R`,
`Q⁺(h, h)(v) ≤ (1/2) ν_h(v) Ψ_R(v) + C C_* R⁻⁸ Ψ_R(v)`. -/
theorem lem_barrier
    (hZ5 : ZhuCarlemanZ5) :
    ∃ (R2 C : ℝ), 1 ≤ R2 ∧ 0 < C ∧
      ∀ (Cstar R : ℝ), 0 ≤ Cstar → R2 ≤ R →
        ∀ (h : Vec3 → ℝ), Measurable h →
          (∀ v, 0 ≤ h v) → (∀ v, h v ≤ barrierPsi Cstar R v) →
          ∀ v : Vec3, R ≤ ‖v‖ →
            Qplus h h v ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
              C * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v :=
  lem_barrier_proved hZ5

/-- **Theorem 2.1 (`thm:A`, Uniform bound, Section 2.2):**
Let `p > 6` and `H₀ ≥ 0`, and let `M` be a Maxwellian with mass `m₀ > 0`, mean velocity `u` and
temperature `temp > 0`. There is a constant `C > 0`, depending only on `p`, `H₀` and `M`, such that
for every mild planar solution `f` whose datum `f₀` has the moments of `M` and `H(f₀ | M) ≤ H₀`,
`‖f(t)‖_p ≤ C (1 + ‖f₀‖_p)` for all `t ≥ 0`. -/
theorem thm_A
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (p m0 : ℝ) (u : Vec3) (temp H0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hH0 : 0 ≤ H0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 u temp →
        relEntropy1D (f 0) (maxwellian m0 u temp) ≤ H0 →
        ∀ t ≥ 0, weightedNorm1D p (f t) ≤ C * (1 + weightedNorm1D p (f 0)) :=
  thm_A_proved hZ2 hZ4 hZ5 hZ6 p m0 u temp H0 hp hm0 htemp hH0

/-- **Theorem 2.4 (`thm:G`, Gaussian bound, Section 2.2):**
Under the standing assumptions (`p > 6`), suppose in addition that
`f₀(x, v) ≤ K₀ exp(-β₀ |v|²)` for a.e. `(x, v)` with some `K₀, β₀ > 0`.
Then there are `K > 0` and `β ∈ (0, β₀]` such that for all `t ≥ 0` and a.e. `(x, v)`,
`f(t, x, v) ≤ K exp(-β |v|²)`. -/
theorem thm_G
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (p m0 : ℝ) (u : Vec3) (temp K0 β0 : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) (hK0 : 0 < K0) (hβ0 : 0 < β0)
    (f : ℝ → Torus1 × Vec3 → ℝ)
    (hsol : IsMildPlanarSol p f)
    (hdat : PlanarDatum p (f 0) m0 u temp)
    (hgauss0 : ∀ᵐ xv : Torus1 × Vec3 ∂volume, f 0 xv ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) :
    ∃ (K β : ℝ), 0 < K ∧ 0 < β ∧ β ≤ β0 ∧
      ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, f t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) :=
  thm_G_proved hZ2 hZ4 hZ5 hZ6 p m0 u temp K0 β0 hp hm0 htemp hK0 hβ0 f hsol hdat hgauss0

/-- **Theorem 2.2 (`thm:B`, Exponential relaxation, Section 2.2):**
Let `p > 6` and let `M` be a global Maxwellian with mass `m₀ > 0`, mean velocity `u`, and
temperature `temp > 0`. There is a rate `λ > 0` depending only on `p` and `M` such that for
every mild planar solution `f` whose datum `f₀` has the moments of `M`, there exists `C > 0`
(depending on `f`) with `‖f(t) - M‖_p ≤ C exp(-λ t)` for all `t ≥ 0`. -/
theorem thm_B
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (p m0 : ℝ) (u : Vec3) (temp : ℝ)
    (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 u temp →
        ∃ C : ℝ, 0 < C ∧
          ∀ t ≥ 0,
            weightedNorm1D p (fun xv => f t xv - maxwellian m0 u temp xv.2) ≤
              C * Real.exp (-lam * t) :=
  thm_B_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 p m0 u temp hp hm0 htemp

/-- **Theorem 2.3 (`thm:C`, Three-dimensional perturbations, Section 2.2):**
Let `p > 6`, and let `f` be a mild planar solution whose datum `f₀` has positive mass and
temperature. There exists `r > 0`
(depending on `f`) such that for every measurable `h₀ ≥ 0` on `𝕋³ × ℝ³` with
`‖h₀ - liftPlanar f₀‖_p < r`, the 3D Boltzmann equation has a global mild solution `h ≥ 0`
with datum `h₀`, bounded in `‖·‖_p` on bounded time intervals. It is unique among these solutions
up to null sets at each time. Moreover, if `M_h` is the Maxwellian with the moments of `h₀`, then
`‖h(t) - M_h‖_p ≤ C exp(-λ t)` for all `t ≥ 0`, with `λ > 0` depending only on `p` and `M_h`. -/
theorem thm_C
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (p : ℝ) (hp : 6 < p) :
    ∃ (lamFn : ℝ → Vec3 → ℝ → ℝ),
      (∀ mh uh temph, 0 < mh → 0 < temph → 0 < lamFn mh uh temph) ∧
      ∀ (m0 : ℝ) (u : Vec3) (temp : ℝ) (f : ℝ → Torus1 × Vec3 → ℝ),
        0 < m0 → 0 < temp → IsMildPlanarSol p f → PlanarDatum p (f 0) m0 u temp →
      ∃ r : ℝ, 0 < r ∧
        ∀ (h0 : Torus3 × Vec3 → ℝ),
          Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
          weightedSupENN3D p (fun xv => h0 xv - liftPlanar (f 0) xv) < ENNReal.ofReal r →
          (∃ h : ℝ → Torus3 × Vec3 → ℝ,
            IsMild3DSol p h ∧ h 0 = h0 ∧
            (∀ h' : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol p h' → h' 0 = h0 →
              ∀ t ≥ 0, h' t =ᵐ[volume] h t) ∧
            (∃ (mh : ℝ) (uh : Vec3) (temph : ℝ),
              HasMoments3D h0 mh uh temph ∧
              ∃ C : ℝ, 0 < C ∧
                ∀ t ≥ 0,
                  weightedNorm3D p (fun xv => h t xv - maxwellian mh uh temph xv.2) ≤
                    C * Real.exp (-lamFn mh uh temph * t))) :=
  thm_C_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 p hp

/-- **Theorem 2.5 (`thm:D`, Relaxation for Newtonian hard spheres, Section 2.2):**
Fix `α > 0`. Let `n₀(x₁, v) ≥ 0` be measurable with unit mass and a measurable weak spatial
derivative `∂_{x₁} n₀` satisfying `n₀ + |∂_{x₁} n₀| ≤ K₀ exp(-β₀ |v|²)` a.e. for some
`K₀, β₀ > 0`, and let `M` be its Maxwellian.
There exist `C, λ, θ > 0`, with `θ` absolute and `C, λ` depending only on `α` and `n₀`, such that
for any `T(ε) → ∞` with `T(ε) = o((log |log ε|)^{1/2})`, all sufficiently small `ε > 0`, all
`t ∈ [0, T(ε)]`, and all integers `1 ≤ s ≤ |log ε|`,
`‖f_s(t) - M^{⊗ s}‖_{L¹} ≤ ε^θ + C s exp(-λ t)`.
In particular, for each fixed `s ≥ 1`, `‖f_s(T(ε)) - M^{⊗ s}‖_{L¹} → 0` as `ε → 0`. -/
theorem thm_D
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (dhm : DHMInput) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ (α K0 β0 : ℝ) (u : Vec3) (temp : ℝ)
        (n0 : Torus1 × Vec3 → ℝ) (dn0 : Torus1 × Vec3 → ℝ),
        0 < α → 0 < K0 → 0 < β0 → 0 < temp →
        Measurable n0 → (∀ z, 0 ≤ n0 z) →
        mass1D n0 = 1 → momentum1D n0 = (1 : ℝ) • u →
        energy1D n0 = (1 : ℝ) * (‖u‖ ^ 2 + 3 * temp) →
        Measurable dn0 →
        -- Weak derivative relation in `x₁`
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
          ∀ᵐ v : Vec3 ∂volume,
            ∫ r in Set.Ioc (0 : ℝ) 1, n0 ((r : Torus1), v) * deriv φ r =
              -∫ r in Set.Ioc (0 : ℝ) 1, dn0 ((r : Torus1), v) * φ r) →
        (∀ᵐ xv : Torus1 × Vec3 ∂volume,
          n0 xv + |dn0 xv| ≤ K0 * Real.exp (-β0 * ‖xv.2‖ ^ 2)) →
        ∃ (C lam : ℝ), 0 < C ∧ 0 < lam ∧
        ∀ T : ℝ → ℝ,
        Filter.Tendsto T (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop →
        Filter.Tendsto (fun ε => T ε / Real.sqrt (Real.log |Real.log ε|))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (∀ ε ∈ Set.Ioo (0 : ℝ) ε0,
            ∀ t ∈ Set.Icc (0 : ℝ) (T ε),
              ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                (∫ z : Fin s → Torus3 × Vec3,
                  |dhm.corr (liftPlanar n0) α ε t s z -
                    tensorPowVel (maxwellian 1 u temp) s z|)
                  ≤ ε ^ θ + C * (s : ℝ) * Real.exp (-lam * t)) ∧
          (∀ s : ℕ, 1 ≤ s →
            Filter.Tendsto
              (fun ε => ∫ z : Fin s → Torus3 × Vec3,
                |dhm.corr (liftPlanar n0) α ε (T ε) s z -
                  tensorPowVel (maxwellian 1 u temp) s z|)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  obtain ⟨θ, hθ, hθ'⟩ := thm_D_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 dhm
  refine ⟨θ, hθ, ?_⟩
  intro α K0 β0 u temp n0 dn0 hα hK hβ ht hm hn hmass hmom hen hdn hd hg
  have hw : weightedSupENN1D 12 n0 < ⊤ := by
    obtain ⟨A, _, hA⟩ := gaussian_weighted_bound (by norm_num : (0:ℝ) ≤ 12) hK hβ
    refine lt_of_le_of_lt (b := ENNReal.ofReal A) ?_ ENNReal.ofReal_lt_top
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hg] with z hz
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (hn z)]
    exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans hz)
      (Real.rpow_nonneg (ang_pos z.2).le (12 : ℝ))).trans (hA z.2)
  exact hθ' α K0 β0 u temp n0 dn0 hα hK hβ ht
    ⟨by norm_num, hm, hn, zero_lt_one, ht, hw, hmass, hmom, hen⟩ hdn hd hg

end BoltzmannRelaxation
