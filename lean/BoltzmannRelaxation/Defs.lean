-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Core definitions

Concrete Mathlib definitions for the hard-sphere Boltzmann equation on the one-dimensional torus
`𝕋 = ℝ/ℤ` and three-dimensional torus `𝕋³ = (ℝ/ℤ)³` with velocity space `ℝ³`, following
*Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From
Equilibrium They Start* (version 2).

The results of others (Zhu `arXiv:2612.02164v1`, Golse--Lions--Perthame--Sentis
1988, Bouchut--Desvillettes 1998, Cercignani--Illner--Pulvirenti 1994, Deng--Hani--Ma
`arXiv:2503.01800`) are stated with these definitions and appear as explicit hypotheses of
the theorems. There are no custom axioms.
-/

namespace BoltzmannRelaxation

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Spaces and measures -/

/-- Three-dimensional velocity space `ℝ³` with the Euclidean norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- One-dimensional unit torus `𝕋 = ℝ/ℤ` with Haar probability measure. -/
abbrev Torus1 := AddCircle (1 : ℝ)

/-- Three-dimensional unit torus `𝕋³ = (ℝ/ℤ)³` with product Haar probability measure. -/
abbrev Torus3 := Fin 3 → AddCircle (1 : ℝ)

/-- Unit sphere `𝕊² ⊂ ℝ³`. -/
noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1

/-- Standard surface area measure on `𝕊²` (total mass `4π`, via `Measure.toSphere`). -/
noncomputable def sphereArea : Measure Sphere2 :=
  (volume : Measure Vec3).toSphere

/-- Uniform probability measure `dσ` on `𝕊²` (total mass `1`). -/
noncomputable def sphereProb : Measure Sphere2 :=
  (sphereArea Set.univ)⁻¹ • sphereArea

/-- Scalar Japanese bracket `⟨r⟩ = (1 + r²)^{1/2}`. -/
noncomputable def angR (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

/-- Velocity Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def ang (v : Vec3) : ℝ :=
  angR ‖v‖

/-! ### Hard-sphere collision kinematics and operators -/

/-- Post-collisional velocity `v' = (v + w)/2 + (|v - w|/2) σ`. -/
noncomputable def vPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ

/-- Post-collisional partner velocity `w' = (v + w)/2 - (|v - w|/2) σ`. -/
noncomputable def wPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ

/-- Hard-sphere gain operator `Q⁺(g, h)(v) = ∫_{ℝ³ × 𝕊²} |v - w| g(v') h(w') dw dσ`. -/
noncomputable def Qplus (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2,
    ‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb

/-- Extended-real gain integral `Q⁺(g, h)(v) ∈ [0, ∞]` for nonnegative functions. -/
noncomputable def QplusENN (g h : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1))) ∂sphereProb

/-- Collision frequency `ν_g(v) = ∫_{ℝ³} |v - w| g(w) dw`. -/
noncomputable def nu (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ‖v - w‖ * g w

/-- Extended-real collision frequency `ν_g(v) ∈ [0, ∞]`. -/
noncomputable def nuENN (g : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * g w)

/-- Hard-sphere collision operator `Q(g, g) = Q⁺(g, g) - g ν_g`. -/
noncomputable def Q (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus g g v - g v * nu g v

/-- Symmetric bilinear collision operator `Q(g, h) = ½(Q⁺(g,h) + Q⁺(h,g) - g ν_h - h ν_g)`. -/
noncomputable def Qbilin (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (Qplus g h v + Qplus h g v - g v * nu h v - h v * nu g v)

/-! ### Explicit measurable orthonormal frame on `ω^⊥` for the Carleman formula -/

/-- Standard basis vector `e_i ∈ ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Cross product on `Vec3`. -/
noncomputable def cross3 (a b : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- First orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE1 (ω : Vec3) : Vec3 :=
  let ref : Vec3 := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
  let proj : Vec3 := ref - (inner ℝ ref ω) • ω
  (‖proj‖)⁻¹ • proj

/-- Second orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE2 (ω : Vec3) : Vec3 :=
  cross3 ω (orthoE1 ω)

/-- Unit vector in `𝕊² ∩ ω^⊥` parameterized by angle `θ ∈ (0, 2π]`. -/
noncomputable def orthoDir (ω : Sphere2) (θ : ℝ) : Vec3 :=
  Real.cos θ • orthoE1 ω.1 + Real.sin θ • orthoE2 ω.1

/-! ### Weighted norms, Maxwellians, moments, entropy, and dissipation -/

/-- Weighted essential supremum norm `‖g‖_p` on `𝕋 × ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENN1D (p : ℝ) (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume

/-- Real-valued weighted supremum norm `‖g‖_p` on `𝕋 × ℝ³`. -/
noncomputable def weightedNorm1D (p : ℝ) (g : Torus1 × Vec3 → ℝ) : ℝ :=
  (weightedSupENN1D p g).toReal

/-- Weighted essential supremum norm `‖g‖_p` on `𝕋³ × ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENN3D (p : ℝ) (g : Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume

/-- Real-valued weighted supremum norm `‖g‖_p` on `𝕋³ × ℝ³`. -/
noncomputable def weightedNorm3D (p : ℝ) (g : Torus3 × Vec3 → ℝ) : ℝ :=
  (weightedSupENN3D p g).toReal

/-- Weighted essential supremum norm `‖g‖_p` on `ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENNVel (p : ℝ) (g : Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) volume

/-- Real-valued weighted supremum norm `‖g‖_p` on `ℝ³`. -/
noncomputable def weightedNormVel (p : ℝ) (g : Vec3 → ℝ) : ℝ :=
  (weightedSupENNVel p g).toReal

/-- Global Maxwellian with mass `m₀ > 0`, mean velocity `u ∈ ℝ³`, and temperature `temp > 0`. -/
noncomputable def maxwellian (m0 : ℝ) (u : Vec3) (temp : ℝ) (v : Vec3) : ℝ :=
  m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))

/-- Total mass of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def mass1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, g xv

/-- Total momentum of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def momentum1D (g : Torus1 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus1 × Vec3, g xv • xv.2

/-- Total kinetic energy `∫ |v|² g dx dv` of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def energy1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, ‖xv.2‖ ^ 2 * g xv

/-- Relative entropy `H(g | M) = ∫ (g log(g / M) - g + M) dv dx` on `𝕋 × ℝ³`. -/
noncomputable def relEntropy1D (g : Torus1 × Vec3 → ℝ) (M : Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, (g xv * Real.log (g xv / M xv.2) - g xv + M xv.2)

/-- Entropy-dissipation integrand `(y - z) log(y / z) ∈ [0, ∞]`, equal to `0` if `y = z = 0`
and `⊤` if exactly one of `y, z` vanishes (Lemma 3.1 / `lem:H`). -/
noncomputable def dissipTerm (y z : ℝ) : ℝ≥0∞ :=
  if y = 0 ∧ z = 0 then 0
  else if y ≤ 0 ∨ z ≤ 0 then ⊤
  else ENNReal.ofReal ((y - z) * Real.log (y / z))

/-- Entropy dissipation functional `𝔇(g) ∈ [0, ∞]` on `𝕋 × ℝ³` (eq. (3.1)). -/
noncomputable def dissipation1D (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) *
    ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dissipTerm (g (x, v) * g (x, w))
          (g (x, vPost v w σ.1) * g (x, wPost v w σ.1))
      ∂sphereProb

/-- Collision imbalance integral `K(f, a, b) = ∫_a^b ∫ |v - w| |f' f'_* - f f_*| dσ dw dv dx dt`
(Lemma 3.2 / `lem:K`). -/
noncomputable def collisionImbalance1D (f : ℝ → Torus1 × Vec3 → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc a b, ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ *
      |f t (x, vPost v w σ.1) * f t (x, wPost v w σ.1) - f t (x, v) * f t (x, w)|)
    ∂sphereProb

/-! ### Mild solutions on `𝕋 × ℝ³` and `𝕋³ × ℝ³` -/

/-- Characteristic shift on `𝕋`: `x ↦ x + t v₁`. -/
def shift1D (t : ℝ) (xv : Torus1 × Vec3) : Torus1 × Vec3 :=
  (xv.1 + ((t * xv.2 0 : ℝ) : Torus1), xv.2)

/-- Characteristic shift on `𝕋³`: `x ↦ x + t v`. -/
def shift3D (t : ℝ) (xv : Torus3 × Vec3) : Torus3 × Vec3 :=
  (fun i => xv.1 i + ((t * xv.2 i : ℝ) : Torus1), xv.2)

/-- A nonnegative, jointly measurable mild solution of the planar hard-sphere Boltzmann equation
`∂_t f + v₁ ∂_x f = Q(f, f)` on `[0, ∞) × 𝕋 × ℝ³`, bounded in `‖·‖_p` on bounded time intervals
(Section 2.1). -/
structure IsMildPlanarSol (p : ℝ) (f : ℝ → Torus1 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv
  bounded_on_Icc : ∀ T ≥ 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, weightedSupENN1D p (f t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
    IntervalIntegrable
      (fun s => Q (fun u => f s ((shift1D s xv).1, u)) xv.2) volume 0 t ∧
    f t (shift1D t xv) =
      f 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => f s ((shift1D s xv).1, u)) xv.2

/-- A nonnegative, jointly measurable mild solution of the three-dimensional hard-sphere Boltzmann
equation `∂_t h + v · ∇_x h = Q(h, h)` on `[0, ∞) × 𝕋³ × ℝ³`, bounded in `‖·‖_p` on bounded time
intervals. -/
structure IsMild3DSol (p : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ h t xv
  bounded_on_Icc : ∀ T ≥ 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
    IntervalIntegrable
      (fun s => Q (fun u => h s ((shift3D s xv).1, u)) xv.2) volume 0 t ∧
    h t (shift3D t xv) =
      h 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2

/-- Standing assumptions on planar initial data `f₀` and its associated Maxwellian `M`
(Section 2.1): `p > 6`, `f₀ ≥ 0` measurable, positive mass, `‖f₀‖_p < ∞`, and `M` is the
Maxwellian with the mass, momentum, and energy of `f₀`. -/
structure PlanarDatum (p : ℝ) (f0 : Torus1 × Vec3 → ℝ)
    (m0 : ℝ) (u : Vec3) (temp : ℝ) : Prop where
  hp : 6 < p
  meas : Measurable f0
  nonneg : ∀ xv, 0 ≤ f0 xv
  hm0 : 0 < m0
  htemp : 0 < temp
  finite_norm : weightedSupENN1D p f0 < ⊤
  eq_mass : mass1D f0 = m0
  eq_momentum : momentum1D f0 = m0 • u
  eq_energy : energy1D f0 = m0 * (‖u‖ ^ 2 + 3 * temp)

/-! ### Barrier function `Ψ_R` (Section 4, eq. (4.2)) -/

/-- The Gaussian-tail barrier `Ψ_R(v)` of Section 4 (eq. (4.2)):
`Ψ_R(v) = C_* ⟨v⟩⁻¹²` for `|v| ≤ R`, and
`Ψ_R(v) = C_* ⟨R⟩⁻¹² (|v|/R)⁻³ exp(-6(|v|²/R² - 1))` for `|v| > R`. -/
noncomputable def barrierPsi (Cstar R : ℝ) (v : Vec3) : ℝ :=
  if ‖v‖ ≤ R then
    Cstar * ang v ^ (-12 : ℝ)
  else
    Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
      Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))

/-! ### Results of Zhu (`arXiv:2612.02164v1`) that the theorems take as hypotheses -/

/-- **Zhu (`arXiv:2612.02164v1`), eq. (4.1) (Carleman representation, eq. (3.5) of the paper):**
For all nonnegative measurable `g, h : ℝ³ → ℝ` and every `v ∈ ℝ³`,
`Q⁺(g, h)(v) = (1/π) ∫_{𝕊²} ∫_{𝕊² ∩ ω^⊥} ∫₀^∞ ∫₀^∞ s g(v + sω) r h(v + re) dr ds de dω`
as extended-real integrals. -/
def ZhuCarlemanZ5 : Prop :=
  ∀ (g h : Vec3 → ℝ), Measurable g → Measurable h →
    (∀ v, 0 ≤ g v) → (∀ v, 0 ≤ h v) →
    ∀ v : Vec3,
      QplusENN g h v =
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ s in Set.Ioi (0 : ℝ),
                ∫⁻ r in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (s * g (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))))
            ∂sphereArea

/-- **Zhu (`arXiv:2612.02164v1`), Lemma 4.1 (eq. (3.3) of the paper):**
For every `p > 6`, there exist `η ∈ (0, 1/2)` and `C_p > 0` depending only on `p` such that
for every nonnegative measurable `F : ℝ³ → ℝ` with `‖⟨·⟩^p F‖_∞ < ∞` and every `v ∈ ℝ³`,
`⟨v⟩^p Q⁺(F, F)(v) ≤ ‖⟨·⟩^p F‖_∞ [(1 - η) ν_F(v) + C_p ∫_{⟨w⟩ ≥ η ⟨v⟩} |w₁ - v₁| F(w) dw]`. -/
def ZhuGainLossZ4 : Prop :=
  ∀ p : ℝ, 6 < p →
    ∃ η Cp : ℝ, 0 < η ∧ η < (1 / 2 : ℝ) ∧ 0 < Cp ∧
      ∀ (F : Vec3 → ℝ), Measurable F → (∀ v, 0 ≤ F v) →
        weightedSupENNVel p F < ⊤ →
        ∀ v : Vec3,
          ang v ^ p * Qplus F F v ≤
            weightedNormVel p F *
              ((1 - η) * nu F v +
                Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w},
                  |w 0 - v 0| * F w)

/-- **Zhu (`arXiv:2612.02164v1`), Lemma 3.2 (used in Lemma 3.2 / `lem:K` of the paper):**
For any `p > 6`, `m₀ > 0`, `temp > 0`, `H₀ ≥ 0`, there is a fixed Gaussian
`g(v) = c_g exp(-a_g |v|²)` and a constant `C_Z2 > 0` depending only on `H₀, m₀, temp` such that
every mild planar solution `f` with mean velocity `0`, moments `(m₀, 0, temp)`, and
`H(f₀ | M) ≤ H₀` satisfies on every `[0, T]` with `T ≥ 1`,
`∫_0^T ∫_{𝕋 × ℝ³ × ℝ³} |v - w| (f - g)_+ (f_* - g_*)_+ ≤ C_Z2 T`. -/
def ZhuCollisionBoundZ2 : Prop :=
  ∀ (p m0 temp H0 : ℝ), 6 < p → 0 < m0 → 0 < temp → 0 ≤ H0 →
    ∃ (cg ag CZ2 : ℝ), 0 < cg ∧ 0 < ag ∧ 0 < CZ2 ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 0 temp →
        relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0 →
        ∀ T : ℝ, 1 ≤ T →
          (∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3,
            ENNReal.ofReal (‖v - w‖ *
              max (f t (x, v) - cg * Real.exp (-ag * ‖v‖ ^ 2)) 0 *
              max (f t (x, w) - cg * Real.exp (-ag * ‖w‖ ^ 2)) 0))
            ≤ ENNReal.ofReal (CZ2 * T)

/-- **Zhu (`arXiv:2612.02164v1`), Theorem 1.1 & Corollary 1.2 (Section 2.1 & eq. (3.2) of the paper):**
For any `p > 6`, `m₀ > 0`, `temp > 0`, `H₀ ≥ 0`:
1. Every initial datum `f₀` with `PlanarDatum p f₀ m₀ 0 temp` admits a global mild planar solution
   `f` with `f 0 = f₀` (`IsMildPlanarSol p f`);
2. There exists `Λ : ℝ → ℝ` with `Λ(T) ≥ 1` depending only on `p, H₀, m₀, temp` such that every
   mild planar solution `f` with `PlanarDatum p (f 0) m₀ 0 temp` and `H(f₀ | M) ≤ H₀` satisfies
   `sup_{s ∈ [0, T]} ‖f(s)‖_p ≤ Λ(T) ‖f(0)‖_p` for all `T > 0`. -/
def ZhuExpGrowthZ6 : Prop :=
  ∀ (p m0 temp H0 : ℝ), 6 < p → 0 < m0 → 0 < temp → 0 ≤ H0 →
    (∀ f0 : Torus1 × Vec3 → ℝ, PlanarDatum p f0 m0 0 temp →
      ∃ f : ℝ → Torus1 × Vec3 → ℝ, IsMildPlanarSol p f ∧ f 0 = f0) ∧
    ∃ Λ : ℝ → ℝ, (∀ T > 0, 1 ≤ Λ T) ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f →
        PlanarDatum p (f 0) m0 0 temp →
        relEntropy1D (f 0) (maxwellian m0 0 temp) ≤ H0 →
        ∀ T : ℝ, 0 < T →
          ∀ s ∈ Set.Icc (0 : ℝ) T,
            weightedNorm1D p (f s) ≤ Λ T * weightedNorm1D p (f 0)

/-! ### Three-dimensional moments, lifting, and spatial flux norm (Sections 5–6) -/

/-- Lift a planar distribution `g(x₁, v)` on `𝕋 × ℝ³` to `𝕋³ × ℝ³`. -/
def liftPlanar (g : Torus1 × Vec3 → ℝ) (xv : Torus3 × Vec3) : ℝ :=
  g (xv.1 0, xv.2)

/-- Total mass of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def mass3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, h xv

/-- Total momentum of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def momentum3D (h : Torus3 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus3 × Vec3, h xv • xv.2

/-- Total kinetic energy `∫ |v|² h dx dv` of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def energy3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, ‖xv.2‖ ^ 2 * h xv

/-- `M_h = maxwellian m0 u temp` has the same mass, momentum, and energy as `h₀` on `𝕋³ × ℝ³`. -/
structure HasMoments3D (h0 : Torus3 × Vec3 → ℝ) (m0 : ℝ) (u : Vec3) (temp : ℝ) : Prop where
  hm0 : 0 < m0
  htemp : 0 < temp
  eq_mass : mass3D h0 = m0
  eq_momentum : momentum3D h0 = m0 • u
  eq_energy : energy3D h0 = m0 * (‖u‖ ^ 2 + 3 * temp)

/-- Spatial supremum of the first velocity moment `𝔫[g] = ess sup_x ∫ ⟨w⟩ |g(x, w)| dw`
(Section 6.1). -/
noncomputable def fluxNorm3D (g : Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun x : Torus3 => ∫⁻ w : Vec3, ENNReal.ofReal (ang w * |g (x, w)|)) volume

/-! ### Results of others that Sections 5 and 7 use, taken as hypotheses -/

/-- **Golse–Lions–Perthame–Sentis (1988), Velocity Averaging Lemma** for free transport on
`(0, 1) × 𝕋 × ℝ³` (used in `prop:L1` Step 1): for a sequence `g_n` uniformly bounded in `L^∞`,
solving free transport `(∂_t + v₁ ∂_x) g_n = 0` and converging weakly-`*` in `L^∞` to `G`,
for every continuous compactly supported `φ : ℝ³ → ℝ` and every `C¹` time cutoff `χ` with
`tsupport χ ⊆ (0, 1)`, the localized velocity averages `χ(t) ∫ g_n φ dv` converge strongly in
`L¹((0, 1) × 𝕋)` to `χ(t) ∫ G φ dv`. -/
def GLPSPlanar : Prop :=
  ∀ (W : ℝ), 0 ≤ W →
    ∀ (gn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ),
      (∀ n, Measurable (Function.uncurry (gn n))) →
      Measurable (Function.uncurry G) →
      (∀ n t xv, 0 ≤ gn n t xv ∧ gn n t xv ≤ W) →
      (∀ t xv, 0 ≤ G t xv ∧ G t xv ≤ W) →
      (∀ n, ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gn n t (shift1D t xv) = gn n 0 xv) →
      (∀ ψ : ℝ × Torus1 × Vec3 → ℝ, IntegrableOn ψ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) volume →
        Filter.Tendsto
          (fun n => ∫ txv in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
            gn n txv.1 txv.2 * ψ txv)
          Filter.atTop
          (nhds (∫ txv in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
            G txv.1 txv.2 * ψ txv))) →
      ∀ (φ : Vec3 → ℝ) (χ : ℝ → ℝ),
        Continuous φ → HasCompactSupport φ →
        ContDiff ℝ 1 χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
        Filter.Tendsto
          (fun n => ∫⁻ tx in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus1),
            ENNReal.ofReal (|χ tx.1| *
              |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v|))
          Filter.atTop (nhds 0)

/-- **Bouchut–Desvillettes (1998), Theorem 2.1 (`α = 1`):**
For hard spheres in dimension three, `Q⁺(g, g)` gains one derivative in `v`: there is an
absolute constant `C > 0` such that for every nonnegative measurable `g : ℝ³ → ℝ` with
`∫ (1 + |v|)⁴ g(v)² dv < ∞` and every velocity shift `h ∈ ℝ³`,
`‖Q⁺(g, g)(· + h) - Q⁺(g, g)‖_{L²(ℝ³)}² ≤ C |h|² (∫ (1 + |v|)⁴ g(v)² dv)²`. -/
def BDGainCompactness : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) < ⊤ →
      ∀ h : Vec3,
        (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2)) ≤
          ENNReal.ofReal (C * ‖h‖ ^ 2) *
            (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) ^ 2

/-- **Cercignani–Illner–Pulvirenti (1994), Chapter 3** (used in `prop:L1` Step 3 & `lem:grad`(ii)):
(i) Every measurable `g > 0` with finite mass and energy satisfying `g(v)g(w) = g(v')g(w')` a.e.
is a.e. a Maxwellian;
(ii) Every measurable collision invariant `u(v') + u(w') = u(v) + u(w)` a.e. is a.e. of the form
`a + ⟨b, v⟩ + c |v|²`. -/
structure CIPChapter3 : Prop where
  maxwellian_of_boltzmann_eq :
    ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 < g v) →
      Integrable g → Integrable (fun v => ‖v‖ ^ 2 * g v) →
      (∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
        g vwσ.1.1 * g vwσ.1.2 = g (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) * g (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1)) →
      ∃ (m0 : ℝ) (u : Vec3) (temp : ℝ), 0 < m0 ∧ 0 < temp ∧ g =ᵐ[volume] maxwellian m0 u temp
  collision_invariant :
    ∀ u : Vec3 → ℝ, Measurable u →
      (∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
        u (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) + u (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1) =
          u vwσ.1.1 + u vwσ.1.2) →
      ∃ (a c : ℝ) (b : Vec3), ∀ᵐ v : Vec3 ∂volume,
        u v = a + inner ℝ b v + c * ‖v‖ ^ 2

/-- **Golse–Lions–Perthame–Sentis (1988), `L²` Velocity Averaging Lemma** on
`(0, 1) × 𝕋³ × ℝ³` (used in `lem:linear` Step 1): uses extended-real `∫⁻` norms on `g_n`, `g`,
and `S_n` so genuine `L²(M⁻¹)` and `L²(ν⁻¹ M⁻¹)` integrability is enforced for both `g_n` and `g`
(with no `integral_undef` degeneracy), and localizes in time by a `C¹` cutoff `χ` with
`tsupport χ ⊆ (0, 1)`. -/
def GLPS3DL2 : Prop :=
  ∀ (m0 : ℝ) (u : Vec3) (temp : ℝ), 0 < m0 → 0 < temp →
    let M := maxwellian m0 u temp
    ∀ (gn : ℕ → ℝ → Torus3 × Vec3 → ℝ) (g : ℝ → Torus3 × Vec3 → ℝ),
      (∀ n, Measurable (Function.uncurry (gn n))) →
      Measurable (Function.uncurry g) →
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫⁻ xv : Torus3 × Vec3, ENNReal.ofReal ((gn n t xv) ^ 2 / M xv.2)) ≤ 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫⁻ xv : Torus3 × Vec3, ENNReal.ofReal ((g t xv) ^ 2 / M xv.2)) ≤ 1) →
      (∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
        ∀ ψ : ℝ × Torus3 → ℝ, Continuous ψ →
        Filter.Tendsto
          (fun n => ∫ tx in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3),
            ψ tx * ∫ v : Vec3, (gn n tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * φ v)
          Filter.atTop (nhds 0)) →
      -- Source `S_n = ∂_t g_n + v · ∇_x g_n` vanishes in genuine `L²(ν⁻¹ M⁻¹)` (`∫⁻ → 0`)
      (∃ Sn : ℕ → ℝ → Torus3 × Vec3 → ℝ,
        (∀ n, Measurable (Function.uncurry (Sn n))) ∧
        (∀ n, ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          IntervalIntegrable (fun s => Sn n s (shift3D s xv)) volume 0 t ∧
          gn n t (shift3D t xv) = gn n 0 xv + ∫ s in (0 : ℝ)..t, Sn n s (shift3D s xv)) ∧
        Filter.Tendsto
          (fun n => ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ xv : Torus3 × Vec3,
            ENNReal.ofReal ((Sn n t xv) ^ 2 / (nu M xv.2 * M xv.2)))
          Filter.atTop (nhds 0)) →
      ∀ (φ : Vec3 → ℝ) (χ : ℝ → ℝ),
        Continuous φ → HasCompactSupport φ →
        ContDiff ℝ 1 χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
        Filter.Tendsto
          (fun n => ∫⁻ tx in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus3),
            ENNReal.ofReal ((χ tx.1 *
              ∫ v : Vec3, (gn n tx.1 (tx.2, v) - g tx.1 (tx.2, v)) * φ v) ^ 2))
          Filter.atTop (nhds 0)

/-! ### Newtonian hard-sphere particle system and Deng–Hani–Ma input (Section 7) -/

/-- Periodic Euclidean distance on `𝕋³ = (ℝ/ℤ)³`. -/
noncomputable def torus3Dist (x y : Torus3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (dist (x i) (y i)) ^ 2)

/-- Admissible `s`-particle configuration set `𝒟_s(ε)` on `𝕋³ × ℝ³`:
centers have mutual distance at least `ε` (Section 2.2 & Section 7.4). -/
def admissibleSet (s : ℕ) (ε : ℝ) : Set (Fin s → Torus3 × Vec3) :=
  {z | ∀ i j : Fin s, i ≠ j → ε ≤ torus3Dist (z i).1 (z j).1}

/-- Tensor power `g^{⊗ s}(z₁, …, z_s) = ∏_i g(z_i)` on `(𝕋³ × ℝ³)^s`. -/
def tensorPow3D (g : Torus3 × Vec3 → ℝ) (s : ℕ) (z : Fin s → Torus3 × Vec3) : ℝ :=
  ∏ i : Fin s, g (z i)

/-- Tensor power `M^{⊗ s}(z₁, …, z_s) = ∏_i M(v_i)` for a velocity function `M : ℝ³ → ℝ`. -/
def tensorPowVel (M : Vec3 → ℝ) (s : ℕ) (z : Fin s → Torus3 × Vec3) : ℝ :=
  ∏ i : Fin s, M (z i).2

/-- Spatial gradient `∇_x g = dg` on `𝕋³ × ℝ³`: directional derivative along each torus
coordinate `i : Fin 3` equals `(dg xv) i`. -/
def HasSpatialGrad3D (g : Torus3 × Vec3 → ℝ) (dg : Torus3 × Vec3 → Vec3) : Prop :=
  ∀ (x : Torus3) (v : Vec3) (i : Fin 3),
    HasDerivAt (fun r : ℝ => g (Function.update x i (x i + (r : Torus1)), v)) (dg (x, v) i) 0

/-- Hard-sphere collision operator in the scattering-angle (`ω`) normalization of Deng–Hani–Ma
`[DHM, (1.15)]` (Section 7.1, eq. (7.1)):
`Q_DHM(g)(v) = ∫_{ℝ³} ∫_{𝕊²} max 0 ⟨v - w, ω⟩ (g(v'_ω) g(w'_ω) - g(v) g(w)) dω dw`,
where `dω` is surface measure `sphereArea`, `v'_ω = v - ⟨v - w, ω⟩ ω`, and
`w'_ω = w + ⟨v - w, ω⟩ ω`. -/
noncomputable def QDHM (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ ω : Sphere2,
    max 0 (inner ℝ (v - w) ω.1) *
      (g (v - (inner ℝ (v - w) ω.1) • ω.1) * g (w + (inner ℝ (v - w) ω.1) • ω.1) -
        g v * g w) ∂sphereArea

/-- Boltzmann equation `[DHM, (1.15)]` (Section 7.1, eq. (7.1)) in the normalization of
Deng–Hani–Ma: `n` and `∇_x n` are continuous on `[0, ∞) × 𝕋³ × ℝ³`, `n ≥ 0`, and
`(∂_t + v · ∇_x) n = α Q_DHM(n, n)` holds along every characteristic. -/
def IsSmoothDHMSol (α : ℝ) (n : ℝ → Torus3 × Vec3 → ℝ) : Prop :=
  Continuous (Function.uncurry n) ∧
  (∃ dn : ℝ → Torus3 × Vec3 → Vec3,
    Continuous (Function.uncurry dn) ∧ ∀ t ≥ 0, HasSpatialGrad3D (n t) (dn t)) ∧
  (∀ t ≥ 0, ∀ xv, 0 ≤ n t xv) ∧
  (∀ xv : Torus3 × Vec3, ∀ t ≥ 0,
    IntervalIntegrable
      (fun s => α * QDHM (fun u => n s ((shift3D s xv).1, u)) xv.2) volume 0 t ∧
    n t (shift3D t xv) =
      n 0 xv + ∫ s in (0 : ℝ)..t, α * QDHM (fun u => n s ((shift3D s xv).1, u)) xv.2)

/-- Grand canonical normalizing partition function `Z(n₀, α, ε)` of `[DHM, Definition 1.3]`
(finite sum up to the hard-sphere packing ceiling `Nmax`, since `𝒟_N(ε) = ∅` for large `N`). -/
noncomputable def gcPartition (n0 : Torus3 × Vec3 → ℝ) (α ε : ℝ) (Nmax : ℕ) : ℝ :=
  ∑ N ∈ Finset.range (Nmax + 1),
    ((Nat.factorial N : ℝ)⁻¹ * (α * ε ^ (-2 : ℝ)) ^ N) *
      ∫ z : Fin N → Torus3 × Vec3, Set.indicator (admissibleSet N ε) (tensorPow3D n0 N) z

/-- **Deng–Hani–Ma (`arXiv:2503.01800`, Definitions 1.1, 1.3 & Theorem 1):**
The flow `flow ε t N` of `N` spheres is a parameter. Of the flow itself only the preservation of
Lebesgue measure on `(𝕋³ × ℝ³)^N` is required. The rescaled `s`-particle correlation functions
`corr` are given by the flow as in `[DHM, Definition 1.3]`, with the sums evaluated at any
valid packing cutoff. The proof supplies the cutoff. No continuity property is assumed. The field `thm1` is Theorem 1 of
Deng–Hani–Ma for these functions. -/
structure DHMInput where
  /-- The flow of `N` spheres of diameter `ε` on `𝕋³`. The intended example is the Newtonian flow
  of hard spheres, extended by the identity off the admissible configurations. -/
  flow : (ε t : ℝ) → (N : ℕ) → (Fin N → Torus3 × Vec3) → (Fin N → Torus3 × Vec3)
  flow_mp : ∀ (ε t : ℝ) (N : ℕ), 0 < ε → MeasurePreserving (flow ε t N) volume volume
  /-- Rescaled `s`-particle correlation functions defined by `[DHM, Definition 1.3]`. -/
  corr : (Torus3 × Vec3 → ℝ) → ℝ → ℝ → ℝ → (s : ℕ) → (Fin s → Torus3 × Vec3) → ℝ
  corr_def :
    ∀ (n0 : Torus3 × Vec3 → ℝ) (α ε t : ℝ) (s : ℕ), 0 < α → 0 < ε → 0 ≤ t →
      ∀ Nmax : ℕ, (∀ N > Nmax, admissibleSet N ε = ∅) →
        let Z := gcPartition n0 α ε Nmax
        ∀ z : Fin s → Torus3 × Vec3,
          corr n0 α ε t s z =
            (α⁻¹ * ε ^ 2) ^ s *
              ∑ k ∈ Finset.range (Nmax + 1),
                (Nat.factorial k : ℝ)⁻¹ * (Z⁻¹ * (α * ε ^ (-2 : ℝ)) ^ (s + k)) *
                  ∫ y : Fin k → Torus3 × Vec3,
                    Set.indicator (admissibleSet (s + k) ε) (tensorPow3D n0 (s + k))
                      (flow ε (-t) (s + k) (Fin.append z y))
  /-- **Deng–Hani–Ma (`arXiv:2503.01800`, Theorem 1):** Boltzmann–Grad limit with polynomial error
  `ε^{θ₀}` for smooth Boltzmann solutions (`n` and `∇_x n` continuous, eq. along every
  characteristic) with uniform Gaussian bound `A` on `n(t)` and `|∇_x n₀|` whenever
  `max(1, α) max(1, A) max(1, T(ε)) = o((log |log ε|)^{1/2})`. -/
  thm1 :
    ∃ θ0 : ℝ, 0 < θ0 ∧
      ∀ (α β A : ℝ) (T : ℝ → ℝ),
        0 < α → 0 < β → 0 < A →
        Filter.Tendsto (fun ε => T ε / Real.sqrt (Real.log |Real.log ε|))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          ∀ (n0 : Torus3 × Vec3 → ℝ) (n : ℝ → Torus3 × Vec3 → ℝ) (dn0 : Torus3 × Vec3 → Vec3),
            mass3D n0 = 1 →
            n 0 = n0 →
            IsSmoothDHMSol α n →
            HasSpatialGrad3D n0 dn0 →
            Continuous dn0 →
            (∀ t ≥ 0, ∀ xv, n t xv ≤ A * Real.exp (-β * ‖xv.2‖ ^ 2)) →
            (∀ xv, ‖dn0 xv‖ ≤ A * Real.exp (-β * ‖xv.2‖ ^ 2)) →
            ∀ ε ∈ Set.Ioo (0 : ℝ) ε0,
              ∀ t ∈ Set.Icc (0 : ℝ) (T ε),
                ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                  (∫ z : Fin s → Torus3 × Vec3,
                    |corr n0 α ε t s z -
                      Set.indicator (admissibleSet s ε) (tensorPow3D (n t) s) z|)
                    ≤ ε ^ θ0

namespace PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Displacement in one periodic coordinate. -/
def axis (j : Fin 3) (r : ℝ) : Torus3 := fun i => if i = j then (r : Torus1) else 0
abbrev SpacePoint := Torus3 × Vec3

/-- Periodic weak derivative on a.e. coordinate circle, parameterized by a base point. -/
def WeakGradient (p : SpacePoint → ℝ) (dp : SpacePoint → Vec3) : Prop :=
  ∀ i : Fin 3, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
    ∀ᵐ y : SpacePoint ∂volume,
      (∫ t in Ioc (0 : ℝ) 1, p ((axis i t, (0 : Vec3)) + y) * deriv φ t) =
        -∫ t in Ioc (0 : ℝ) 1, dp ((axis i t, (0 : Vec3)) + y) i * φ t

/-- Proposition 10.1. A nonnegative mild solution converging at any weight p > 6
retains a Gaussian velocity bound uniformly for all nonnegative times.
The Maxwellian need only have positive mass and temperature. -/
def GaussianBound : Prop :=
  ∀ (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p m θ K₀ β₀ : ℝ} {u : Vec3} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hK : 0 < K₀) (hβ : 0 < β₀) {f : ℝ → Torus3 × Vec3 → ℝ}
    (hs : IsMild3DSol p f)
    (hi : ∀ᵐ z ∂volume, f 0 z ≤ K₀ * Real.exp (-β₀ * ‖z.2‖ ^ 2))
    (hc : Tendsto (fun t => weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2))
        atTop (𝓝 0)),
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ β ≤ β₀ ∧
      ∀ t ≥ 0, ∀ᵐ z ∂volume, f t z ≤ K * Real.exp (-β * ‖z.2‖ ^ 2)

/-- Theorem 2.10. The limiting Maxwellian has the moments of the unit-mass
profile. The absolute power is chosen before the profile and the collision rate.
The exponential constants are chosen before the observation window. -/
def NewtonianRelaxation : Prop :=
  ∀
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (dhm : DHMInput),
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
              (nhdsWithin 0 (Ioi 0)) (nhds 0))

end PartII

open Filter Set
open scoped Topology

structure IsMild3DSolOn (p T : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable
      (fun s => Q (fun u => h s ((shift3D s xv).1, u)) xv.2) volume 0 t ∧
    h t (shift3D t xv) =
      h 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2

namespace PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A datum in Sections 8–10. The finite bound is on the extended norm. -/
structure Datum (p : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ z, 0 ≤ g z
  mass : 0 < mass3D g
  finite : weightedSupENN3D p g < ⊤

/-- Membership of the global relaxation class at the indicated weight. -/
def Good (p : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  Datum p g ∧ ∃ (f : ℝ → Torus3 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
    IsMild3DSol p f ∧ f 0 = g ∧ HasMoments3D g m u θ ∧
    Tendsto (fun t => weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)

/-- Existence, uniqueness up to a null set at each time, and a specified exponential estimate. -/
def Relaxes (p C rate : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ (f : ℝ → Torus3 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
    IsMild3DSol p f ∧ f 0 = g ∧ HasMoments3D g m u θ ∧
    (∀ k, IsMild3DSol p k → k 0 = g → ∀ t ≥ 0, k t =ᵐ[volume] f t) ∧
    ∀ t ≥ 0, weightedSupENN3D p (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (C * Real.exp (-rate * t))

/-- Weak convergence against continuous compactly supported functions. -/
def WeakTo (h : ℕ → Torus3 × Vec3 → ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∀ φ : Torus3 × Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ z, (h n z - g z) * φ z) atTop (𝓝 0)

/-- Uniform stabilization along a sequence bounded at weight p. -/
def Stabilizes (p : ℝ) (h : ℕ → Torus3 × Vec3 → ℝ) : Prop :=
  ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ᶠ n in atTop, Relaxes p C rate (h n)

/-- Finite tests for a neighborhood of a fixed datum. -/
def TestNeighborhood (p M : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ (J : ℕ) (φ : Fin J → Torus3 × Vec3 → ℝ) (δ C rate : ℝ),
    (∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) ∧
    0 < δ ∧ 0 < C ∧ 0 < rate ∧
    ∀ h, Datum p h → weightedSupENN3D p h ≤ ENNReal.ofReal M →
      (∀ j, |∫ z, (h z - g z) * φ j z| ≤ δ) → Good p h ∧ Relaxes p C rate h

noncomputable abbrev stMeasure : Measure (ℝ × Torus3 × Vec3) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

noncomputable abbrev txMeasure : Measure (ℝ × Torus3) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

/-- Local velocity averaging of Golse, Lions, Perthame and Sentis on the
three-torus. The transport equation holds on the physical time interval [0,T].
Tests and the time cutoff use the normalized coordinate s = t/T. We use only
bounded profiles and sources, so on each compact velocity set both are in L². -/
def GLPSLocalBounded : Prop :=
  ∀ (T B : ℝ), 0 < T → 0 ≤ B →
  ∀ (g : ℕ → ℝ → Torus3 × Vec3 → ℝ) (S : ℕ → ℝ × Torus3 × Vec3 → ℝ),
    (∀ n, Measurable (Function.uncurry (g n))) → (∀ n, Measurable (S n)) →
    (∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume, |g n t z| ≤ B ∧ |S n (t,z)| ≤ B) →
    (∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => S n (s,shift3D s z)) volume 0 t ∧
      g n t (shift3D t z) = g n 0 z + ∫ s in (0 : ℝ)..t, S n (s,shift3D s z)) →
    (∀ ψ : ℝ × Torus3 × Vec3 → ℝ, Integrable ψ stMeasure →
      Tendsto (fun n => ∫ z, g n (T*z.1) z.2 * ψ z ∂stMeasure) atTop (𝓝 0)) →
    ∀ (φ : Vec3 → ℝ) (χ : ℝ → ℝ), Continuous φ → HasCompactSupport φ →
      ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0:ℝ) 1 →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus3, ENNReal.ofReal
        (|χ tx.1| * |∫ v, g n (T*tx.1) (tx.2,v) * φ v|) ∂txMeasure) atTop (𝓝 0)

/-- Relative transverse transport speed on the unit torus. -/
class Stretch where
  factor : ℝ
  ge : 1 ≤ factor

section
variable [speed : Stretch]

def multiplier (i : Fin 3) : ℝ := if i = 0 then 1 else speed.factor

def v_shift3D (t : ℝ) (xv : Torus3 × Vec3) : Torus3 × Vec3 :=
  (fun i => xv.1 i + ((t * (multiplier i * xv.2 i) : ℝ) : Torus1),xv.2)

structure v_IsMild3DSol (p : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ h t xv
  bounded_on_Icc : ∀ T ≥ 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ≥ 0,
    IntervalIntegrable
      (fun s => Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2) volume 0 t ∧
    h t (v_shift3D t xv) =
      h 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2

structure v_IsMild3DSolOn (p T : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable
      (fun s => Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2) volume 0 t ∧
    h t (v_shift3D t xv) =
      h 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => h s ((v_shift3D s xv).1, u)) xv.2

def v_Relaxes (p C rate : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ (f : ℝ → Torus3 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
    v_IsMild3DSol p f ∧ f 0 = g ∧ HasMoments3D g m u θ ∧
    (∀ k, v_IsMild3DSol p k → k 0 = g → ∀ t ≥ 0, k t =ᵐ[volume] f t) ∧
    ∀ t ≥ 0, weightedSupENN3D p (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (C * Real.exp (-rate * t))

end

/-- Fixed-speed local velocity averaging (Golse, Lions, Perthame and
Sentis, Theorem 1, specialized to the periodic spatial domain).
With all velocities in a common ball and bounded L² norms of the
profiles and their transport derivatives, weak convergence of
densities gives strong local L² convergence, hence also L¹.
Time in the integrals is normalized to the unit interval. -/
def GLPSFixedMoments : Prop :=
  ∀ (T R : ℝ), 0 < T → 0 < R →
  ∀ (F S : ℕ → ℝ → Torus3 × Vec3 → ℝ),
    (∀ n, Measurable (Function.uncurry (F n))) →
    (∀ n, Measurable (Function.uncurry (S n))) →
    (∀ n t (z : Torus3 × Vec3), R < ‖z.2‖ → F n t z = 0 ∧ S n t z = 0) →
    (∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => S n s (shift3D s z)) volume 0 t ∧
      F n t (shift3D t z) = F n 0 z + ∫ s in (0:ℝ)..t, S n s (shift3D s z)) →
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n in atTop,
      (∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((F n (T*t) z)^2)) ≤ B ∧
      (∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((S n (T*t) z)^2)) ≤ B) →
    ∀ H : ℝ × Torus3 → ℝ, Integrable H txMeasure →
    let err := fun n (tx : ℝ × Torus3) => (∫ v, F n (T*tx.1) (tx.2,v)) - H tx
    (∀ ψ : ℝ × Torus3 → ℝ, Continuous ψ →
      Tendsto (fun n => ∫ x, ψ x * err n x ∂txMeasure) atTop (𝓝 0)) →
    ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0:ℝ) 1 →
      Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal ((χ x.1 * err n x)^2) ∂txMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal (|χ x.1| * |err n x|) ∂txMeasure) atTop (𝓝 0)

/-- Normalized coordinates (x₁,x₂/ε,x₃/ε) on the rectangular torus.
The measure on the unit torus gives exactly the mean per unit volume. -/
def TubeRelaxes (ε p C r : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ a : Stretch, a.factor = ε⁻¹ ∧ @v_Relaxes a p C r g

/-- Theorem 2.6. -/
def Statement_thm_weak : Prop :=
  ∀ (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p M : ℝ} {g : Torus3 × Vec3 → ℝ} (hp : 6 < p) (hM : 0 < M)
    (hg : Good p g),
    TestNeighborhood p M g

/-- Corollary 2.9. -/
def Statement_cor_planar : Prop :=
  ∀ (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0),
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧
      ∀ g : Torus1 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN1D p g ≤ ENNReal.ofReal M → m0 ≤ mass1D g →
      Relaxes p C rate (liftPlanar g) ∧
      ∃ (f : ℝ → Torus1 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
        IsMildPlanarSol p f ∧ f 0 = g ∧ PlanarDatum p g m u θ ∧
        ∀ t ≥ 0, weightedSupENN1D p (fun z => f t z - maxwellian m u θ z.2) ≤
          ENNReal.ofReal (C * Real.exp (-rate * t))

/-- Theorem 2.8. -/
def Statement_thm_small : Prop :=
  ∀ (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p κ : ℝ} (hp : 6 < p) (hκ : 1 ≤ κ),
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧
      ∀ g : Torus3 × Vec3 → ℝ, Datum p g → weightedNorm3D p g ≤ δ →
      weightedNorm3D p g ≤ κ * mass3D g →
      Relaxes p (C * weightedNorm3D p g) (r * weightedNorm3D p g) g

/-- Corollary 8.5 (fixed torus). -/
def Statement_finite_unit_torus : Prop :=
  ∀ (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    {p T M : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hf : IsMild3DSolOn p T f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)),
    ∃ (P : ℝ) (u : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, IsMild3DSolOn p T (u n) ∧ u n 0 = h n ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (u n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => u n t) (f t)

/-- Theorem 2.7. -/
def Statement_thm_tube : Prop :=
  ∀ (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hav : GLPSFixedMoments)
    {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0),
    ∃ ε₀ C r : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ g : Torus3 × Vec3 → ℝ,
        Measurable g → (∀ z, 0 ≤ g z) →
        weightedSupENN3D p g ≤ ENNReal.ofReal M → m0 ≤ mass3D g →
        TubeRelaxes ε p C r g

/-- Corollary 8.5 (varying speeds). -/
def Statement_finite_varying : Prop :=
  ∀ (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hBD : BDGainCompactness) (hav : GLPSFixedMoments)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (a n).factor ≤ 2)
    {p T M : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hf : @v_IsMild3DSolOn b p T f)
    {g : Torus1 × Vec3 → ℝ} (h0 : f 0 = liftPlanar g) (hg : 0 < mass1D g)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)),
    ∃ (P : ℝ) (u : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, @v_IsMild3DSolOn (a n) p T (u n) ∧ u n 0 = h n ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (u n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => u n t) (f t)

end PartII
end BoltzmannRelaxation
