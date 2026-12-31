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
namespace BoltzmannRelaxation
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
abbrev Torus1 := AddCircle (1 : ℝ)
abbrev Torus3 := Fin 3 → AddCircle (1 : ℝ)
noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1
noncomputable def sphereArea : Measure Sphere2 :=
  (volume : Measure Vec3).toSphere
noncomputable def sphereProb : Measure Sphere2 :=
  (sphereArea Set.univ)⁻¹ • sphereArea
noncomputable def angR (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)
noncomputable def ang (v : Vec3) : ℝ :=
  angR ‖v‖
noncomputable def vPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ
noncomputable def wPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ
noncomputable def Qplus (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2,
    ‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb
noncomputable def QplusENN (g h : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1))) ∂sphereProb
noncomputable def nu (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ‖v - w‖ * g w
noncomputable def nuENN (g : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * g w)
noncomputable def Q (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus g g v - g v * nu g v
noncomputable def Qbilin (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (Qplus g h v + Qplus h g v - g v * nu h v - h v * nu g v)
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)
noncomputable def cross3 (a b : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
noncomputable def orthoE1 (ω : Vec3) : Vec3 :=
  let ref : Vec3 := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
  let proj : Vec3 := ref - (inner ℝ ref ω) • ω
  (‖proj‖)⁻¹ • proj
noncomputable def orthoE2 (ω : Vec3) : Vec3 :=
  cross3 ω (orthoE1 ω)
noncomputable def orthoDir (ω : Sphere2) (θ : ℝ) : Vec3 :=
  Real.cos θ • orthoE1 ω.1 + Real.sin θ • orthoE2 ω.1
noncomputable def weightedSupENN1D (p : ℝ) (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume
noncomputable def weightedNorm1D (p : ℝ) (g : Torus1 × Vec3 → ℝ) : ℝ :=
  (weightedSupENN1D p g).toReal
noncomputable def weightedSupENN3D (p : ℝ) (g : Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume
noncomputable def weightedNorm3D (p : ℝ) (g : Torus3 × Vec3 → ℝ) : ℝ :=
  (weightedSupENN3D p g).toReal
noncomputable def weightedSupENNVel (p : ℝ) (g : Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) volume
noncomputable def weightedNormVel (p : ℝ) (g : Vec3 → ℝ) : ℝ :=
  (weightedSupENNVel p g).toReal
noncomputable def maxwellian (m0 : ℝ) (u : Vec3) (temp : ℝ) (v : Vec3) : ℝ :=
  m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))
noncomputable def mass1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, g xv
noncomputable def momentum1D (g : Torus1 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus1 × Vec3, g xv • xv.2
noncomputable def energy1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, ‖xv.2‖ ^ 2 * g xv
noncomputable def relEntropy1D (g : Torus1 × Vec3 → ℝ) (M : Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, (g xv * Real.log (g xv / M xv.2) - g xv + M xv.2)
noncomputable def dissipTerm (y z : ℝ) : ℝ≥0∞ :=
  if y = 0 ∧ z = 0 then 0
  else if y ≤ 0 ∨ z ≤ 0 then ⊤
  else ENNReal.ofReal ((y - z) * Real.log (y / z))
noncomputable def dissipation1D (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) *
    ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dissipTerm (g (x, v) * g (x, w))
          (g (x, vPost v w σ.1) * g (x, wPost v w σ.1))
      ∂sphereProb
noncomputable def collisionImbalance1D (f : ℝ → Torus1 × Vec3 → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc a b, ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ *
      |f t (x, vPost v w σ.1) * f t (x, wPost v w σ.1) - f t (x, v) * f t (x, w)|)
    ∂sphereProb
def shift1D (t : ℝ) (xv : Torus1 × Vec3) : Torus1 × Vec3 :=
  (xv.1 + ((t * xv.2 0 : ℝ) : Torus1), xv.2)
def shift3D (t : ℝ) (xv : Torus3 × Vec3) : Torus3 × Vec3 :=
  (fun i => xv.1 i + ((t * xv.2 i : ℝ) : Torus1), xv.2)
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
noncomputable def barrierPsi (Cstar R : ℝ) (v : Vec3) : ℝ :=
  if ‖v‖ ≤ R then
    Cstar * ang v ^ (-12 : ℝ)
  else
    Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
      Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))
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
def liftPlanar (g : Torus1 × Vec3 → ℝ) (xv : Torus3 × Vec3) : ℝ :=
  g (xv.1 0, xv.2)
noncomputable def mass3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, h xv
noncomputable def momentum3D (h : Torus3 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus3 × Vec3, h xv • xv.2
noncomputable def energy3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, ‖xv.2‖ ^ 2 * h xv
structure HasMoments3D (h0 : Torus3 × Vec3 → ℝ) (m0 : ℝ) (u : Vec3) (temp : ℝ) : Prop where
  hm0 : 0 < m0
  htemp : 0 < temp
  eq_mass : mass3D h0 = m0
  eq_momentum : momentum3D h0 = m0 • u
  eq_energy : energy3D h0 = m0 * (‖u‖ ^ 2 + 3 * temp)
noncomputable def fluxNorm3D (g : Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun x : Torus3 => ∫⁻ w : Vec3, ENNReal.ofReal (ang w * |g (x, w)|)) volume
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
def BDGainCompactness : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) < ⊤ →
      ∀ h : Vec3,
        (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2)) ≤
          ENNReal.ofReal (C * ‖h‖ ^ 2) *
            (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) ^ 2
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
noncomputable def torus3Dist (x y : Torus3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (dist (x i) (y i)) ^ 2)
def admissibleSet (s : ℕ) (ε : ℝ) : Set (Fin s → Torus3 × Vec3) :=
  {z | ∀ i j : Fin s, i ≠ j → ε ≤ torus3Dist (z i).1 (z j).1}
def tensorPow3D (g : Torus3 × Vec3 → ℝ) (s : ℕ) (z : Fin s → Torus3 × Vec3) : ℝ :=
  ∏ i : Fin s, g (z i)
def tensorPowVel (M : Vec3 → ℝ) (s : ℕ) (z : Fin s → Torus3 × Vec3) : ℝ :=
  ∏ i : Fin s, M (z i).2
def HasSpatialGrad3D (g : Torus3 × Vec3 → ℝ) (dg : Torus3 × Vec3 → Vec3) : Prop :=
  ∀ (x : Torus3) (v : Vec3) (i : Fin 3),
    HasDerivAt (fun r : ℝ => g (Function.update x i (x i + (r : Torus1)), v)) (dg (x, v) i) 0
noncomputable def QDHM (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ ω : Sphere2,
    max 0 (inner ℝ (v - w) ω.1) *
      (g (v - (inner ℝ (v - w) ω.1) • ω.1) * g (w + (inner ℝ (v - w) ω.1) • ω.1) -
        g v * g w) ∂sphereArea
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
noncomputable def gcPartition (n0 : Torus3 × Vec3 → ℝ) (α ε : ℝ) (Nmax : ℕ) : ℝ :=
  ∑ N ∈ Finset.range (Nmax + 1),
    ((Nat.factorial N : ℝ)⁻¹ * (α * ε ^ (-2 : ℝ)) ^ N) *
      ∫ z : Fin N → Torus3 × Vec3, Set.indicator (admissibleSet N ε) (tensorPow3D n0 N) z
structure DHMInput where
  flow : (ε t : ℝ) → (N : ℕ) → (Fin N → Torus3 × Vec3) → (Fin N → Torus3 × Vec3)
  flow_mp : ∀ (ε t : ℝ) (N : ℕ), 0 < ε → MeasurePreserving (flow ε t N) volume volume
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
open MeasureTheory
open scoped ENNReal
theorem lem_barrier
    (hZ5 : ZhuCarlemanZ5) :
    ∃ (R2 C : ℝ), 1 ≤ R2 ∧ 0 < C ∧
      ∀ (Cstar R : ℝ), 0 ≤ Cstar → R2 ≤ R →
        ∀ (h : Vec3 → ℝ), Measurable h →
          (∀ v, 0 ≤ h v) → (∀ v, h v ≤ barrierPsi Cstar R v) →
          ∀ v : Vec3, R ≤ ‖v‖ →
            Qplus h h v ≤ (1 / 2 : ℝ) * nu h v * barrierPsi Cstar R v +
              C * Cstar * R ^ (-8 : ℝ) * barrierPsi Cstar R v := by
  sorry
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
        ∀ t ≥ 0, weightedNorm1D p (f t) ≤ C * (1 + weightedNorm1D p (f 0)) := by
  sorry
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
      ∀ t ≥ 0, ∀ᵐ xv : Torus1 × Vec3 ∂volume, f t xv ≤ K * Real.exp (-β * ‖xv.2‖ ^ 2) := by
  sorry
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
              C * Real.exp (-lam * t) := by
  sorry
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
                    C * Real.exp (-lamFn mh uh temph * t))) := by
  sorry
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
  sorry
namespace PartII
open MeasureTheory Filter Set
open scoped ENNReal Topology
def axis (j : Fin 3) (r : ℝ) : Torus3 := fun i => if i = j then (r : Torus1) else 0
abbrev SpacePoint := Torus3 × Vec3
def WeakGradient (p : SpacePoint → ℝ) (dp : SpacePoint → Vec3) : Prop :=
  ∀ i : Fin 3, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → Function.Periodic φ 1 →
    ∀ᵐ y : SpacePoint ∂volume,
      (∫ t in Ioc (0 : ℝ) 1, p ((axis i t, (0 : Vec3)) + y) * deriv φ t) =
        -∫ t in Ioc (0 : ℝ) 1, dp ((axis i t, (0 : Vec3)) + y) i * φ t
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
theorem prop_gauss : GaussianBound := by
  sorry
theorem thm_newton : NewtonianRelaxation := by
  sorry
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
structure Datum (p : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ z, 0 ≤ g z
  mass : 0 < mass3D g
  finite : weightedSupENN3D p g < ⊤
def Good (p : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  Datum p g ∧ ∃ (f : ℝ → Torus3 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
    IsMild3DSol p f ∧ f 0 = g ∧ HasMoments3D g m u θ ∧
    Tendsto (fun t => weightedNorm3D p (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)
def Relaxes (p C rate : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ (f : ℝ → Torus3 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
    IsMild3DSol p f ∧ f 0 = g ∧ HasMoments3D g m u θ ∧
    (∀ k, IsMild3DSol p k → k 0 = g → ∀ t ≥ 0, k t =ᵐ[volume] f t) ∧
    ∀ t ≥ 0, weightedSupENN3D p (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (C * Real.exp (-rate * t))
def WeakTo (h : ℕ → Torus3 × Vec3 → ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∀ φ : Torus3 × Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ z, (h n z - g z) * φ z) atTop (𝓝 0)
def Stabilizes (p : ℝ) (h : ℕ → Torus3 × Vec3 → ℝ) : Prop :=
  ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ᶠ n in atTop, Relaxes p C rate (h n)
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
def TubeRelaxes (ε p C r : ℝ) (g : Torus3 × Vec3 → ℝ) : Prop :=
  ∃ a : Stretch, a.factor = ε⁻¹ ∧ @v_Relaxes a p C r g
def Statement_thm_weak : Prop :=
  ∀ (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p M : ℝ} {g : Torus3 × Vec3 → ℝ} (hp : 6 < p) (hM : 0 < M)
    (hg : Good p g),
    TestNeighborhood p M g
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
theorem thm_weak : Statement_thm_weak := by
  sorry
theorem cor_planar : Statement_cor_planar := by
  sorry
theorem thm_small : Statement_thm_small := by
  sorry
theorem finite_unit_torus : Statement_finite_unit_torus := by
  sorry
theorem thm_tube : Statement_thm_tube := by
  sorry
theorem finite_varying : Statement_finite_varying := by
  sorry
end PartII
end BoltzmannRelaxation
