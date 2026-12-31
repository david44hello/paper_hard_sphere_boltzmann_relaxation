-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
public import BoltzmannRelaxation.Proofs.LocalAverage

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Diagonal transport with bounded, uniformly invertible coefficients. -/
def diagonalShift (d : Fin 3 → ℝ) (t : ℝ) (z : Torus3 × Vec3) : Torus3 × Vec3 :=
  (fun i => z.1 i + ((t * (d i * z.2 i) : ℝ) : Torus1),z.2)

/-- Local velocity averaging (Golse–Lions–Perthame–Sentis) for uniformly
nondegenerate diagonal transport, with a compact time cutoff. -/
def GLPS3DL2Diagonal : Prop :=
  ∀ (d : ℕ → Fin 3 → ℝ), (∀ n i, d n i ∈ Icc (1:ℝ) 2) →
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
          IntervalIntegrable (fun s => Sn n s (diagonalShift (d n) s xv)) volume 0 t ∧
          gn n t (diagonalShift (d n) t xv) = gn n 0 xv + ∫ s in (0 : ℝ)..t, Sn n s (diagonalShift (d n) s xv)) ∧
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


/-- Local velocity averaging (Golse–Lions–Perthame–Sentis) for uniformly
nondegenerate diagonal transport, with a compact time cutoff. -/
def GLPSLocalBoundedDiagonal : Prop :=
  ∀ (d : ℕ → Fin 3 → ℝ), (∀ n i, d n i ∈ Icc (1:ℝ) 2) →
  ∀ (T B : ℝ), 0 < T → 0 ≤ B →
  ∀ (g : ℕ → ℝ → Torus3 × Vec3 → ℝ) (S : ℕ → ℝ × Torus3 × Vec3 → ℝ),
    (∀ n, Measurable (Function.uncurry (g n))) → (∀ n, Measurable (S n)) →
    (∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume, |g n t z| ≤ B ∧ |S n (t,z)| ≤ B) →
    (∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => S n (s,diagonalShift (d n) s z)) volume 0 t ∧
      g n t (diagonalShift (d n) t z) = g n 0 z + ∫ s in (0 : ℝ)..t, S n (s,diagonalShift (d n) s z)) →
    (∀ ψ : ℝ × Torus3 × Vec3 → ℝ, Integrable ψ stMeasure →
      Tendsto (fun n => ∫ z, g n (T*z.1) z.2 * ψ z ∂stMeasure) atTop (𝓝 0)) →
    ∀ (φ : Vec3 → ℝ) (χ : ℝ → ℝ), Continuous φ → HasCompactSupport φ →
      ContDiff ℝ 1 χ → tsupport χ ⊆ Ioo (0:ℝ) 1 →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus3, ENNReal.ofReal
        (|χ tx.1| * |∫ v, g n (T*tx.1) (tx.2,v) * φ v|) ∂txMeasure) atTop (𝓝 0)

def unitStretch : Stretch := ⟨1, le_rfl⟩

lemma stretch_unit : @v_shift3D unitStretch = shift3D := by
  funext t z
  have hm (i) : @multiplier unitStretch i = 1 := by unfold multiplier; split <;> rfl
  simp only [v_shift3D, shift3D, hm, one_mul]

lemma stretch_in_range {a : Stretch} (ha : a.factor ≤ 2) (i : Fin 3) :
    @multiplier a i ∈ Icc (1:ℝ) 2 := by
  refine ⟨@multiplier_ge a i, ?_⟩
  unfold multiplier
  split
  · norm_num
  · exact ha

end BoltzmannRelaxation.PartII
