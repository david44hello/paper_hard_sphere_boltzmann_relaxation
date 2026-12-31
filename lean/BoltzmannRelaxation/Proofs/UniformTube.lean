-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.UniformSequence
public import BoltzmannRelaxation.Proofs.StretchRange
public import BoltzmannRelaxation.Proofs.StretchTest
public import BoltzmannRelaxation.Proofs.DualVariable
import all BoltzmannRelaxation.Proofs.StretchRange
import all BoltzmannRelaxation.Proofs.RangeDecay
import all BoltzmannRelaxation.Proofs.UniformSequence

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- The fixed-speed averaging estimates are special cases of their
diagonal forms, by taking the identity matrix at every index. -/
lemma fixed_averaging (hLocal : GLPSLocalBoundedDiagonal) (hDiag : GLPS3DL2Diagonal) :
    GLPSLocalBounded ∧ GLPS3DL2 := by
  have he : diagonalShift (fun _ => 1) = shift3D := by
    funext t z
    simp only [diagonalShift,shift3D,one_mul]
  have ho : ∀ (_ : ℕ) (_ : Fin 3), (1:ℝ) ∈ Icc (1:ℝ) 2 :=
    fun _ _ => ⟨le_rfl,by norm_num⟩
  constructor
  · simpa only [GLPSLocalBounded,he] using hLocal (fun _ _ => 1) ho
  · simpa only [GLPS3DL2,he] using hDiag (fun _ _ => 1) ho

private lemma range_contraction (hZ5 : ZhuCarlemanZ5) (hCIP : CIPChapter3)
    (hDiag : GLPS3DL2Diagonal) : UniformY := by
  intro m θ L u hm hθ hL
  exact v_lin_Y_contraction hZ5 hCIP hDiag (u := u) hm hθ hL
    (fun {a b} => stretch_test (a := a) (b := b)) (@dual_variable)

/-- Proposition 8.6 in the varying-speed case. For a planar limiting
datum with positive mass we also prove the required relaxation of the
reference solution. The fixed-speed case is `stabilizes_of_weak`. -/
theorem prop_seq_varying (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3)
    (hLocal : GLPSLocalBoundedDiagonal) (hDiag : GLPS3DL2Diagonal)
    {p M : ℝ} {α : ℕ → Stretch} {β : Stretch}
    (hα : Tendsto (fun n => (α n).factor) atTop (𝓝 β.factor))
    (hα2 : ∀ n, (α n).factor ≤ 2)
    (hp : 6 < p) {f : Torus1 × Vec3 → ℝ}
    (hf : Measurable f) (hn : ∀ z, 0 ≤ f z) (hb : weightedSupENN1D p f < ⊤)
    (hm : 0 < mass1D f)
    (G : ℕ → Torus3 × Vec3 → ℝ) (hdt : ∀ n, Datum p (G n))
    (gb : ∀ n, weightedSupENN3D p (G n) ≤ ENNReal.ofReal M)
    (hw : WeakTo G (liftPlanar f)) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ n in atTop, @v_Relaxes (α n) p C r (G n) := by
  exact sequence_uniform (α := α) (β := β) hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP
    (fixed_averaging hLocal hDiag).2 hLocal (range_contraction hZ5 hCIP hDiag)
    hα hα2 hp hf hn hb hm G hdt gb hw


/-- Theorem 2.7 in normalized transverse coordinates. -/
theorem thm_tube_proof (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBoundedDiagonal) (hDiag : GLPS3DL2Diagonal)
    {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ ε₀ C r : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ g : Torus3 × Vec3 → ℝ,
        Measurable g → (∀ z, 0 ≤ g z) →
        weightedSupENN3D p g ≤ ENNReal.ofReal M → m0 ≤ mass3D g →
        TubeRelaxes ε p C r g := by
  have hY : UniformY := range_contraction hZ5 hCIP hDiag
  exact tube_uniform hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hLocal hY hp hM hm0


end BoltzmannRelaxation.PartII
