-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TubeLimit
public import BoltzmannRelaxation.Proofs.PlanarGood
public import BoltzmannRelaxation.Proofs.WeakStability
import all BoltzmannRelaxation.Proofs.FiniteTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1200000 in
lemma uniform_transverse_periods (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ (K : ℕ) (C r : ℝ), 0 < C ∧ 0 < r ∧ ∀ k ≥ K,
      ∀ g : Torus3 × Vec3 → ℝ, Datum p g → weightedSupENN3D p g ≤ ENNReal.ofReal M →
        m0 ≤ mass3D g → (∀ y, k • y = (0:Torus3) → ∀ z, g (z.1+side y,z.2) = g z) →
        Relaxes p C r g := by
  classical
  by_contra hno
  let B : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hB : ∀ n, 0 < B n := by
    intro n
    dsimp [B]
    positivity
  have hBtop : Tendsto B atTop atTop := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono ?_ hcast
    intro n
    exact le_add_of_nonneg_right zero_le_one
  have hinv : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hBtop
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (B n)⁻¹ < ε :=
    (tendsto_order.1 hinv).2
  have hbad : ∀ n, ∃ (k : ℕ) (g : Torus3 × Vec3 → ℝ), n+1 ≤ k ∧
      Datum p g ∧ weightedSupENN3D p g ≤ ENNReal.ofReal M ∧ m0 ≤ mass3D g ∧
      (∀ y, k • y = (0:Torus3) → ∀ z, g (z.1+side y,z.2) = g z) ∧
      ¬ Relaxes p (B n) (B n)⁻¹ g := by
    intro n
    by_contra hn
    apply hno
    refine ⟨n+1,B n,(B n)⁻¹,hB n,inv_pos.mpr (hB n),?_⟩
    intro k hk g hg hb hm hper
    by_contra hfail
    exact hn ⟨k,g,hk,hg,hb,hm,hper,hfail⟩
  choose k g hk hd hb hm hper hfail using hbad
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono (f := id)
    (fun n => (Nat.le_succ n).trans (hk n)) tendsto_id
  obtain ⟨σ,a,hσ,ha,hn,hb',hm',hw⟩ :=
    transverse_limit hp hM (fun n => (Nat.succ_pos n).trans_le (hk n)) ht g
      (fun n => (hd n).meas) (fun n => (hd n).nonneg) hb hm hper
  have hgood := planar_good hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hp ha hn hb'
    (hm0.trans_le hm')
  obtain ⟨C,r,hC,hr,hev⟩ := stabilizes_of_weak hZ4 hZ5 hBD hLocal hCIP hGLPS3 hp
    hgood _ (fun n => hd (σ n)) (fun n => hb (σ n)) hw
  have hlarge : ∀ᶠ n in atTop, C ≤ B (σ n) :=
    (hBtop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop C)
  obtain ⟨n,hn',hCn,hrn⟩ :=
    (hev.and (hlarge.and (hσ.tendsto_atTop.eventually (hsmall r hr)))).exists
  exact hfail (σ n) (ft_relaxes hC hr hCn hrn.le (hd (σ n)) hn').2

lemma uniform_periods (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ (K : ℕ) (C r : ℝ), 0 < C ∧ 0 < r ∧ ∀ k ≥ K,
      ∀ g : Torus3 × Vec3 → ℝ, Datum p g → weightedSupENN3D p g ≤ ENNReal.ofReal M →
        m0 ≤ mass3D g → (∀ y, k • y = (0:Torus3) → ∀ z, g (z.1+y,z.2) = g z) →
        Relaxes p C r g := by
  obtain ⟨K,C,r,hC,hr,hper⟩ := uniform_transverse_periods
    hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hLocal hp hM hm0
  refine ⟨K,C,r,hC,hr,?_⟩
  intro k hk g hg hb hm h
  apply hper k hk g hg hb hm
  intro y hy
  apply h
  funext i
  have he : k • y i = 0 := congrFun hy i
  by_cases hz : i = 0 <;> simp [side,hz,he]

end BoltzmannRelaxation.PartII
