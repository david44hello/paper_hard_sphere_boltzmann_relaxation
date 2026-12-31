-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.TubeLimit
public import BoltzmannRelaxation.Proofs.TubeOrder
public import BoltzmannRelaxation.Proofs.TubeDescent
public import BoltzmannRelaxation.Proofs.RangeStability
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.RangeStability
import all BoltzmannRelaxation.Proofs.RangeDecay
import all BoltzmannRelaxation.Proofs.PlanarGood

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 2300000

lemma tube_period {k : ℕ} {y : Torus3} (hy : k • y = 0)
    (g : Torus3 × Vec3 → ℝ) (z : Torus3 × Vec3) :
    tubeLift k g (z.1 + side y,z.2) = tubeLift k g z := by
  apply congrArg g
  refine Prod.ext ?_ rfl
  funext i
  have he : k • y i = 0 := congrFun hy i
  by_cases hi : i = 0 <;> simp [tubeMap,transverse,side,hi,smul_add,he]

private lemma sequence_uniform (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBoundedDiagonal) (hY : UniformY)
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
  obtain ⟨m,u,θ,hd⟩ := planar_parameters hp hf hn hb hm
  obtain ⟨w,hsol,h0⟩ := planar_solution hZ6 hd
  obtain ⟨r,hr,hrate⟩ :=
    thm_B_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 p m u θ hp hd.hm0 hd.htemp
  obtain ⟨C,hC,hdec⟩ := hrate w hsol (h0.symm ▸ hd)
  let F := fun t => liftPlanar (w t)
  have hF (s : Stretch) : @v_IsMild3DSol s p F :=
    v_c_global_of_on (speed := s) (fun _ ht => v_c_lift_sol hsol ht)
  have hpar : ParallelProfile F := by
    intro t x y v hy
    simp only [F,liftPlanar,hy]
  have hw' : WeakTo G (F 0) := by simpa only [F,h0] using hw
  exact v_stabilizes_of_weak (speed := β) (α := α) (β := β)
    hZ4 hZ5 hBD hLocal hCIP hY hα hα2 hp hF hpar hd.hm0 hd.htemp
    (lift_decay hp hd.hm0 hd.htemp hsol hr hC hdec) G hdt gb hw'

private lemma tube_uniform (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBoundedDiagonal) (hY : UniformY)
    {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ ε₀ C r : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ g : Torus3 × Vec3 → ℝ,
        Measurable g → (∀ z, 0 ≤ g z) →
        weightedSupENN3D p g ≤ ENNReal.ofReal M → m0 ≤ mass3D g →
        TubeRelaxes ε p C r g := by
  classical
  by_contra hno
  let B : ℕ → ℝ := fun n => (n:ℝ)+1
  have hB (n) : 0 < B n := by unfold B; positivity
  have hB1 (n) : 1 ≤ B n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hBtop : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hBtop
  have bad : ∀ n, ∃ ε : ℝ, 0 < ε ∧ ε ≤ (B n)⁻¹ ∧
      ∃ g : Torus3 × Vec3 → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      weightedSupENN3D p g ≤ ENNReal.ofReal M ∧ m0 ≤ mass3D g ∧
      ¬ TubeRelaxes ε p (B n) (B n)⁻¹ g := by
    intro n
    by_contra hn
    refine hno ⟨(B n)⁻¹,B n,(B n)⁻¹,inv_pos.mpr (hB n),hB n,inv_pos.mpr (hB n),?_⟩
    intro ε he he' g hg hz hb hm
    by_contra hbad
    exact hn ⟨ε,he,he',g,hg,hz,hb,hm,hbad⟩
  choose ε he he' g hg hz hb hmass hbad using bad
  have hε1 (n) : ε n ≤ 1 := (he' n).trans (inv_le_one_of_one_le₀ (hB1 n))
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun n => (he n).le) he'
  obtain ⟨k,hk,hkt,hα,hαt⟩ := tube_orders he hε1 hε
  let α : ℕ → Stretch := fun n => ⟨(ε n * k n)⁻¹,(hα n).1⟩
  let G := fun n => tubeLift (k n) (g n)
  have gm (n) : Measurable (G n) := (hg n).comp (tube_mp (hk n)).measurable
  have gn (n) (z) : 0 ≤ G n z := hz n _
  have gb (n) : weightedSupENN3D p (G n) ≤ ENNReal.ofReal M :=
    (tube_sup p (hk n) (hg n)).trans_le (hb n)
  have gm0 (n) : m0 ≤ mass3D (G n) := (hmass n).trans_eq (tube_mass (hk n) (hg n)).symm
  obtain ⟨σ,f,hσ,hf,hn,hb',hm',hw⟩ := transverse_limit hp hM hk hkt G gm gn gb gm0
    (fun n _ h => tube_period h (g n))
  have hdt (n) : Datum p (G n) := ⟨gm n,gn n,hm0.trans_le (gm0 n),
    (gb n).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨D,l,hD,hl,hev⟩ :=
    sequence_uniform (α := fun n => α (σ n)) (β := unitStretch)
      hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hLocal hY
      (hαt.comp hσ.tendsto_atTop) (fun n => (hα (σ n)).2) hp hf hn
      (hb'.trans_lt ENNReal.ofReal_lt_top) (hm0.trans_le hm')
      _ (fun n => hdt (σ n)) (fun n => gb (σ n)) hw
  have hlarge : ∀ᶠ n in atTop, D ≤ B (σ n) :=
    (hBtop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop D)
  have hsmall : ∀ᶠ n in atTop, (B (σ n))⁻¹ ≤ l :=
    (hinv.comp hσ.tendsto_atTop).eventually (ge_mem_nhds hl)
  obtain ⟨n,hrel,hDn,hln⟩ := (hev.and (hlarge.and hsmall)).exists
  let j := σ n
  let b : Stretch := ⟨(ε j)⁻¹,one_le_inv₀ (he j) |>.mpr (hε1 j)⟩
  have heq : k j * (α j).factor = b.factor := by
    change (k j:ℝ) * (ε j * k j)⁻¹ = (ε j)⁻¹
    have hk' : (k j:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hk j)).ne'
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hk',one_mul]
  have hdj : Datum p (g j) := ⟨hg j,hz j,hm0.trans_le (hmass j),
    (hb j).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨U,m',u',θ',hU,hU0,hmo,hu,hbd⟩ :=
    tube_descent hZ4 (α j) b heq hp (hk j) hD hl hdj hrel
  refine hbad j ⟨b,rfl,U,m',u',θ',hU,hU0,hmo,hu,?_⟩
  intro t ht
  apply (hbd t ht).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul hDn (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hln) ht)) (Real.exp_pos _).le (hB j).le

end BoltzmannRelaxation.PartII
