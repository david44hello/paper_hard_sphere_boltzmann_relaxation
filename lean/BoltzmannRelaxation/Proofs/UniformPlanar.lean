-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PlanarGood
public import BoltzmannRelaxation.Proofs.PlanarSubseq
public import BoltzmannRelaxation.Proofs.WeakStability
import all BoltzmannRelaxation.Proofs.FiniteTests

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 1200000 in
lemma uniform_lifts (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧
      ∀ g : Torus1 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN1D p g ≤ ENNReal.ofReal M → m0 ≤ mass1D g →
      Relaxes p C rate (liftPlanar g) := by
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
  have hbad : ∀ n, ∃ g : Torus1 × Vec3 → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      weightedSupENN1D p g ≤ ENNReal.ofReal M ∧ m0 ≤ mass1D g ∧
      ¬ Relaxes p (B n) (B n)⁻¹ (liftPlanar g) := by
    intro n
    by_contra hn
    apply hno
    refine ⟨B n,(B n)⁻¹,hB n,inv_pos.mpr (hB n),?_⟩
    intro g hg hz hb hm
    by_contra hfail
    exact hn ⟨g,hg,hz,hb,hm,hfail⟩
  choose g hg hz hb hm hfail using hbad
  obtain ⟨σ,f,hσ,hf,hn,hb',hm',hw⟩ := planar_subseq hp hM hm0 g hg hz hb hm
  have hgood := planar_good hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 hp hf hn hb'
    (hm0.trans_le hm')
  have hd := fun n => lift_datum (hg (σ n)) (hz (σ n)) (hb (σ n)) (hm0.trans_le (hm (σ n)))
  obtain ⟨C,r,hC,hr,hev⟩ := stabilizes_of_weak hZ4 hZ5 hBD hLocal hCIP hGLPS3 hp
    hgood _ hd (fun n => c_lift_bound (hb (σ n))) hw
  have hlarge : ∀ᶠ n in atTop, C ≤ B (σ n) :=
    (hBtop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop C)
  obtain ⟨n,hn',hCn,hrn⟩ :=
    (hev.and (hlarge.and (hσ.tendsto_atTop.eventually (hsmall r hr)))).exists
  exact hfail (σ n) (ft_relaxes hC hr hCn hrn.le (hd n) hn').2

private lemma lift_sup_eq (p : ℝ) {g : Torus1 × Vec3 → ℝ} (hg : Measurable g) :
    weightedSupENN1D p g = weightedSupENN3D p (liftPlanar g) := by
  let w := fun z : Torus1 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |g z|)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (((c_ang_meas.comp measurable_snd).pow_const _).mul (continuous_abs.measurable.comp hg))
  change essSup w volume = _
  rw [← c_projection.map_eq]
  exact essSup_map_measure hw.aemeasurable c_projection.measurable.aemeasurable

/-- Corollary 2.9. The constants are uniform over all eligible planar data.
The statement also supplies the solution and the three-dimensional conclusion. -/
theorem cor_planar_proof (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (hLocal : GLPSLocalBounded) {p M m0 : ℝ} (hp : 6 < p) (hM : 0 < M) (hm0 : 0 < m0) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧
      ∀ g : Torus1 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN1D p g ≤ ENNReal.ofReal M → m0 ≤ mass1D g →
      Relaxes p C rate (liftPlanar g) ∧
      ∃ (f : ℝ → Torus1 × Vec3 → ℝ) (m : ℝ) (u : Vec3) (θ : ℝ),
        IsMildPlanarSol p f ∧ f 0 = g ∧ PlanarDatum p g m u θ ∧
        ∀ t ≥ 0, weightedSupENN1D p (fun z => f t z - maxwellian m u θ z.2) ≤
          ENNReal.ofReal (C * Real.exp (-rate * t)) := by
  obtain ⟨C,r,hC,hr,hall⟩ := uniform_lifts hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3
    hLocal hp hM hm0
  refine ⟨C,r,hC,hr,?_⟩
  intro g hg hn hb hm
  have hrel := hall g hg hn hb hm
  obtain ⟨m,u,θ,hd⟩ := planar_parameters hp hg hn (hb.trans_lt ENNReal.ofReal_lt_top)
    (hm0.trans_le hm)
  obtain ⟨f,hf,hf0⟩ := planar_solution hZ6 hd
  refine ⟨hrel,f,m,u,θ,hf,hf0,hd,?_⟩
  obtain ⟨w,m',u',θ',_,_,hmom,hu,he⟩ := hrel
  obtain ⟨hm0',hu0,hθ⟩ := c_moments_unique (lift_moments hd) hmom
  subst m' u' θ'
  intro t ht
  have hm' : Measurable (fun z => f t z - maxwellian m u θ z.2) :=
    (hf.meas.comp (measurable_const.prodMk measurable_id)).sub
      (by unfold maxwellian; fun_prop)
  rw [lift_sup_eq p hm']
  have hcongr := hu _ (lift_sol hf) (congrArg liftPlanar hf0) t ht
  have heq : liftPlanar (fun z => f t z - maxwellian m u θ z.2) =ᵐ[volume]
      (fun z => w t z - maxwellian m u θ z.2) := by
    filter_upwards [hcongr] with z hz
    exact congrArg (fun x => x - maxwellian m u θ z.2) hz
  rw [c_sup_congr heq]
  exact he t ht

end BoltzmannRelaxation.PartII
