-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PlanarGood
public import BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.StretchDrift

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma integrate_spatial_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Vec3 → E} (hf : Integrable f) :
    (∫ z : Torus1 × Vec3, f z.2) = ∫ v, f v := by
  rw [Measure.volume_eq_prod, integral_prod _ (hf.comp_snd volume)]
  simp

/-- Every Maxwellian of positive mass and temperature realizes the
planar and three-dimensional definitions, also on every stretched torus.
The initial datum belongs to the relaxation class for every weight p > 6. -/
theorem maxwellian_witness {p m θ : ℝ} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (u : Vec3) :
    let g : Torus1 × Vec3 → ℝ := fun z => maxwellian m u θ z.2
    PlanarDatum p g m u θ ∧ IsMildPlanarSol p (fun _ => g) ∧
    Good p (liftPlanar g) ∧ HasMoments3D (liftPlanar g) m u θ ∧
    ∀ a : Stretch, @v_IsMild3DSol a p (fun _ => liftPlanar g) := by
  intro g
  have hg : Measurable g := by unfold g maxwellian; fun_prop
  have hn (z) : 0 ≤ g z := (maxwellian_pos hm hθ u _).le
  obtain ⟨B,hB,hb⟩ := c_maxwellian_bound (p := p) (by linarith) hm hθ u
  have hsup : weightedSupENN1D p g ≤ ENNReal.ofReal B :=
    essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (hb z.2))
  obtain ⟨hi,hj,hk,he⟩ := near_maxwellian_moments hm hθ u
  have hd : PlanarDatum p g m u θ := by
    refine ⟨hp,hg,hn,hm,hθ,hsup.trans_lt ENNReal.ofReal_lt_top,?_,?_,?_⟩
    · exact (integrate_spatial_constant hi).trans (integral_maxwellian hθ u)
    · exact (integrate_spatial_constant hj).trans (integral_maxwellian_smul hθ u)
    · exact (integrate_spatial_constant hk).trans he
  have hs : IsMildPlanarSol p (fun _ => g) := by
    refine ⟨hg.comp measurable_snd,fun _ _ => hn,fun _ _ => ⟨B,hB,fun _ _ => hsup⟩,?_⟩
    refine Eventually.of_forall fun z t _ => ?_
    have hz (s : ℝ) : Q (fun v => g ((shift1D s z).1,v)) z.2 = 0 :=
      Q_maxwellian_eq_zero m θ u z.2
    simp only [hz,intervalIntegrable_const,intervalIntegral.integral_zero,add_zero,true_and]
    rfl
  refine ⟨hd,hs,?_,lift_moments hd,fun a =>
    v_c_global_of_on (speed := a) (fun _ ht => v_c_lift_sol hs ht)⟩
  refine ⟨lift_datum hg hn hsup (hm.trans_eq hd.eq_mass.symm),_,m,u,θ,lift_sol hs,rfl,
    lift_moments hd,?_⟩
  have heq : ∀ z : Torus3 × Vec3, liftPlanar g z - maxwellian m u θ z.2 = 0 :=
    fun _ => sub_self _
  simp only [heq]
  simpa [weightedNorm3D,weightedSupENN3D] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))


end BoltzmannRelaxation.PartII
