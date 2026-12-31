-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PlanarExistence
public import BoltzmannRelaxation.Proofs.WeakDefs

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma lift_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Torus1 × Vec3 → E} (hg : Measurable g) :
    (∫ z : Torus3 × Vec3, g (z.1 0, z.2)) = ∫ z, g z := by
  have he := integral_map c_projection.measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := Measure.map (fun z : Torus3 × Vec3 => (z.1 0,z.2)) volume))
  rw [c_projection.map_eq] at he
  exact he.symm

lemma lift_datum {p M : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hb : weightedSupENN1D p g ≤ ENNReal.ofReal M) (hm : 0 < mass1D g) :
    Datum p (liftPlanar g) :=
  ⟨hg.comp c_projection.measurable,fun z => hn _, hm.trans_eq (lift_integral hg).symm,
    (c_lift_bound hb).trans_lt ENNReal.ofReal_lt_top⟩

lemma lift_moments {p m θ : ℝ} {u : Vec3} {g : Torus1 × Vec3 → ℝ} (hg : PlanarDatum p g m u θ) :
    HasMoments3D (liftPlanar g) m u θ :=
  ⟨hg.hm0,hg.htemp,(lift_integral hg.meas).trans hg.eq_mass,
    (lift_integral (hg.meas.smul measurable_snd)).trans hg.eq_momentum,
    (lift_integral ((measurable_snd.norm.pow_const 2).mul hg.meas)).trans hg.eq_energy⟩

lemma lift_sol {p : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ} (hf : IsMildPlanarSol p f) :
    IsMild3DSol p (fun t => liftPlanar (f t)) := by
  refine ⟨(c_lift_sol hf (le_refl 0)).meas,fun t ht z => hf.nonneg t ht _,
    fun T hT => (c_lift_sol hf hT).bounded,?_⟩
  filter_upwards [c_projection.quasiMeasurePreserving.ae hf.mild_eq] with z hz
  exact hz

private lemma lift_decay {p m θ r C : ℝ} {u : Vec3} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ) (hf : IsMildPlanarSol p f)
    (hr : 0 < r) (hC : 0 < C)
    (he : ∀ t ≥ 0, weightedNorm1D p (fun xv => f t xv - maxwellian m u θ xv.2) ≤
              C * Real.exp (-r * t)) :
    Tendsto (fun t => weightedNorm3D p (fun z => liftPlanar (f t) z - maxwellian m u θ z.2))
      atTop (𝓝 0) := by
  refine c_decay_tendsto (q := p) (m := m) (u := u) (θ := θ)
      (h := fun t => liftPlanar (f t)) (a := 0) hr hC.le ?_
  intro t ht
  rw [sub_zero]
  have hfin := c_planar_diff_finite (u := u) (by linarith only [hp]) hm hθ hf ht
  have hp' : weightedSupENN1D p (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (C * Real.exp (-r * t)) :=
    (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal (he t ht))
  change weightedNorm3D p (liftPlanar (fun z => f t z - maxwellian m u θ z.2)) ≤ _
  exact c_norm_le (mul_nonneg hC.le (Real.exp_pos _).le) (c_lift_bound hp')


lemma planar_good (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p M : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hp : 6 < p) (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hb : weightedSupENN1D p g ≤ ENNReal.ofReal M) (hm : 0 < mass1D g) :
    Good p (liftPlanar g) := by
  obtain ⟨m,u,θ,hd⟩ := planar_parameters hp hg hn (hb.trans_lt ENNReal.ofReal_lt_top) hm
  obtain ⟨f,hf,hf0⟩ := planar_solution hZ6 hd
  obtain ⟨r,hr,hrate⟩ :=
    thm_B_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 p m u θ hp hd.hm0 hd.htemp
  obtain ⟨C,hC,he⟩ := hrate f hf (hf0.symm ▸ hd)
  exact ⟨lift_datum hg hn hb hm,(fun t => liftPlanar (f t)),m,u,θ,lift_sol hf,
    congrArg liftPlanar hf0,lift_moments hd,lift_decay hp hd.hm0 hd.htemp hf hr hC he⟩

end BoltzmannRelaxation.PartII
