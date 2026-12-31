-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PlanarParameters
import all BoltzmannRelaxation.Proofs.PlanarParameters

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma move_bound {p : ℝ} (hp : 6 < p) (u : Vec3) (x : Torus1) (g : Torus1 × Vec3 → ℝ) :
    weightedSupENN1D p (fun z => g (z.1 + x,z.2 + u)) ≤
      ENNReal.ofReal (Real.sqrt (2 + 2 * ‖u‖ ^ 2) ^ p) * weightedSupENN1D p g := by
  have hmp := (measurePreserving_add_right (volume : Measure Torus1) x).prod
    (measurePreserving_add_right (volume : Measure Vec3) u)
  refine essSup_le_of_ae_le _ ?_
  have h := c_ae_sup (fun z : Torus1 × Vec3 =>
    ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with z hz
  let K := Real.sqrt (2 + 2 * ‖u‖ ^ 2) ^ p
  have hK : 0 ≤ K := by unfold K; positivity
  have hang : ang z.2 ≤ Real.sqrt (2 + 2 * ‖u‖ ^ 2) * ang (z.2 + u) := by
    simpa [norm_neg] using ang_add_le_mul (z.2 + u) (-u)
  have hangp : ang z.2 ^ p ≤ K * ang (z.2 + u) ^ p := by
    exact (Real.rpow_le_rpow (ang_pos _).le hang (by linarith : 0 ≤ p)).trans_eq
      (Real.mul_rpow (by positivity) (ang_pos _).le)
  refine le_trans ?_ (mul_le_mul_right hz (ENNReal.ofReal K))
  change ENNReal.ofReal (ang z.2 ^ p * |g (z.1+x,z.2+u)|) ≤
    ENNReal.ofReal K * ENNReal.ofReal (ang (z.2+u) ^ p * |g (z.1+x,z.2+u)|)
  rw [← ENNReal.ofReal_mul hK,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hangp (abs_nonneg _))

private lemma move_solution {p : ℝ} (hp : 6 < p) (u : Vec3)
    {f : ℝ → Torus1 × Vec3 → ℝ} (hsol : IsMildPlanarSol p f) :
    IsMildPlanarSol p (galileanShift1D u f) := by
  let K : ℝ := Real.sqrt (2 + 2 * ‖u‖ ^ 2) ^ p
  have hKpos : 0 < K := by positivity
  have hshift_mp : ∀ t : ℝ, MeasurePreserving
      (fun xv : Torus1 × Vec3 => (xv.1 + ((t * u 0 : ℝ) : Torus1), xv.2 + u))
      (volume : Measure (Torus1 × Vec3)) volume := by
    intro t
    exact (measurePreserving_add_right (volume : Measure Torus1) ((t * u 0 : ℝ) : Torus1)).prod
      (measurePreserving_add_right (volume : Measure Vec3) u)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : Measurable (fun p : ℝ × Torus1 × Vec3 =>
        (p.1, (p.2.1 + ((p.1 * u 0 : ℝ) : Torus1), p.2.2 + u))) := by fun_prop
    exact hsol.meas.comp hm
  · intro t ht xv; exact hsol.nonneg t ht _
  · intro T hT
    obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc T hT
    refine ⟨K * M, by positivity, fun t ht => ?_⟩
    calc weightedSupENN1D p (galileanShift1D u f t)
        ≤ ENNReal.ofReal K * weightedSupENN1D p (f t) := move_bound hp u ((t * u 0 : ℝ) : Torus1) (f t)
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal M := by gcongr; exact hM t ht
      _ = ENNReal.ofReal (K * M) := (ENNReal.ofReal_mul (le_of_lt hKpos)).symm
  · have hmp0 := hshift_mp 0
    have h_ae := hmp0.quasiMeasurePreserving.ae hsol.mild_eq
    filter_upwards [h_ae] with xv hxv t ht
    have hxv' := hxv t ht
    simp only [zero_mul, QuotientAddGroup.mk_zero, add_zero] at hxv'
    have hpt : ∀ s : ℝ,
        galileanShift1D u f s (shift1D s xv) = f s (shift1D s (xv.1, xv.2 + u)) := by
      intro s
      simp only [galileanShift1D, shift1D, PiLp.add_apply, mul_add, add_assoc]
      congr 2
    have hQ : ∀ s : ℝ,
        Q (fun w => galileanShift1D u f s ((shift1D s xv).1, w)) xv.2 =
        Q (fun w => f s ((shift1D s (xv.1, xv.2 + u)).1, w)) (xv.2 + u) := by
      intro s
      have hloc : (fun w => galileanShift1D u f s ((shift1D s xv).1, w)) =
          fun w => f s ((shift1D s (xv.1, xv.2 + u)).1, w + u) := by
        ext w
        simp only [galileanShift1D, shift1D, PiLp.add_apply, mul_add, add_assoc]
        congr 2
      rw [hloc]
      exact Q_comp_add_right (fun w => f s ((shift1D s (xv.1, xv.2 + u)).1, w)) u xv.2
    simp_rw [hQ, hpt]
    simpa [galileanShift1D, shift1D] using hxv'

private lemma center_data {p m0 temp : ℝ} {u : Vec3} {g : Torus1 × Vec3 → ℝ}
    (hdat : PlanarDatum p g m0 u temp) :
    PlanarDatum p (fun z => g (z.1,z.2+u)) m0 0 temp := by
  have hp := hdat.hp
  obtain ⟨hf0_int,hf0_mom_int,hf0_en_int⟩ := planar_moment_integrals hp hdat.meas
    hdat.nonneg hdat.finite_norm
  -- Helper: integral over `Torus1 × Vec3` is invariant under `v ↦ v + u`
  let shiftV : (Torus1 × Vec3) ≃ᵐ (Torus1 × Vec3) :=
    (MeasurableEquiv.refl Torus1).prodCongr (MeasurableEquiv.addRight u)
  have hshiftV_mp : MeasurePreserving shiftV (volume : Measure (Torus1 × Vec3)) volume :=
    (MeasurePreserving.id (volume : Measure Torus1)).prod
      (measurePreserving_add_right (volume : Measure Vec3) u)
  have hint_shift_R : ∀ (g : Torus1 × Vec3 → ℝ),
      (∫ xv : Torus1 × Vec3, g (xv.1, xv.2 + u)) = ∫ xv : Torus1 × Vec3, g xv := fun g =>
    hshiftV_mp.integral_comp' g
  have hint_shift_Vec3 : ∀ (g : Torus1 × Vec3 → Vec3),
      (∫ xv : Torus1 × Vec3, g (xv.1, xv.2 + u)) = ∫ xv : Torus1 × Vec3, g xv := fun g =>
    hshiftV_mp.integral_comp' g
  -- 2. `PlanarDatum p (galileanShift1D u (fun _ => g) 0) m0 0 temp`
  have hdat' : PlanarDatum p (galileanShift1D u (fun _ => g) 0) m0 0 temp := by
    have h0eq : galileanShift1D u (fun _ => g) 0 = fun xv => g (xv.1, xv.2 + u) := by
      ext xv; simp [galileanShift1D]
    refine ⟨hp, ?_, ?_, hdat.hm0, hdat.htemp, ?_, ?_, ?_, ?_⟩
    · rw [h0eq]; exact hdat.meas.comp (measurable_fst.prodMk (measurable_snd.add_const u))
    · intro xv; rw [h0eq]; exact hdat.nonneg _
    · exact lt_of_le_of_lt (move_bound hp u ((0 * u 0 : ℝ) : Torus1) g) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdat.finite_norm)
    · -- mass
      unfold mass1D; rw [h0eq, hint_shift_R (g)]; exact hdat.eq_mass
    · -- momentum
      unfold momentum1D; rw [h0eq]
      have hrew : (fun xv : Torus1 × Vec3 => g (xv.1, xv.2 + u) • xv.2) =
          fun xv => g (xv.1, xv.2 + u) • ((xv.2 + u) - u) := by ext xv; simp
      rw [hrew, hint_shift_Vec3 (fun xv => g xv • (xv.2 - u))]
      have hsub : (fun xv : Torus1 × Vec3 => g xv • (xv.2 - u)) =
          fun xv => g xv • xv.2 - g xv • u := by ext xv; rw [smul_sub]
      rw [hsub, integral_sub hf0_mom_int (hf0_int.smul_const u), integral_smul_const]
      change momentum1D (g) - mass1D (g) • u = m0 • (0 : Vec3)
      rw [hdat.eq_momentum, hdat.eq_mass, sub_self, smul_zero]
    · unfold energy1D
      rw [h0eq]
      have hrew : (fun xv : Torus1 × Vec3 => ‖xv.2‖ ^ 2 * g (xv.1, xv.2 + u)) =
          fun xv => ‖(xv.2 + u) - u‖ ^ 2 * g (xv.1, xv.2 + u) := by ext xv; simp
      rw [hrew, hint_shift_R (fun xv => ‖xv.2 - u‖ ^ 2 * g xv),
        (planar_variance hf0_int hf0_mom_int hf0_en_int hdat.eq_mass hdat.eq_momentum).2,
        hdat.eq_energy,norm_zero]
      ring
  have h0 : galileanShift1D u (fun _ => g) 0 = fun z => g (z.1,z.2+u) := by
    funext z
    simp [galileanShift1D]
  rwa [h0] at hdat'

lemma planar_solution (hZ6 : ZhuExpGrowthZ6)
    {p m θ : ℝ} {u : Vec3} {g : Torus1 × Vec3 → ℝ} (hg : PlanarDatum p g m u θ) :
    ∃ f, IsMildPlanarSol p f ∧ f 0 = g := by
  obtain ⟨F,hF,he⟩ := (hZ6 p m θ 0 hg.hp hg.hm0 hg.htemp le_rfl).1 _ (center_data hg)
  refine ⟨galileanShift1D (-u) F,move_solution hg.hp (-u) hF,?_⟩
  funext z
  simp [galileanShift1D,he]

end BoltzmannRelaxation.PartII
