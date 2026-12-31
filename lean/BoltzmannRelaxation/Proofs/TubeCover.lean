-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.CoverDefs
public import BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


def transverse (k : ℕ) (x : Torus3) : Torus3 := fun i => if i = 0 then x i else k • x i

def tubeMap (k : ℕ) (z : Torus3 × Vec3) : Torus3 × Vec3 := (transverse k z.1, z.2)

def tubeLift (k : ℕ) (g : Torus3 × Vec3 → ℝ) : Torus3 × Vec3 → ℝ := g ∘ tubeMap k

lemma tube_mp {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (tubeMap k) (volume : Measure (Torus3 × Vec3)) volume := by
  have h : MeasurePreserving (fun x : Torus1 => k • x) volume volume := by
    simpa only [natCast_zsmul] using
      Measure.measurePreserving_zsmul (volume : Measure Torus1) (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0)
  have h' : MeasurePreserving (transverse k) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => (volume : Measure Torus1))
      (fun _ : Fin 3 => (volume : Measure Torus1)) (f := fun i x => if i = 0 then x else k • x)
        (fun i => by
          by_cases hi : i = 0
          · simp only [if_pos hi]
            exact MeasurePreserving.id (volume : Measure Torus1)
          · simpa only [if_neg hi] using h)
  exact h'.prod (MeasurePreserving.id (volume : Measure Vec3))


lemma tube_shift (k : ℕ) (a b : Stretch) (he : k * a.factor = b.factor)
    (s : ℝ) (z : Torus3 × Vec3) :
    tubeMap k (@v_shift3D a s z) = @v_shift3D b s (tubeMap k z) := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases hi : i = 0
  · simp [tubeMap, transverse, v_shift3D, multiplier, hi]
  · simp only [tubeMap, transverse, v_shift3D, multiplier, if_neg hi]
    rw [smul_add,← AddCircle.coe_nsmul, nsmul_eq_mul,← he]
    congr 2
    ring

lemma tube_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → E} (hg : Measurable g) :
    (∫ z, g (tubeMap k z)) = ∫ z, g z := by
  have he := integral_map (tube_mp hk).measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := Measure.map (tubeMap k) volume))
  rw [(tube_mp hk).map_eq] at he
  exact he.symm

lemma tube_sup (p : ℝ) {k : ℕ} (hk : 0 < k)
    {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    weightedSupENN3D p (tubeLift k g) =
      weightedSupENN3D p g := by
  let w := fun z : Torus3 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |g z|)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (((c_ang_meas.comp measurable_snd).pow_const _).mul (continuous_abs.measurable.comp hg))
  have he : essSup w volume = essSup (w ∘ tubeMap k) volume := by
    conv_lhs => rw [← (tube_mp hk).map_eq]
    exact essSup_map_measure hw.aemeasurable (tube_mp hk).measurable.aemeasurable
  exact he.symm

lemma tube_mass {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → ℝ} (hg : Measurable g) :
    mass3D (tubeLift k g) = mass3D g := tube_integral hk hg

lemma tube_moments {k : ℕ} (hk : 0 < k) {g : Torus3 × Vec3 → ℝ} (hg : Measurable g)
    {m θ : ℝ} {u : Vec3} (hx : HasMoments3D (tubeLift k g) m u θ) :
    HasMoments3D g m u θ := by
  refine ⟨hx.hm0,hx.htemp,(tube_mass hk hg).symm.trans hx.eq_mass,?_,?_⟩
  · exact (tube_integral hk (g := fun z => g z • z.2) (hg.smul measurable_snd)).symm.trans
      hx.eq_momentum
  · exact (tube_integral hk (g := fun z => ‖z.2‖ ^ 2 * g z)
      ((measurable_snd.norm.pow_const 2).mul hg)).symm.trans hx.eq_energy

lemma tube_solution {p T : ℝ} {k : ℕ} (hk : 0 < k)
    (a b : Stretch) (he : k * a.factor = b.factor)
    {h : ℝ → Torus3 × Vec3 → ℝ} (hh : @v_IsMild3DSolOn b p T h) :
    @v_IsMild3DSolOn a p T (fun t => tubeLift k (h t)) := by
  have hmap : Measurable (fun p : ℝ × Torus3 × Vec3 => (p.1,tubeMap k p.2)) :=
    measurable_fst.prodMk ((tube_mp hk).measurable.comp measurable_snd)
  have hm := hh.meas.comp hmap
  refine @v_IsMild3DSolOn.mk a p T (fun t => tubeLift k (h t)) ?_ ?_ ?_ ?_
  · exact hm
  · exact fun t ht z => hh.nonneg t ht (tubeMap k z)
  · obtain ⟨B,hB,hb⟩ := hh.bounded
    exact ⟨B,hB,fun t ht => (tube_sup p hk (c_slice_meas hh.meas t)).trans_le (hb t ht)⟩
  · filter_upwards [(tube_mp hk).quasiMeasurePreserving.ae hh.mild_eq] with z hz
    intro t ht
    have eq (s) (w : Vec3) :
        tubeLift k (h s) ((@v_shift3D a s z).1,w) =
          h s ((@v_shift3D b s (tubeMap k z)).1,w) := by
      rw [← tube_shift k a b he]; rfl
    simp_rw [eq]
    exact hz t ht

end BoltzmannRelaxation.PartII
