-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.ResidualLimit

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma st_slices {f g : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (he : ∀ t ∈ Ioo (0:ℝ) 1, f t =ᵐ[volume] g t) :
    ∀ᵐ tx ∂txMeasure, ∀ᵐ v ∂volume, f tx.1 (tx.2,v) = g tx.1 (tx.2,v) := by
  have h : ∀ᵐ z ∂stMeasure, f z.1 z.2 = g z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact he t ht
  have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
    (volume : Measure Torus3) (volume : Measure Vec3)
  have h' : ∀ᵐ q : (ℝ × Torus3) × Vec3 ∂txMeasure.prod volume,
      f q.1.1 (q.1.2,q.2) = g q.1.1 (q.1.2,q.2) :=
    hmp.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

lemma AverageZero.congr {f g : ℕ → ℝ → Torus3 × Vec3 → ℝ}
    (ha : AverageZero f)
    (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    (he : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, f n t =ᵐ[volume] g n t) : AverageZero g := by
  intro φ hc hs
  refine (ha φ hc hs).congr' ?_
  filter_upwards with n
  apply lintegral_congr_ae
  filter_upwards [st_slices (hf n) (hg n) (he n)] with tx htx
  congr 2
  apply integral_congr_ae
  filter_upwards [htx] with v hv
  rw [hv]

lemma collision_restrict (hZ5 : ZhuCarlemanZ5) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {f : ℝ → Torus3 × Vec3 → ℝ} {t : ℝ}
    (hm : Measurable (Function.uncurry f)) (hn : ∀ z, 0 ≤ f t z)
    (hb : weightedSupENN3D p (f t) ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Torus3 × Vec3 ∂volume,
      gainAt (restrictWeight p A f) (t,z) = gainAt f (t,z) ∧
      nuAt (restrictWeight p A f) (t,z) = nuAt f (t,z) := by
  let g := restrictWeight p A f
  have hgm : Measurable (Function.uncurry g) := meas_restrictWeight hm
  have hset : MeasurableSet {z : Torus3 × Vec3 |
      gainAt g (t,z) = gainAt f (t,z) ∧ nuAt g (t,z) = nuAt f (t,z)} := by
    rw [setOf_and]
    exact (measurableSet_eq_fun
        ((meas_gainAt hgm).comp (measurable_const.prodMk measurable_id))
        ((meas_gainAt hm).comp (measurable_const.prodMk measurable_id))).inter
      (measurableSet_eq_fun
        ((meas_nuAt hgm).comp (measurable_const.prodMk measurable_id))
        ((meas_nuAt hm).comp (measurable_const.prodMk measurable_id)))
  have hge := ae_restrictWeight hA hn hb
  have hgb : weightedSupENN3D p (g t) ≤ ENNReal.ofReal A := by
    apply c_bound_of_ae
    filter_upwards [hge, c_ae_bound hA hb] with z hz hz'
    unfold g
    rw [hz]
    exact hz'
  apply (Measure.ae_prod_iff_ae_ae hset).mpr
  filter_upwards [weak_ae_vel hb,weak_ae_vel hgb,Measure.ae_ae_of_ae_prod hge] with x hx hx' he
  filter_upwards with v
  exact velocity_congr hZ5 hp hA
    ((c_slice_meas hgm t).comp (measurable_const.prodMk measurable_id))
    (fun w => (bound_restrictWeight hA f t (x,w) (p := p)).1) hx'
    ((c_slice_meas hm t).comp (measurable_const.prodMk measurable_id)) (fun _ => hn _) hx he v

/-- Null-set modifications of a solution do not affect the residual estimate. -/
lemma residual_ae (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) (hBD : BDGainCompactness)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    (k : ℕ → ℝ → Torus3 × Vec3 → ℝ) (f : ℝ → Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (k n))) (hf : Measurable (Function.uncurry f))
    (hn : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, ∀ z, 0 ≤ k n t z)
    (ho : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z, 0 ≤ f t z)
    (hb : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, weightedSupENN3D p (k n t) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (ha : AverageZero (fun n t z => k n t z - f t z)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |residual (k n) f z| ∂stMeasure) atTop (𝓝 0) := by
  let K := fun n => restrictWeight p A (k n)
  let F := restrictWeight p A f
  have hK : ∀ n, Measurable (Function.uncurry (K n)) := fun n => meas_restrictWeight (hm n)
  have hF : Measurable (Function.uncurry F) := meas_restrictWeight hf
  have ha' : AverageZero (fun n t z => K n t z - F t z) := by
    apply ha.congr (g := fun n t z => K n t z - F t z) (fun n => (hm n).sub hf) (fun n => (hK n).sub hF)
    intro n t ht
    exact ((ae_restrictWeight hA (hn n t ht) (hb n t ht)).sub
      (ae_restrictWeight hA (ho t ht) (hc t ht))).symm
  have hlim := residual_convergence hZ4 hBD hp hA K F hK hF
    (fun n => bound_restrictWeight hA (k n)) (bound_restrictWeight hA f) ha'
  refine hlim.congr' ?_
  filter_upwards with n
  apply lintegral_congr_ae
  have he : residual (K n) F =ᵐ[stMeasure] residual (k n) f := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (meas_residual (hK n) hF) (meas_residual (hm n) hf))).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [collision_restrict hZ5 hp hA (hm n) (hn n t ht) (hb n t ht),
      collision_restrict hZ5 hp hA hf (ho t ht) (hc t ht),
      ae_restrictWeight hA (hn n t ht) (hb n t ht)] with z h₁ h₂ h₃
    simp only [K,F,residual,h₁.1,h₁.2,h₂.1,h₂.2,h₃]
  filter_upwards [he] with z hz
  rw [hz]

end BoltzmannRelaxation.PartII
