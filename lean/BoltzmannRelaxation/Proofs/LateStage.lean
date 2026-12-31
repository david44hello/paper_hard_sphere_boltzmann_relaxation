-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.LateComparison
public import BoltzmannRelaxation.Proofs.LateResidual

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma uniform_reference {p m θ : ℝ} {u : Vec3}
    {f : ℝ → Torus3 × Vec3 → ℝ} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hf : IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)) :
    ∃ A : ℝ, ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨B,hB,hM⟩ := c_max_sup hp0 hm hθ u
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (hconv.eventually (ge_mem_nhds zero_lt_one)))
  obtain ⟨C,_,hC⟩ := hf.bounded_on_Icc a (ha a le_rfl).1
  refine ⟨max C (1+B),?_⟩
  intro t ht
  rcases le_total t a with h|h
  · exact (hC t ⟨ht,h⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hd := c_sup_le (c_diff_finite (u := u) hp0 hm hθ
    (c_finite (c_global_on hf ht) ⟨ht,le_rfl⟩)) (ha t h).2
  exact (c_add_back zero_le_one hB hd hM).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

lemma uniform_envelope {p m θ M : ℝ} {u : Vec3}
    {f : ℝ → Torus3 × Vec3 → ℝ} (hp : 6 < p) (hm : 0 < m) (hθ : 0 < θ)
    (hf : IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0)) :
    ∃ A : ℝ, 1 ≤ A ∧ M ≤ A ∧ ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A := by
  obtain ⟨C,hC⟩ := uniform_reference hp hm hθ hf hconv
  exact ⟨max 1 (max M C),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    fun t ht => (hC t ht).trans (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

set_option maxHeartbeats 1000000 in
/-- The comparison profiles have small flux error, positive loss and small
source at all sufficiently late times, independently of the initial index. -/
lemma late_stage (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p q m θ A ε c ρ b : ℝ} {u : Vec3} (hp : 6 < p) (hq : 5 < q) (hqp : q < p-1)
    (hm : 0 < m) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hε : 0 < ε) (hc : 0 < c) (hρ : 0 < ρ) (hb : 0 < b)
    (hν : ∀ g : Torus3 × Vec3 → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN3D p (fun z => g z - maxwellian m u θ z.2) ≤ ENNReal.ofReal ρ →
      ∀ᵐ x : Torus3 ∂volume, ∀ v : Vec3, c ≤ nu (fun w => g (x, w)) v)
    {f : ℝ → Torus3 × Vec3 → ℝ} (hf : IsMild3DSol p f)
    (hconv : Tendsto (fun t => weightedNorm3D p
      (fun z => f t z - maxwellian m u θ z.2)) atTop (𝓝 0))
    (hfA : ∀ t ≥ 0, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    {h : ℕ → Torus3 × Vec3 → ℝ}
    (hmh : ∀ n, Measurable (h n)) (hnh : ∀ n z, 0 ≤ h n z)
    (hbh : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A) :
    let k := fun n => comparison f (h n)
    ∃ a : ℝ, 0 < a ∧ ∀ n, ∀ t ≥ a,
      fluxNorm3D (fun z => k n t z - maxwellian m u θ z.2) ≤ ENNReal.ofReal ε ∧
      ∀ᵐ z ∂volume, c ≤ nuAt (k n) (t,z) ∧
        |residual (k n) f (t,z)| ≤ c * (b * ang z.2 ^ (-q)) := by
  intro k
  have hW := add_nonneg hA (add_nonneg hA hA)
  obtain ⟨K,hK,hflux⟩ := c_flux_constant hp
  obtain ⟨δ,hδ,hres⟩ := late_residual hZ4 hZ5 hp hq hqp hW (mul_pos hc hb)
  let d := min ρ (min (ε/K) (δ/K))
  have hd : 0 < d := lt_min hρ (lt_min (div_pos hε hK) (div_pos hδ hK))
  obtain ⟨a,ha,hclose⟩ := late_comparison hZ4 hp hm hθ hf hconv hA (hfA 0 le_rfl) hd
  refine ⟨a,ha,?_⟩
  intro n t ht
  have ht0 := ha.le.trans ht
  obtain ⟨h1,h2⟩ := hclose t ht (h n) (hnh n) (hbh n)
  have hε' : K*d ≤ ε := (le_div_iff₀' hK).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ' : K*d ≤ δ := (le_div_iff₀' hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(hflux d hd.le _ h2).trans (ENNReal.ofReal_le_ofReal hε'),?_⟩
  have hkm : Measurable (Function.uncurry (k n)) := meas_comparison hf.meas (hmh n)
  have hkn : ∀ z, 0 ≤ k n t z := fun z => le_max_left _ _
  have hkb := comparison_bound (c_global_on hf ht0) ⟨ht0,le_rfl⟩ hA (hbh n)
    (fun s hs => hfA s hs.1)
  have hfb := (hfA t ht0).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (add_nonneg hA hA)))
  have hνt := hν (k n t) (c_slice_meas hkm t) hkn
    (h2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hrt := hres (k n) f t hkm hf.meas hkn (hf.nonneg t ht0) hkb hfb
    ((hflux d hd.le _ h1).trans (ENNReal.ofReal_le_ofReal hδ'))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Vec3))).ae hνt,
    hrt] with z hz hr
  exact ⟨hz z.2, by rw [← mul_assoc]; exact hr⟩

end BoltzmannRelaxation.PartII
