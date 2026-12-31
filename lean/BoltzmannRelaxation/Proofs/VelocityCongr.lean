-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The gain only depends on the equivalence class of a bounded velocity profile. -/
lemma velocity_congr (hZ5 : ZhuCarlemanZ5) {p A : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) {F G : Vec3 → ℝ}
    (hm : Measurable F) (hn : ∀ v, 0 ≤ F v) (hb : weightedSupENNVel p F ≤ ENNReal.ofReal A)
    (hm' : Measurable G) (hn' : ∀ v, 0 ≤ G v) (hb' : weightedSupENNVel p G ≤ ENNReal.ofReal A)
    (he : F =ᵐ[volume] G) (v : Vec3) :
    Qplus F F v = Qplus G G v ∧ nu F v = nu G v := by
  have hf : CVelProfile p A F := ⟨hm, hn, hb⟩
  have hg : CVelProfile p A G := ⟨hm', hn', hb'⟩
  have hle : ∀ f g : Vec3 → ℝ,
      CVelProfile p A f → CVelProfile p A g →
      f =ᵐ[volume] g → Qplus f f v ≤ Qplus g g v := by
    intro f g hfp hgp hfg
    have hz : (∫ w : Vec3, ang w * |f w - g w|) = 0 := by
      calc
        _ = ∫ _w : Vec3, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hfg] with w hw
          simp [hw]
        _ = 0 := by simp
    by_contra hnot
    have hpos : 0 < Qplus f f v - Qplus g g v :=
      sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨C, _, hdiff⟩ :=
      c_gain_difference hZ5 hp hA (half_pos hpos)
    have h := hdiff f g hfp hgp v
    rw [hz, mul_zero, add_zero] at h
    exact (not_le_of_gt (half_lt_self hpos)) h
  constructor
  · exact le_antisymm (hle F G hf hg he) (hle G F hg hf he.symm)
  · unfold nu
    apply integral_congr_ae
    filter_upwards [he] with w hw
    exact congrArg (fun a : ℝ => ‖v - w‖ * a) hw

end BoltzmannRelaxation.PartII
