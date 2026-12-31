-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchContinuation
public import BoltzmannRelaxation.Proofs.WeakDefs
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchContinuation
import all BoltzmannRelaxation.Proofs.StretchDrift

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]
set_option maxHeartbeats 1500000

/-- A bound on every local solution with a common initial value lets the
local construction run indefinitely. Each step preserves the whole earlier
representative so the characteristic identity passes to the limit. -/
lemma stretch_continuation (hZ4 : ZhuGainLossZ4) {p A : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hA : 1 ≤ A) (hg : Datum p g)
    (hhb : ∀ T ≥ 0, ∀ h, v_IsMild3DSolOn p T h → h 0 = g →
      weightedSupENN3D p (h T) ≤ ENNReal.ofReal A) :
    ∃ h, v_IsMild3DSol p h ∧ h 0 = g := by
  classical
  obtain ⟨_,_,_,_,_,hbuild⟩ := v_lem_Cloc hZ4 p hp
  obtain ⟨τ,hτ,hstart⟩ := (@hbuild speed).1 A hA
  let t := fun n : ℕ => (n:ℝ) * τ
  have ht (n) : 0 ≤ t n := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hsucc (n) : t (n+1) = t n + τ := by simp [t, add_mul]
  have htmono : Monotone t :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hτ.le
  let W := fun n => {h : ℝ → Torus3 × Vec3 → ℝ // v_IsMild3DSolOn p (t n) h ∧ h 0 = g}
  have hinit : v_IsMild3DSolOn p (t 0) (fun _ => g) := by
    have ht0 : t 0 = 0 := by simp [t]
    rw [ht0]
    refine ⟨hg.meas.comp measurable_snd,fun _ _ => hg.nonneg,?_,?_⟩
    · exact ⟨weightedNorm3D p g,ENNReal.toReal_nonneg,
        fun _ _ => c_sup_le hg.finite.ne le_rfl⟩
    · filter_upwards with z
      intro s hs
      have h0 := le_antisymm hs.2 hs.1
      simp [h0,v_c_shift_zero]
  have next : ∀ n, ∀ h : W n, ∃ k : W (n+1), ∀ r ≤ t n, k.val r = h.val r := by
    intro n h
    have hh := h.property.1
    have he := h.property.2
    have hb := hhb _ (ht n) _ hh he
    obtain ⟨u,hu,hu0,_⟩ := hstart (h.val (t n)) (c_slice_meas hh.meas _)
      (hh.nonneg _ ⟨ht n,le_rfl⟩) hb
    have hj := v_c_join_on (ht n) hτ.le hh hu hu0
    rw [← hsucc n] at hj
    refine ⟨⟨cJoin (t n) h.val u,hj,(c_join_left (ht n)).trans he⟩,?_⟩
    exact fun r hr => c_join_left hr
  choose step hstep using next
  let H : ∀ n, W n := Nat.rec (motive := W) ⟨fun _ => g,hinit,rfl⟩ step
  have agree (n m : ℕ) (hnm : n ≤ m) (r : ℝ) (hr : r ≤ t n) :
      (H m).val r = (H n).val r := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hstep m (H m) r (hr.trans (htmono hm))).trans ih
  choose j hj using fun r : ℝ => exists_nat_gt (r / τ)
  have hj' (r) : r ≤ t (j r) := ((div_lt_iff₀ hτ).mp (hj r)).le
  let F := fun r => (H (j r)).val r
  have heq (n) (r) (hr : r ≤ t n) : F r = (H n).val r := by
    rcases le_total n (j r) with h|h
    · exact agree n _ h r hr
    · exact (agree _ _ h r (hj' r)).symm
  have hFm : Measurable (Function.uncurry F) := by
    refine measurable_of_tendsto_metrizable (f := fun n => Function.uncurry (H n).val)
      (fun n => (H n).property.1.meas) ?_
    apply tendsto_pi_nhds.mpr
    intro z
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (j z.1)).mono fun n hn =>
      congrFun (heq n z.1 ((hj' _).trans (htmono hn))) z.2)
  refine ⟨F, v_c_global_of_on ?_, (H (j 0)).property.2⟩
  intro T hT
  have hh := v_c_restrict (H (j T)).property.1 (hj' T)
  have hsame (r) (hr : r ≤ T) := heq (j T) r (hr.trans (hj' T))
  refine ⟨hFm,?_,?_,?_⟩
  · intro r hr
    rw [hsame r hr.2]
    exact hh.nonneg r hr
  · obtain ⟨B,hB,hb⟩ := hh.bounded
    exact ⟨B,hB,fun r hr => by rw [hsame r hr.2]; exact hb r hr⟩
  · filter_upwards [hh.mild_eq] with z hz
    intro r hr
    obtain ⟨hi,he⟩ := hz r hr
    let G := fun s => Q (fun w => F s ((v_shift3D s z).1,w)) z.2
    obtain ⟨hi',he'⟩ := c_interval_congr (g := G) hr.1 hi
      (fun s hs => by unfold G; rw [hsame s (hs.2.trans hr.2)])
    refine ⟨hi',?_⟩
    rw [hsame r hr.2,hsame 0 hT,he]
    exact congrArg (_ + ·) he'.symm

end BoltzmannRelaxation.PartII
