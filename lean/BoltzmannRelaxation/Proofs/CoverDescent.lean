-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.CoverFlow
public import BoltzmannRelaxation.Proofs.NearFinish

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


/-- Uniqueness identifies every local solution after magnification with
the given global solution, including at the endpoint. -/
lemma cover_compare (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} {k : ℕ} (hp : 6 < p) (hk : 0 < k)
    {h F : ℝ → Torus3 × Vec3 → ℝ} (hh : IsMild3DSolOn p T h)
    (hF : IsMild3DSol p F) (he : F 0 = magnify k (h 0))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    magnify k (h t) =ᵐ[volume] F (t/k) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hT := div_nonneg (ht.1.trans ht.2) hk'.le
  have hat : t/k ∈ Icc (0:ℝ) (T/k) :=
    ⟨div_nonneg ht.1 hk'.le,div_le_div_of_nonneg_right ht.2 hk'.le⟩
  have hc := c_local_unique hZ4 hp hT (enlarge_sol hk hh) (c_global_on hF hT)
    ((enlarge_start k h).trans he.symm) _ hat
  simpa only [enlarge,mul_div_cancel₀ _ hk'.ne'] using hc

lemma cover_decay (hZ4 : ZhuGainLossZ4)
    {p T C rate m θ : ℝ} {u : Vec3} {k : ℕ}
    (hp : 6 < p) (hk : 0 < k)
    {h F : ℝ → Torus3 × Vec3 → ℝ} (hh : IsMild3DSolOn p T h)
    (hF : IsMild3DSol p F) (he : F 0 = magnify k (h 0))
    (hd : ∀ s ≥ 0, weightedSupENN3D p (fun z => F s z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (C * Real.exp (-rate * s))) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    weightedSupENN3D p (fun z => h t z - maxwellian (m/k) u θ z.2) ≤
      ENNReal.ofReal ((C/k) * Real.exp (-(rate/k) * t)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hgm : Measurable (fun z => h t z - maxwellian (m/k) u θ z.2) :=
    (c_slice_meas hh.meas t).sub (by unfold maxwellian; fun_prop)
  have hcomp := cover_compare hZ4 hp hk hh hF he ht
  have hcongr : magnify k (fun z => h t z - maxwellian (m/k) u θ z.2) =ᵐ[volume]
      (fun z => F (t/k) z - maxwellian m u θ z.2) := by
    filter_upwards [hcomp] with z hz
    rw [← hz]
    unfold magnify
    rw [mul_sub]
    congr 1
    change (k:ℝ) * maxwellian (m/k) u θ z.2 = maxwellian m u θ z.2
    unfold maxwellian
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hk'.ne']
  apply (cover_sup_iff hk hgm).mp
  rw [c_sup_congr hcongr,← mul_assoc,mul_div_cancel₀ _ hk'.ne',
    show -(rate/(k:ℝ))*t = -rate*(t/k) by ring]
  exact hd _ (div_nonneg ht.1 hk'.le)

set_option maxHeartbeats 700000 in
/-- Continuation and descent of the exponential bound through the covering.
There is no need to choose a periodic representative on every characteristic. -/
lemma descend_relaxation (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p C rate : ℝ} {k : ℕ} {g : Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hk : 0 < k) (hC : 0 < C) (hr : 0 < rate)
    (hg : Datum p g) (hrel : Relaxes p C rate (magnify k g)) :
    Relaxes p (C/k) (rate/k) g := by
  have hk' : 0 < (k:ℝ) := by positivity
  obtain ⟨F,m,u,θ,hF,he,hm,_,hd⟩ := hrel
  have hm' := cover_moments hk hg.meas hm
  obtain ⟨r,hr0,hnear⟩ := near_finish hZ4 hZ5 hCIP hGLPS3 u hp hm'.hm0 hm'.htemp
  obtain ⟨T,hT,hdec⟩ := c_exp_small (div_pos hC hk').le (div_pos hr hk') hr0
  obtain ⟨P,hP,hb⟩ := hF.bounded_on_Icc (T/k) (div_pos hT hk').le
  have hbound : ∀ S : ℝ, S ≤ T → ∀ h, IsMild3DSolOn p S h → h 0 = g →
      ∀ t ∈ Icc (0:ℝ) S, weightedSupENN3D p (h t) ≤ ENNReal.ofReal (P/k) := by
    intro S hST h hh h0 t ht
    apply (cover_sup_iff hk (c_slice_meas hh.meas t)).mp
    have he' := he.trans (congrArg (magnify k) h0.symm)
    rw [mul_div_cancel₀ _ hk'.ne',c_sup_congr (cover_compare hZ4 hp hk hh hF he' ht)]
    exact hb _ ⟨div_nonneg ht.1 hk'.le,div_le_div_of_nonneg_right (ht.2.trans hST) hk'.le⟩
  have hA : weightedSupENN3D p g ≤ ENNReal.ofReal (max 1 (weightedNorm3D p g)) :=
    c_sup_le hg.finite.ne (le_max_right _ _)
  have hP' := div_nonneg hP hk'.le
  obtain ⟨_,_,hreach⟩ := c_reach hZ4 hp hp hT (le_max_left 1 (weightedNorm3D p g)) hP'
  obtain ⟨h,hh,h0,_⟩ := hreach g hg.meas hg.nonneg hA
    (fun S _ hST w hw hw0 _ => hbound S hST w hw hw0)
  obtain ⟨_,_,_,_,hfinish⟩ := hnear T _ hT hP'
  have ht := cover_decay hZ4 hp hk hh hF (he.trans (congrArg (magnify k) h0.symm)) hd
    (show T ∈ Icc (0:ℝ) T from ⟨hT.le,le_rfl⟩)
  have hrx := hfinish h hh (hbound T le_rfl h hh h0)
    (ht.trans (ENNReal.ofReal_le_ofReal (hdec T le_rfl).le))
  rw [h0] at hrx
  obtain ⟨w,_,_,_,hw,hw0,_,hu,_⟩ := hrx
  refine ⟨w,m/k,u,θ,hw,hw0,hm',hu,?_⟩
  intro t ht0
  exact cover_decay hZ4 hp hk (c_global_on hw ht0) hF
    (he.trans (congrArg (magnify k) hw0.symm)) hd ⟨ht0,le_rfl⟩

end BoltzmannRelaxation.PartII
