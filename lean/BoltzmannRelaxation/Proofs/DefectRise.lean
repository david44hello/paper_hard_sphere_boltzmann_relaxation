-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A comparison profile satisfying the equation with forcing -N. -/
structure ApproxOn (p T B : ℝ) (k : ℝ → Torus3 × Vec3 → ℝ)
    (N : ℝ × Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ k t z
  measN : Measurable N
  boundN : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume,
    |N (t,z)| ≤ B * ang z.2 ^ (1-p)
  mild_eq : ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => Q (fun v => k s ((shift3D s z).1, v)) z.2 -
      N (s, shift3D s z)) volume 0 t ∧
    k t (shift3D t z) = k 0 z + ∫ s in (0 : ℝ)..t,
      (Q (fun v => k s ((shift3D s z).1, v)) z.2 - N (s, shift3D s z))

private lemma rise_error {d F E : ℝ → ℝ} {s b : ℝ}
    (hb : |E s| ≤ b) :
    cRise d (fun τ => F τ + E τ) s ≤ cRise d F s + b := by
  have hb' := (abs_nonneg (E s)).trans hb
  by_cases h : 0 ≤ d s
  · simp only [cRise, indicator_of_mem (show s ∈ {τ | 0 ≤ d τ} from h)]
    exact max_le (add_le_add (le_max_left _ _) ((le_abs_self _).trans hb))
      (add_nonneg (le_max_right _ _) hb')
  · simp only [cRise, indicator_of_notMem (show s ∉ {τ | 0 ≤ d τ} from h), zero_add]
    exact hb'

private lemma rise_estimate {t ε C b : ℝ} {d F E f : ℝ → ℝ}
    (ht : 0 ≤ t) (hd : Measurable d) (hz : d 0 = 0)
    (he : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable (fun s => F s + E s) volume 0 r ∧
      d r = d 0 + ∫ s in (0 : ℝ)..r, F s + E s)
    (hi : IntegrableOn f (Icc (0 : ℝ) t) volume)
    (hr : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), cRise d F s ≤ ε + C * f s)
    (hb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |E s| ≤ b) :
    d t ≤ (ε + b) * t + C * ∫ s in Icc (0 : ℝ) t, f s := by
  have h := c_primitive_rise ht hd he
  rw [hz, abs_zero, zero_add] at h
  apply h.trans
  apply c_cost_integral ht hi
  filter_upwards [hr, hb] with s hs hsb
  exact (rise_error hsb).trans (by linarith)

private lemma error_lines {p B T : ℝ} {k : ℝ → CPhase → ℝ} {N : ℝ × CPhase → ℝ}
    (hk : ApproxOn p T B k N) :
    ∀ᵐ w : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      |N (s, shift3D s w)| ≤ B * ang w.2 ^ (1-p) := by
  have hm : MeasurableSet {z : ℝ × CPhase |
      |N (z.1, shift3D z.1 z.2)| ≤ B * ang z.2.2 ^ (1-p)} := by
    simp only [← Real.norm_eq_abs]
    apply measurableSet_le
    · exact (hk.measN.comp (measurable_fst.prodMk core_shift3D_meas)).norm
    · exact measurable_const.mul ((c_ang_meas.comp measurable_snd.snd).pow_const _)
  apply (Measure.ae_ae_comm hm).mp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (c_shift_mp s).quasiMeasurePreserving.ae (hk.boundN s hs)

private lemma defect_lines (hZ5 : ZhuCarlemanZ5)
    {p P t2 ε B : ℝ} (hB : 0 ≤ B) (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ T : ℝ, 0 < T → T ≤ t2 →
      ∀ (h k : ℝ → CPhase → ℝ) (N : ℝ × CPhase → ℝ),
        IsMild3DSolOn p T h → ApproxOn p T B k N → h 0 = k 0 →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        ∀ b : ℝ, 0 ≤ b →
          (∀ s ∈ Icc (0 : ℝ) T,
            fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
          ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z : CPhase ∂volume,
            |h t z - k t z| ≤ B * t2 * ang z.2 ^ (1-p) +
              ε + L * cTravel (fun s y => h s y - k s y) t z := by
  let e := ε / t2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C, hC, hsrc⟩ := c_source_difference hZ5 hp hP he
  refine ⟨C, hC, ?_⟩
  intro T hT hT' h k N hh hk heq hb b hb' hflux t ht
  let d := fun s y => h s y - k s y
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hhb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).1
  have hkb := fun s (hs : s ∈ Icc (0 : ℝ) t) => (hb s (hsub hs)).2
  have hdb : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hhb s hs) (hkb s hs)
  have hgood := (c_good_lines hh.meas hhb).and
    ((c_good_lines hk.meas hkb).and ((c_good_lines hd hdb).and
      ((c_point_lines hP hh.meas hhb).and (c_point_lines hP hk.meas hkb))))
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hgood,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae (error_lines hk),
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hh.mild_eq,
    (c_shift_mp (-t)).quasiMeasurePreserving.ae hk.mild_eq] with z hz hN hh' hk'
  let w := shift3D (-t) z
  let f := fun s => (cMoment d s (shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hm : Measurable (fun s : ℝ => (s, (shift3D s w).1)) :=
      measurable_id.prodMk
        (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
    exact ((c_moment_meas hd).comp hm).ennreal_toReal
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b := by
    filter_upwards [hz.2.2.1, ae_restrict_mem measurableSet_Icc] with s hs hs'
    have hm := hs.2.trans (hflux s (hsub hs'))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
      (le_of_eq (ENNReal.toReal_ofReal hb'))
  obtain ⟨hi, htravel⟩ := c_travel_integral ht.1 hb' hfm hfn hfb
  have hboth : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      cRise (cPathDiff h k w) (cPathSource h k w) s ≤ e + C * f s ∧
      cRise (cPathDiff k h w) (cPathSource k h w) s ≤ e + C * f s := by
    filter_upwards [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs' hd' hv hv' hst
    let x := (shift3D s w).1
    let F := fun u => h s (x, u)
    let G := fun u => k s (x, u)
    have hf : CVelProfile p P F :=
      ⟨(c_slice_meas hh.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hh.nonneg s (hsub hst) (x, u), hs.1⟩
    have hg : CVelProfile p P G :=
      ⟨(c_slice_meas hk.meas s).comp (measurable_const.prodMk measurable_id),
        fun u => hk.nonneg s (hsub hst) (x, u), hs'.1⟩
    have hfe : f s = ∫ u : Vec3, ang u * |F u - G u| :=
      c_moment_real (d := d) (x := x) hp (add_nonneg hP hP)
        (c_slice_meas hd s) hd'.1
    have hfe' : f s = ∫ u : Vec3, ang u * |G u - F u| := by
      rw [hfe]
      apply integral_congr_ae
      filter_upwards with u
      rw [abs_sub_comm]
    have hpos : 0 ≤ e + C * f s := add_nonneg he.le (mul_nonneg hC.le (hfn s))
    constructor
    · by_cases hsg : 0 ≤ cPathDiff h k w s
      · rw [cRise, Set.indicator_of_mem
          (show s ∈ {s | 0 ≤ cPathDiff h k w s} from hsg)]
        refine max_le ?_ hpos
        rw [hfe]
        exact hsrc F G hf hg w.2 hv' (sub_nonneg.mp hsg)
      · rw [cRise, Set.indicator_of_notMem
          (show s ∉ {s | 0 ≤ cPathDiff h k w s} from hsg)]
        exact hpos
    · by_cases hsg : 0 ≤ cPathDiff k h w s
      · rw [cRise, Set.indicator_of_mem
          (show s ∈ {s | 0 ≤ cPathDiff k h w s} from hsg)]
        refine max_le ?_ hpos
        rw [hfe']
        exact hsrc G F hg hf w.2 hv (sub_nonneg.mp hsg)
      · rw [cRise, Set.indicator_of_notMem
          (show s ∉ {s | 0 ≤ cPathDiff k h w s} from hsg)]
        exact hpos
  let E := fun s => N (s, shift3D s w)
  let R := B * ang z.2 ^ (1-p)
  have hR : 0 ≤ R := mul_nonneg hB (Real.rpow_nonneg (ang_pos _).le _)
  have hE : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |E s| ≤ R :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hN
  have hm : Measurable (fun s : ℝ => (s, shift3D s w)) :=
    measurable_id.prodMk (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const))
  have heq' : cPathDiff h k w 0 = 0 := by simp [cPathDiff, heq]
  have hfwd : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => cPathSource h k w s + E s) volume 0 r ∧
      cPathDiff h k w r = cPathDiff h k w 0 +
        ∫ s in (0 : ℝ)..r, cPathSource h k w s + E s := by
    intro r hr
    have h₁ := hh' r (hsub hr)
    have h₂ := hk' r (hsub hr)
    have he : (fun s => cPathSource h k w s + E s) =
        fun s => Q (fun u => h s ((shift3D s w).1, u)) w.2 -
          (Q (fun u => k s ((shift3D s w).1, u)) w.2 - N (s, shift3D s w)) := by
      funext s
      unfold cPathSource E
      ring
    rw [he]
    refine ⟨h₁.1.sub h₂.1, ?_⟩
    unfold cPathDiff w
    rw [c_shift_zero, h₁.2, h₂.2, intervalIntegral.integral_sub h₁.1 h₂.1]
    ring
  have hrev : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun s => cPathSource k h w s + -E s) volume 0 r ∧
      cPathDiff k h w r = cPathDiff k h w 0 +
        ∫ s in (0 : ℝ)..r, cPathSource k h w s + -E s := by
    intro r hr
    have he : (fun s => cPathSource k h w s + -E s) =
        fun s => -(cPathSource h k w s + E s) := by
      funext s
      unfold cPathSource
      ring
    rw [he]
    refine ⟨(hfwd r hr).1.neg, ?_⟩
    rw [intervalIntegral.integral_neg]
    have he' := (hfwd r hr).2
    unfold cPathDiff at *
    linarith only [he']
  have h₁ := rise_estimate ht.1 ((hh.meas.comp hm).sub (hk.meas.comp hm)) heq'
      hfwd hi (hboth.mono fun _ hs => hs.1) hE
  have h₂ := rise_estimate ht.1 ((hk.meas.comp hm).sub (hh.meas.comp hm))
      (show cPathDiff k h w 0 = 0 by simp [cPathDiff, heq]) hrev hi
      (hboth.mono fun _ hs => hs.2) (hE.mono fun s hs => by simpa using hs :
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), |-E s| ≤ R)
  have hw : shift3D t w = z := by
    unfold w
    rw [c_shift_add, neg_add_cancel, c_shift_zero]
  change h t (shift3D t w) - k t (shift3D t w) ≤ _ at h₁
  change k t (shift3D t w) - h t (shift3D t w) ≤ _ at h₂
  rw [hw] at h₁ h₂
  have hrt : (e + R) * t ≤ B * t2 * ang z.2 ^ (1-p) + ε := by
    apply (mul_le_mul_of_nonneg_left (ht.2.trans hT') (add_nonneg he.le hR)).trans
    have he' : e * t2 = ε := div_mul_cancel₀ _ ht2.ne'
    unfold R
    rw [add_mul, he']
    exact le_of_eq (by ring)
  change |h t z - k t z| ≤ B * t2 * ang z.2 ^ (1-p) + ε +
    C * ∫ s in Icc (0 : ℝ) t, f s
  exact (abs_sub_le_iff.mpr ⟨h₁,h₂⟩).trans (add_le_add hrt le_rfl)

end BoltzmannRelaxation.PartII
