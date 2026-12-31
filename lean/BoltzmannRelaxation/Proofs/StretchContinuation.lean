-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchLocal
public import BoltzmannRelaxation.Proofs.StretchDrift
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchLocal
import all BoltzmannRelaxation.Proofs.StretchDrift

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private lemma v_c_global_unique (hZ4 : ZhuGainLossZ4)
    {p : ℝ} (hp : 6 < p) {h k : ℝ → CPhase → ℝ}
    (hh : v_IsMild3DSol p h) (hk : v_IsMild3DSol p k)
    (he : h 0 = k 0) :
    ∀ t ≥ 0, h t =ᵐ[volume] k t := by
  intro t ht
  exact v_c_local_unique hZ4 hp ht (v_c_global_on hh ht)
    (v_c_global_on hk ht) he t ⟨ht, le_rfl⟩

private lemma v_c_global_of_on {p : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : ∀ T ≥ 0, v_IsMild3DSolOn p T h) :
    v_IsMild3DSol p h := by
  refine ⟨(hh 0 le_rfl).meas, ?_, fun T hT => (hh T hT).bounded, ?_⟩
  · intro t ht z
    exact (hh t ht).nonneg t ⟨ht, le_rfl⟩ z
  · have hall := ae_all_iff.mpr (fun n : ℕ =>
      (hh (n : ℝ) (by positivity)).mild_eq)
    filter_upwards [hall] with z hz
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hz n t ⟨ht, hn.le⟩

private lemma v_c_join_global {p a : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hh : v_IsMild3DSolOn p a h) (hk : v_IsMild3DSol p k)
    (he : k 0 = h a) :
    v_IsMild3DSol p (cJoin a h k) := by
  apply v_c_global_of_on
  intro T hT
  exact v_c_restrict (v_c_join_on ha hT hh (v_c_global_on hk hT) he) (by linarith)

private lemma v_c_reach
    (hZ4 : ZhuGainLossZ4) {p q T A L : ℝ}
    (hp : 6 < p) (hq : 6 < q) (hT : 0 < T)
    (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ M : ℝ, A ≤ M ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal A →
        (∀ S : ℝ, 0 < S → S ≤ T →
          ∀ h : ℝ → CPhase → ℝ, v_IsMild3DSolOn p S h → h 0 = h0 →
            (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
            ∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D q (h t) ≤ ENNReal.ofReal L) →
        ∃ h : ℝ → CPhase → ℝ, v_IsMild3DSolOn p T h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ M := by
  obtain ⟨η, C, hη, hη', hC, hlocs⟩ := v_lem_Cloc hZ4 p hp
  obtain ⟨hlocal,hgrowth⟩ := @hlocs speed
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hq
  have hA0 : 0 ≤ A := by linarith
  let B := max A (η⁻¹ * A * Real.exp (η⁻¹ * C * (K * L * T)))
  have hAB : A ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hA.trans hAB
  have hB0 : 0 ≤ B := hA0.trans hAB
  obtain ⟨τ, hτ, hloc⟩ := hlocal B hB
  let M := max B (2 * B / η)
  have hBM : B ≤ M := le_max_left _ _
  have hM : 2 * B / η ≤ M := le_max_right _ _
  refine ⟨M, hAB.trans hBM, ?_⟩
  intro h0 hm hn hb hcontrol
  have hboot : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → CPhase → ℝ, v_IsMild3DSolOn p S h → h 0 = h0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro S hS hST h hh he hbound t ht
    have hq' := hcontrol S hS hST h hh he hbound
    have hfi := c_flux_integral_bound (h := h) ht.1 (mul_nonneg hK.le hL)
      (fun s hs => hflux L hL (h s) (hq' s ⟨hs.1, hs.2.trans ht.2⟩))
    have hfi' : cFluxInt h t ≤ K * L * T :=
      hfi.trans (mul_le_mul_of_nonneg_left (ht.2.trans hST) (mul_nonneg hK.le hL))
    have h00 : weightedNorm3D p (h 0) ≤ A := by
      rw [he]
      exact c_norm_le hA0 hb
    have hexp : Real.exp (η⁻¹ * C * cFluxInt h t) ≤
        Real.exp (η⁻¹ * C * (K * L * T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfi' (by positivity))
    refine (hgrowth S h hS.le hh t ht).trans ?_
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h00 (by positivity))
      hexp (Real.exp_pos _).le (by positivity)
  have hind : ∀ n : ℕ, ∀ S : ℝ, 0 < S → S ≤ T → S ≤ (n : ℝ) * τ →
      ∃ h : ℝ → CPhase → ℝ, v_IsMild3DSolOn p S h ∧ h 0 = h0 ∧
        ∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro S hS _ hSn
      simp only [Nat.cast_zero, zero_mul] at hSn
      exact False.elim ((not_le_of_gt hS) hSn)
    | succ n ih =>
      intro S hS hST hSn
      rw [Nat.cast_succ, add_mul, one_mul] at hSn
      by_cases hsmall : S ≤ τ
      · obtain ⟨h, hh, he, hbound, _⟩ := hloc h0 hm hn
          (hb.trans (ENNReal.ofReal_le_ofReal hAB))
        have hh' := v_c_restrict hh hsmall
        refine ⟨h, hh', he, hboot S hS hST h hh' he ?_⟩
        intro t ht
        exact (hbound t ⟨ht.1, ht.2.trans hsmall⟩).trans hM
      · let a := S - τ
        have ha : 0 < a := sub_pos.mpr (lt_of_not_ge hsmall)
        have haS : a ≤ S := sub_le_self _ hτ.le
        have han : a ≤ (n : ℝ) * τ := by unfold a; linarith
        obtain ⟨h, hh, he, hbound⟩ := ih a ha (haS.trans hST) han
        have hat : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
        have hac := c_sup_le (v_c_finite hh hat) (hbound a hat)
        obtain ⟨k, hk, hk0, hkb, _⟩ := hloc (h a) (c_slice_meas hh.meas a)
          (hh.nonneg a hat) hac
        have hsum : a + τ = S := sub_add_cancel _ _
        have hj := v_c_join_on ha.le hτ.le hh hk hk0
        rw [hsum] at hj
        have hj0 : cJoin a h k 0 = h0 := (c_join_left ha.le).trans he
        refine ⟨cJoin a h k, hj, hj0, hboot S hS hST _ hj hj0 ?_⟩
        intro t ht
        rcases le_total t a with hta | hat'
        · rw [c_join_left hta]
          exact (hbound t ⟨ht.1, hta⟩).trans hBM
        · rw [c_join_right hk0 hat']
          exact (hkb (t - a) ⟨sub_nonneg.mpr hat', by linarith [ht.2]⟩).trans hM
  obtain ⟨n, hn'⟩ := exists_nat_gt (T / τ)
  obtain ⟨h, hh, he, hbound⟩ := hind n T hT le_rfl ((div_lt_iff₀ hτ).mp hn').le
  exact ⟨h, hh, he, fun t ht => (hbound t ht).trans hBM⟩

private lemma v_c_shift_integral (a : ℝ) {g : CPhase → ℝ}
    (hg : Measurable g) :
    (∫ z : CPhase, g (v_shift3D a z)) = ∫ z : CPhase, g z := by
  calc
    (∫ z : CPhase, g (v_shift3D a z)) =
        ∫ z : CPhase, g z ∂(volume.map (v_shift3D a)) := by
          symm
          exact integral_map (v_c_shift_mp a).measurable.aemeasurable
            hg.aestronglyMeasurable
    _ = _ := by rw [(v_c_shift_mp a).map_eq]

private lemma v_c_shift_integrable {g : CPhase → ℝ}
    (hg : Measurable g) (hi : Integrable g volume) (a : ℝ) :
    Integrable (fun z => g (v_shift3D a z)) volume := by
  have hi' : Integrable g (volume.map (v_shift3D a)) := by
    rw [(v_c_shift_mp a).map_eq]
    exact hi
  exact (integrable_map_measure hg.aestronglyMeasurable
    (v_c_shift_mp a).measurable.aemeasurable).mp hi'

private lemma v_c_cancel_shift {B : ℝ} {g : CPhase → ℝ}
    (hg : Measurable g) (hc : CCancel volume g B) (a : ℝ) :
    CCancel volume (fun z => g (v_shift3D a z)) B := by
  refine ⟨v_c_shift_integrable hg hc.1 a, ?_, ?_⟩
  · exact (v_c_shift_integral a hg).trans hc.2.1
  · exact (v_c_shift_integral a hg.norm).le.trans hc.2.2

private lemma v_c_test_conservation
    (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : v_IsMild3DSol p h)
    {ψ : Vec3 → ℝ} (hψ : CTest ψ)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ z : CPhase, ψ z.2 * h t z) =
      ∫ z : CPhase, ψ z.2 * h 0 z := by
  obtain ⟨A, hA, hb⟩ := hh.bounded_on_Icc t ht
  obtain ⟨B, hB, hcancel⟩ := c_collision_cancel hZ4 hp hA hψ
  let G := fun z : ℝ × CPhase =>
    ψ z.2.2 * Q (fun w => h z.1 (z.2.1, w)) z.2.2
  have hG : Measurable G := by
    let F := fun z : (ℝ × CPhase) × Vec3 => h z.1.1 (z.1.2.1, z.2)
    have hF : Measurable F :=
      hh.meas.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk measurable_snd))
    have hq := c_Q_meas hF
      (show Measurable (fun z : ℝ × CPhase => z.2.2) from measurable_snd.snd)
    exact (hψ.1.comp measurable_snd.snd).mul hq
  let R := fun z : ℝ × CPhase => G (z.1, v_shift3D z.1 z.2)
  have hR : Measurable R :=
    hG.comp (measurable_fst.prodMk v_c_shift_cont.measurable)
  have hc : ∀ s ∈ Icc (0 : ℝ) t,
      CCancel volume (fun z => R (s, z))
        ((volume : Measure Torus3).real univ * B) := by
    intro s hs
    have hm : Measurable (fun z => G (s, z)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    apply v_c_cancel_shift hm _ s
    change CCancel ((volume : Measure Torus3).prod (volume : Measure Vec3))
      (fun z => G (s, z)) _
    apply c_cancel_prod hm
    have hd := c_ae_sup
      (fun z : CPhase => ENNReal.ofReal (ang z.2 ^ p * |h s z|))
      ((volume : Measure Torus3).prod (volume : Measure Vec3))
    filter_upwards [Measure.ae_ae_of_ae_prod hd] with x hx
    have hvel : weightedSupENNVel p (fun w => h s (x, w)) ≤
        ENNReal.ofReal A := by
      unfold weightedSupENNVel
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hx] with v hv
      exact hv.trans (hb s hs)
    exact hcancel (fun w => h s (x, w))
      ((c_slice_meas hh.meas s).comp (measurable_const.prodMk measurable_id))
      (fun w => hh.nonneg s hs.1 (x, w)) hvel
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  haveI : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  have hc' : ∀ᵐ s ∂μ, CCancel volume (fun z => R (s, z))
      ((volume : Measure Torus3).real univ * B) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hc s ⟨hs.1.le, hs.2⟩
  obtain ⟨hi, hz, _⟩ := c_cancel_prod hR hc'
  have h0 : Integrable (fun z : CPhase => ψ z.2 * h 0 z) volume :=
    c_test_integrable hp hA (c_slice_meas hh.meas 0) (hb 0 ⟨le_rfl, ht⟩)
      hψ.1 hψ.2.1
  have hit : Integrable (fun z : CPhase => ψ z.2 * h t z) volume :=
    c_test_integrable hp hA (c_slice_meas hh.meas t) (hb t ⟨ht, le_rfl⟩)
      hψ.1 hψ.2.1
  have hmt : Measurable (fun z : CPhase => ψ z.2 * h t z) :=
    (hψ.1.comp measurable_snd).mul (c_slice_meas hh.meas t)
  have hshift := v_c_shift_integrable hmt hit t
  rw [← v_c_shift_integral t hmt]
  apply sub_eq_zero.mp
  rw [← integral_sub hshift h0]
  calc
    _ = ∫ z : CPhase, ∫ s, R (s, z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh.mild_eq] with z hz'
      change ψ z.2 * h t (v_shift3D t z) - ψ z.2 * h 0 z =
        ∫ s in Ioc (0 : ℝ) t,
          ψ z.2 * Q (fun w => h s ((v_shift3D s z).1, w)) z.2
      rw [(hz' t ht).2, intervalIntegral.integral_of_le ht, integral_const_mul]
      ring
    _ = ∫ z, R z ∂μ.prod volume := (integral_prod_symm _ hi).symm
    _ = 0 := hz

private lemma v_c_momentum_coordinate {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : v_IsMild3DSol p h)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 3) :
    momentum3D (h t) i = ∫ z : CPhase, z.2 i * h t z := by
  obtain ⟨A, hA, hb⟩ := hh.bounded_on_Icc t ht
  have hi := c_momentum_integrable hp hA (c_slice_meas hh.meas t)
    (hb t ⟨ht, le_rfl⟩)
  let L : Vec3 →L[ℝ] ℝ := innerSL ℝ (stdBasis i)
  have hL : ∀ v : Vec3, L v = v i := by
    intro v
    exact inner_stdBasis_left i v
  calc
    momentum3D (h t) i = L (∫ z : CPhase, h t z • z.2) :=
      (hL _).symm
    _ = ∫ z : CPhase, L (h t z • z.2) := (L.integral_comp_comm hi).symm
    _ = ∫ z : CPhase, z.2 i * h t z := by
      apply integral_congr_ae
      filter_upwards with z
      rw [map_smul, hL, smul_eq_mul, mul_comm]

private lemma v_c_moments
    (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : v_IsMild3DSol p h)
    {t : ℝ} (ht : 0 ≤ t) {m θ : ℝ} {u : Vec3} :
    HasMoments3D (h t) m u θ ↔ HasMoments3D (h 0) m u θ := by
  have hmass : mass3D (h t) = mass3D (h 0) := by
    simpa only [mass3D, one_mul] using
      v_c_test_conservation hZ4 hp hh c_test_one t ht
  have henergy : energy3D (h t) = energy3D (h 0) :=
    v_c_test_conservation hZ4 hp hh c_test_energy t ht
  have hmom : momentum3D (h t) = momentum3D (h 0) := by
    ext i
    rw [v_c_momentum_coordinate hp hh t ht i,
      v_c_momentum_coordinate hp hh 0 le_rfl i]
    exact v_c_test_conservation hZ4 hp hh (c_test_coordinate i) t ht
  constructor
  · intro hd
    exact ⟨hd.hm0, hd.htemp, hmass.symm.trans hd.eq_mass,
      hmom.symm.trans hd.eq_momentum, henergy.symm.trans hd.eq_energy⟩
  · intro hd
    exact ⟨hd.hm0, hd.htemp, hmass.trans hd.eq_mass,
      hmom.trans hd.eq_momentum, henergy.trans hd.eq_energy⟩

end BoltzmannRelaxation.PartII
