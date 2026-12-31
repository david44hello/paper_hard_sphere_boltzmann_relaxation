-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartB_LinearDecayBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_Linear
import all BoltzmannRelaxation.Proofs.PartB_LinearDecayBase

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### From `L²(1/M)` decay to weighted supremum decay (iterated Duhamel formula) -/

set_option maxHeartbeats 1200000 in
/-- Covering bound for a velocity-shifted spatial integral on `𝕋³`:
for `τ > 0`, `R ≥ 0`, `x0 : Torus3`, and measurable `F : Torus3 → ℝ≥0∞`,
`∫⁻ w in closedBall 0 R, F (x0 - τ w) ≤ ofReal ((2 * R + 3 / τ) ^ 3) * ∫⁻ x, F x`. -/
private lemma lin_torus_cover_bound {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (x0 : Torus3) (F : Torus3 → ℝ≥0∞) (hFm : Measurable F) :
    (∫⁻ w in Metric.closedBall (0 : Vec3) R,
        F (fun i => x0 i + ((-τ * w i : ℝ) : Torus1))) ≤
      ENNReal.ofReal ((2 * R + 3 / τ) ^ 3) * ∫⁻ x : Torus3, F x := by
  let e3 : (Fin 3 → ℝ) ≃ᵐ Vec3 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he3_mp : MeasurePreserving e3 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  let N : ℕ := Nat.ceil (2 * R * τ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  -- Cover `closedBall 0 R` by `N^3` cubes of side `τ⁻¹`
  let Ik : Fin N → Set ℝ := fun k => Ioc (-R + (k : ℝ) * τ⁻¹) (-R + ((k : ℝ) + 1) * τ⁻¹)
  let Q : (Fin 3 → Fin N) → Set (Fin 3 → ℝ) := fun k => Set.univ.pi (fun i => Ik (k i))
  have hQ_meas (k : Fin 3 → Fin N) : MeasurableSet (Q k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hcover : e3 ⁻¹' Metric.closedBall (0 : Vec3) R ⊆
      ⋃ k : Fin 3 → Fin N, {u : Fin 3 → ℝ | ∀ i : Fin 3, u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)} := by
    intro u hu
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hu
    have hcoord (i : Fin 3) : ∃ k : Fin N, u i ∈ Icc (-R + (k : ℝ) * τ⁻¹) (-R + ((k : ℝ) + 1) * τ⁻¹) := by
      have hui : |u i| ≤ R := by
        have h1 : |e3 u i| ≤ ‖e3 u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (e3 u) i
        exact h1.trans hu
      have hlo : -R ≤ u i := (abs_le.mp hui).1
      have hhi : u i ≤ R := (abs_le.mp hui).2
      let m : ℕ := Nat.floor ((u i + R) * τ)
      have hm_lt : m < N := by
        have h1 : (u i + R) * τ ≤ 2 * R * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
        have h2 : (m : ℝ) ≤ (u i + R) * τ := Nat.floor_le (mul_nonneg (by linarith) hτ.le)
        have h3 : (m : ℝ) ≤ (Nat.ceil (2 * R * τ) : ℝ) := (h2.trans h1).trans (Nat.le_ceil _)
        have h4 : m ≤ Nat.ceil (2 * R * τ) := Nat.cast_le.mp h3
        omega
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · have h1 : (m : ℝ) ≤ (u i + R) * τ := Nat.floor_le (mul_nonneg (by linarith) hτ.le)
        have h2 : (m : ℝ) * τ⁻¹ ≤ u i + R := (mul_inv_le_iff₀ hτ).mpr h1
        linarith
      · have h1 : (u i + R) * τ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : u i + R ≤ ((m : ℝ) + 1) * τ⁻¹ := ((le_mul_inv_iff₀ hτ).mpr h1.le)
        linarith
    choose fk hfk using hcoord
    exact Set.mem_iUnion.mpr ⟨fk, hfk⟩
  -- For each cube `Q k`, `∫⁻ u in Q k, F(x0 - τ u) = ofReal (τ⁻¹ ^ 3) * ∫⁻ x, F x`
  let φ : (Fin 3 → ℝ) → Torus3 := fun u i => x0 i + ((-τ * u i : ℝ) : Torus1)
  have hφ_meas : Measurable φ := by
    refine Measurable.of_eval fun i => ?_
    exact measurable_const.add (QuotientAddGroup.continuous_mk.measurable.comp
      (measurable_const.mul (measurable_pi_apply i)))
  have hcube (k : Fin 3 → Fin N) :
      (∫⁻ u in Q k, F (φ u)) = ENNReal.ofReal (τ⁻¹ ^ 3) * ∫⁻ x : Torus3, F x := by
    let c : Fin 3 → ℝ := fun i => -R + (k i : ℝ) * τ⁻¹
    -- Coordinatewise `MeasurePreserving` on `Ik (k i)` -> `Torus1`
    have h1d (i : Fin 3) : MeasurePreserving (fun r : ℝ => x0 i + ((-τ * r : ℝ) : Torus1))
        ((ENNReal.ofReal τ) • volume.restrict (Ik (k i))) volume := by
      have hmul : MeasurePreserving (fun r : ℝ => -τ * r)
          ((ENNReal.ofReal τ) • volume.restrict (Ik (k i)))
          (volume.restrict ((fun r => -τ * r) '' Ik (k i))) := by
        have hm : Measurable (fun r : ℝ => -τ * r) := measurable_const.mul measurable_id
        refine ⟨hm, ?_⟩
        ext S hS
        rw [Measure.map_apply hm hS, smul_apply, Measure.restrict_apply (hm hS),
          Measure.restrict_apply hS, smul_eq_mul]
        have hne : (-τ : ℝ) ≠ 0 := neg_ne_zero.mpr hτ.ne'
        have h1 := Real.volume_preimage_mul_left hne (S ∩ (fun r => -τ * r) '' Ik (k i))
        have hpre : (fun r => -τ * r) ⁻¹' (S ∩ (fun r => -τ * r) '' Ik (k i)) =
            (fun r => -τ * r) ⁻¹' S ∩ Ik (k i) := by
          ext r
          constructor
          · rintro ⟨hrS, r', hr', he⟩
            exact ⟨hrS, by rwa [← mul_left_cancel₀ hne he]⟩
          · rintro ⟨hrS, hr'⟩
            exact ⟨hrS, r, hr', rfl⟩
        rw [hpre] at h1
        rw [h1, abs_inv, abs_neg, abs_of_pos hτ, ← mul_assoc, ← ENNReal.ofReal_mul hτ.le,
          mul_inv_cancel₀ hτ.ne', ENNReal.ofReal_one, one_mul]
      have him : (fun r : ℝ => -τ * r) '' Ik (k i) = Ico (-τ * c i - 1) (-τ * c i) := by
        ext y
        simp only [Set.mem_image, Ik, c, Set.mem_Ioc, Set.mem_Ico]
        constructor
        · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · have h1 : -τ * (-R + ((k i : ℝ) + 1) * τ⁻¹) ≤ -τ * r :=
              mul_le_mul_of_nonpos_left hr1 (neg_nonpos.mpr hτ.le)
            have h2 : -τ * (-R + ((k i : ℝ) + 1) * τ⁻¹) = -τ * (-R + (k i : ℝ) * τ⁻¹) - 1 := by
              field_simp [hτ.ne']; ring
            linarith
          · have h1 : -τ * r < -τ * (-R + (k i : ℝ) * τ⁻¹) :=
              mul_lt_mul_of_neg_left hr0 (neg_lt_zero.mpr hτ)
            exact h1
        · rintro ⟨hy0, hy1⟩
          refine ⟨-τ⁻¹ * y, ⟨?_, ?_⟩, by field_simp [hτ.ne']⟩
          · have h1 := mul_lt_mul_of_neg_left hy1 (neg_lt_zero.mpr (inv_pos.mpr hτ))
            have h2 : -τ⁻¹ * (-τ * (-R + (k i : ℝ) * τ⁻¹)) = -R + (k i : ℝ) * τ⁻¹ := by
              field_simp [hτ.ne']
            linarith
          · have h1 := mul_le_mul_of_nonpos_left hy0 (neg_nonpos.mpr (inv_pos.mpr hτ).le)
            have h2 : -τ⁻¹ * (-τ * (-R + (k i : ℝ) * τ⁻¹) - 1) = -R + ((k i : ℝ) + 1) * τ⁻¹ := by
              field_simp [hτ.ne']; ring
            linarith
      have hmk : MeasurePreserving (QuotientAddGroup.mk : ℝ → Torus1)
          (volume.restrict ((fun r => -τ * r) '' Ik (k i))) volume := by
        rw [him, Measure.restrict_congr_set Ico_ae_eq_Ioc]
        simpa only [sub_add_cancel] using AddCircle.measurePreserving_mk (1 : ℝ) (-τ * c i - 1)
      exact (measurePreserving_add_left (volume : Measure Torus1) (x0 i)).comp (hmk.comp hmul)
    have hfin (i : Fin 3) : IsFiniteMeasure ((ENNReal.ofReal τ) • volume.restrict (Ik (k i))) := by
      have : IsFiniteMeasure (volume.restrict (Ik (k i))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    let μQ : Measure (Fin 3 → ℝ) := Measure.pi fun i : Fin 3 => (ENNReal.ofReal τ) • volume.restrict (Ik (k i))
    have hmp3 : MeasurePreserving φ μQ volume := by
      have hprod := MeasureTheory.measurePreserving_pi _ _ (fun i : Fin 3 => h1d i)
      exact hprod
    have hμQ_eq : μQ = (ENNReal.ofReal (τ ^ 3)) • volume.restrict (Q k) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
      have hone (i : Fin 3) : ((ENNReal.ofReal τ) • volume.restrict (Ik (k i))) (s i) =
          ENNReal.ofReal τ * volume (s i ∩ Ik (k i)) := by
        rw [smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]
      rw [Finset.prod_congr rfl fun i _ => hone i, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hτ.le]
    have hl := hmp3.lintegral_comp hFm
    rw [hμQ_eq, lintegral_smul_measure, smul_eq_mul] at hl
    have hτ3_pos : 0 < τ ^ 3 := pow_pos hτ 3
    rw [← hl, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hτ.le) 3),
      ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, ENNReal.ofReal_one, one_mul]
  -- Replace `Icc` by `Ioc` (a.e. equal), sum over `k : Fin 3 → Fin N`
  have hQ_ae (k : Fin 3 → Fin N) :
      {u : Fin 3 → ℝ | ∀ i : Fin 3, u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)} =ᵐ[volume] Q k := by
    have heq : {u : Fin 3 → ℝ | ∀ i : Fin 3, u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)} =
        Icc (fun i => -R + (k i : ℝ) * τ⁻¹) (fun i => -R + ((k i : ℝ) + 1) * τ⁻¹) := by
      ext u
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [heq]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))).symm
  have hchange : (∫⁻ w in Metric.closedBall (0 : Vec3) R, F (fun i => x0 i + ((-τ * w i : ℝ) : Torus1))) =
      ∫⁻ u in e3 ⁻¹' Metric.closedBall (0 : Vec3) R, F (φ u) := by
    have h1 := (he3_mp.restrict_preimage (s := Metric.closedBall (0 : Vec3) R) measurableSet_closedBall).lintegral_comp_emb e3.measurableEmbedding
      (fun w : Vec3 => F (fun i => x0 i + ((-τ * w i : ℝ) : Torus1)))
    exact h1.symm
  rw [hchange]
  have hunion : (∫⁻ u in e3 ⁻¹' Metric.closedBall (0 : Vec3) R, F (φ u)) ≤
      ∑ k : Fin 3 → Fin N, ∫⁻ u in Q k, F (φ u) := by
    have h1 := lintegral_mono_set (μ := volume) (f := fun u => F (φ u)) hcover
    have h2 : (∫⁻ u in ⋃ k : Fin 3 → Fin N, {u : Fin 3 → ℝ | ∀ i : Fin 3,
          u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)}, F (φ u)) ≤
        ∑ k : Fin 3 → Fin N, ∫⁻ u in {u : Fin 3 → ℝ | ∀ i : Fin 3,
          u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)}, F (φ u) :=
      (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    have h3 : (∑ k : Fin 3 → Fin N, ∫⁻ u in {u : Fin 3 → ℝ | ∀ i : Fin 3,
          u i ∈ Icc (-R + (k i : ℝ) * τ⁻¹) (-R + ((k i : ℝ) + 1) * τ⁻¹)}, F (φ u)) =
        ∑ k : Fin 3 → Fin N, ∫⁻ u in Q k, F (φ u) :=
      Finset.sum_congr rfl fun k _ => setLIntegral_congr (hQ_ae k)
    exact (h1.trans h2).trans_eq h3
  calc (∫⁻ u in e3 ⁻¹' Metric.closedBall (0 : Vec3) R, F (φ u))
      ≤ ∑ k : Fin 3 → Fin N, ∫⁻ u in Q k, F (φ u) := hunion
    _ = ∑ _k : Fin 3 → Fin N, ENNReal.ofReal (τ⁻¹ ^ 3) * ∫⁻ x : Torus3, F x :=
        Finset.sum_congr rfl fun k _ => hcube k
    _ = ((Fintype.card (Fin 3 → Fin N) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (τ⁻¹ ^ 3) * ∫⁻ x : Torus3, F x) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N : ℝ) * τ⁻¹) ^ 3) * ∫⁻ x : Torus3, F x := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_assoc,
          Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg N),
          ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) 3), ← mul_pow]
    _ ≤ ENNReal.ofReal ((2 * R + 3 / τ) ^ 3) * ∫⁻ x : Torus3, F x := by
        gcongr
        have hN_le : (N : ℝ) ≤ 2 * R * τ + 2 := by
          unfold N; push_cast
          have h1 : (Nat.ceil (2 * R * τ) : ℝ) < 2 * R * τ + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith
        have hmul : (N : ℝ) * τ⁻¹ ≤ 2 * R + 3 / τ := by
          have h1 := mul_le_mul_of_nonneg_right hN_le (inv_nonneg.mpr hτ.le)
          have h2 : (2 * R * τ + 2) * τ⁻¹ = 2 * R + 2 / τ := by field_simp [hτ.ne']
          have h3 : 2 / τ ≤ 3 / τ := div_le_div_of_nonneg_right (by norm_num) hτ.le
          linarith
        exact hmul


/-! ### Iterated Duhamel estimate, in lower integrals -/

/-- Convolution of two decaying exponentials. -/
private lemma lin_exp_conv {c lam t : ℝ} (hc : 0 < c) (hlc : lam ≤ c / 2) (ht : 0 ≤ t) :
    (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
      ENNReal.ofReal (Real.exp (-lam * s))) ≤
      ENNReal.ofReal (2 / c) * ENNReal.ofReal (Real.exp (-lam * t)) := by
  let a : ℝ := c - lam
  have ha : c / 2 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have heq (s : ℝ) : ENNReal.ofReal (Real.exp (-c * (t - s))) * ENNReal.ofReal (Real.exp (-lam * s)) =
      ENNReal.ofReal ((a⁻¹ * Real.exp (-c * t)) * (a * Real.exp (a * s))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    have h1 : (a⁻¹ * Real.exp (-c * t)) * (a * Real.exp (a * s)) =
        (a⁻¹ * a) * (Real.exp (-c * t) * Real.exp (a * s)) := by ring
    rw [h1, inv_mul_cancel₀ ha0.ne', one_mul, ← Real.exp_add]
    congr 1
    unfold a
    ring
  simp_rw [heq]
  have hcont : Continuous (fun s : ℝ => (a⁻¹ * Real.exp (-c * t)) * (a * Real.exp (a * s))) := by fun_prop
  have hint : IntegrableOn (fun s : ℝ => (a⁻¹ * Real.exp (-c * t)) * (a * Real.exp (a * s)))
      (Ioc (0 : ℝ) t) volume := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s => by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ht, near_exp_integral]
  have h2 : Real.exp (-c * t) * Real.exp (a * t) = Real.exp (-lam * t) := by
    rw [← Real.exp_add]; congr 1; unfold a; ring
  have h3 : a⁻¹ ≤ 2 / c := by
    rw [inv_le_comm₀ ha0 (by positivity), inv_div]; exact ha
  have h4 : 0 < Real.exp (-c * t) := Real.exp_pos _
  calc a⁻¹ * Real.exp (-c * t) * (Real.exp (a * t) - 1)
      = a⁻¹ * (Real.exp (-c * t) * Real.exp (a * t) - Real.exp (-c * t)) := by ring
    _ ≤ a⁻¹ * Real.exp (-lam * t) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 / c * Real.exp (-lam * t) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

private lemma lin_char_joint_meas {E : ℝ → NearPhase → ℝ≥0∞} (hE : Measurable (Function.uncurry E))
    (s : ℝ) (y : Torus3) :
    Measurable (fun p : (ℝ × Vec3) × Vec3 => E p.1.1 ((shift3D (p.1.1 - s) (y, p.1.2)).1, p.2)) := by
  have h1 : Measurable (fun p : (ℝ × Vec3) × Vec3 => (shift3D (p.1.1 - s) (y, p.1.2)).1) :=
    measurable_fst.comp (near_shift3D_meas.comp
      ((measurable_fst.fst.sub measurable_const).prodMk (measurable_const.prodMk measurable_fst.snd)))
  exact hE.comp (measurable_fst.fst.prodMk (h1.prodMk measurable_snd))

set_option maxHeartbeats 1600000 in
/-- The averaged second iterate: velocities transport the source over the torus. -/
private lemma lin_vidav_inner
    {E : ℝ → NearPhase → ℝ≥0∞} (hEm : Measurable (Function.uncurry E))
    {c lam T R δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hlc : lam ≤ c / 2) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A J b Cm : ℝ≥0∞}
    (hmass : ∀ r ∈ Icc (0 : ℝ) T, (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
      Cm * A * ENNReal.ofReal (Real.exp (-lam * r)))
    (hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, E s z ≤ J * ENNReal.ofReal (Real.exp (-lam * s)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (y : Torus3) :
    (∫⁻ w in Metric.closedBall (0 : Vec3) R, b * ∫⁻ r in Ioc (0 : ℝ) s,
        ENNReal.ofReal (Real.exp (-c * (s - r))) *
          (b * ∫⁻ w' in Metric.closedBall (0 : Vec3) R, E r ((shift3D (r - s) (y, w)).1, w'))) ≤
      (J * (b * b * volume (Metric.closedBall (0 : Vec3) R) * volume (Metric.closedBall (0 : Vec3) R) *
          ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) +
        A * (b * b * ENNReal.ofReal ((2 * R + 3 / δ) ^ 3) * Cm * ENNReal.ofReal (2 / c))) *
        ENNReal.ofReal (Real.exp (-lam * s)) := by
  let Bl := Metric.closedBall (0 : Vec3) R
  let V := volume Bl
  let Q := ENNReal.ofReal ((2 * R + 3 / δ) ^ 3)
  let e : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-lam * r))
  let ec : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-c * (s - r)))
  let Θ : ℝ → Torus3 → ℝ≥0∞ := fun r x => ∫⁻ w' in Bl, E r (x, w')
  have hecm : Measurable ec := by unfold ec; fun_prop
  have hem : Measurable e := by unfold e; fun_prop
  have hΘm : Measurable (fun p : ℝ × Vec3 => Θ p.1 (shift3D (p.1 - s) (y, p.2)).1) :=
    (lin_char_joint_meas hEm s y).lintegral_prod_right'
  have hΘs (r : ℝ) : Measurable (Θ r) := by
    have h1 : Measurable (fun p : Torus3 × Vec3 => E r (p.1, p.2)) :=
      hEm.comp (measurable_const.prodMk measurable_id)
    exact h1.lintegral_prod_right'
  have hswap : (∫⁻ w in Bl, b * ∫⁻ r in Ioc (0 : ℝ) s,
        ec r * (b * Θ r (shift3D (r - s) (y, w)).1)) =
      ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * b * ∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1) := by
    have hjm : Measurable (fun p : Vec3 × ℝ => b * (ec p.2 * (b * Θ p.2 (shift3D (p.2 - s) (y, p.1)).1))) :=
      ((hecm.comp measurable_snd).mul ((hΘm.comp measurable_swap).const_mul b)).const_mul b
    have h1 (w : Vec3) : b * ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * Θ r (shift3D (r - s) (y, w)).1) =
        ∫⁻ r in Ioc (0 : ℝ) s, b * (ec r * (b * Θ r (shift3D (r - s) (y, w)).1)) := by
      refine (lintegral_const_mul b ?_).symm
      exact hecm.mul ((hΘm.comp (measurable_id.prodMk measurable_const)).const_mul b)
    simp_rw [h1]
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    refine lintegral_congr fun r => ?_
    have h2 : Measurable (fun w : Vec3 => Θ r (shift3D (r - s) (y, w)).1) :=
      hΘm.comp (measurable_const.prodMk measurable_id)
    have h3 (w : Vec3) : b * (ec r * (b * Θ r (shift3D (r - s) (y, w)).1)) =
        (ec r * (b * b)) * Θ r (shift3D (r - s) (y, w)).1 := by ring
    simp_rw [h3]
    rw [lintegral_const_mul _ h2]
    ring
  have hinner (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
      (∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1) ≤
        (Ioc (s - δ) s).indicator (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r +
          Q * (Cm * A * e r) := by
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans hs.2⟩
    by_cases hd : s - δ < r
    · rw [Set.indicator_of_mem (show r ∈ Ioc (s - δ) s from ⟨hd, hr.2⟩)]
      refine le_add_right ?_
      have h1 (x : Torus3) : Θ r x ≤ V * (J * e r) := by
        calc Θ r x ≤ ∫⁻ _ in Bl, J * e r := lintegral_mono fun w => hJ r hrT (x, w)
          _ = V * (J * e r) := by rw [setLIntegral_const, mul_comm]
      have h2 : e r ≤ ENNReal.ofReal (Real.exp lam) * e s := by
        unfold e
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith
      calc (∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1)
          ≤ ∫⁻ _ in Bl, V * (J * e r) := lintegral_mono fun w => h1 _
        _ = V * V * J * e r := by rw [setLIntegral_const]; ring
        _ ≤ V * V * J * (ENNReal.ofReal (Real.exp lam) * e s) := by gcongr
    · push Not at hd
      refine le_add_left ?_
      have hτ : 0 < s - r := by linarith
      have h1 := lin_torus_cover_bound hτ hR y (Θ r) (hΘs r)
      have h2 (w : Vec3) : (fun i => y i + ((-(s - r) * w i : ℝ) : Torus1)) = (shift3D (r - s) (y, w)).1 := by
        rw [neg_sub]; rfl
      simp_rw [h2] at h1
      refine h1.trans ?_
      have h3 : ENNReal.ofReal ((2 * R + 3 / (s - r)) ^ 3) ≤ Q := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 3)
        have h4 : 3 / (s - r) ≤ 3 / δ := div_le_div_of_nonneg_left (by norm_num) hδ (by linarith)
        linarith
      exact mul_le_mul' h3 (hmass r hrT)
  have hbound (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
      ec r * (b * b * ∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1) ≤
        (Ioc (s - δ) s).indicator (fun _ => b * b * (V * V * J * (ENNReal.ofReal (Real.exp lam) * e s))) r +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by
    have h1 : ec r ≤ 1 := by
      unfold ec
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
      nlinarith [hr.2]
    have h2 := hinner r hr
    calc ec r * (b * b * ∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1)
        ≤ ec r * (b * b * ((Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r + Q * (Cm * A * e r))) := by gcongr
      _ = ec r * (b * b * (Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r) +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by ring
      _ ≤ 1 * (b * b * (Ioc (s - δ) s).indicator
            (fun _ => V * V * J * (ENNReal.ofReal (Real.exp lam) * e s)) r) +
          (b * b * Q * (Cm * A)) * (ec r * e r) := by gcongr
      _ = _ := by
          rw [one_mul]
          congr 1
          by_cases hm : r ∈ Ioc (s - δ) s
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  change (∫⁻ w in Bl, b * ∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * Θ r (shift3D (r - s) (y, w)).1)) ≤
    (J * (b * b * V * V * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) +
      A * (b * b * Q * Cm * ENNReal.ofReal (2 / c))) * e s
  rw [hswap]
  let X : ℝ≥0∞ := b * b * (V * V * J * (ENNReal.ofReal (Real.exp lam) * e s))
  calc (∫⁻ r in Ioc (0 : ℝ) s, ec r * (b * b * ∫⁻ w in Bl, Θ r (shift3D (r - s) (y, w)).1))
      ≤ ∫⁻ r in Ioc (0 : ℝ) s, ((Ioc (s - δ) s).indicator (fun _ => X) r +
          (b * b * Q * (Cm * A)) * (ec r * e r)) :=
        setLIntegral_mono' measurableSet_Ioc hbound
    _ = (∫⁻ r in Ioc (0 : ℝ) s, (Ioc (s - δ) s).indicator (fun _ => X) r) +
          (b * b * Q * (Cm * A)) * ∫⁻ r in Ioc (0 : ℝ) s, ec r * e r := by
        have hm : Measurable (fun r : ℝ => ec r * e r) := hecm.mul hem
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_const_mul _ hm]
    _ ≤ X * ENNReal.ofReal δ + (b * b * Q * (Cm * A)) * (ENNReal.ofReal (2 / c) * e s) := by
        gcongr
        · calc (∫⁻ r in Ioc (0 : ℝ) s, (Ioc (s - δ) s).indicator (fun _ => X) r)
              ≤ ∫⁻ r, (Ioc (s - δ) s).indicator (fun _ => X) r := setLIntegral_le_lintegral _ _
            _ = X * ENNReal.ofReal δ := by
                rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
                  sub_sub_cancel]
        · exact lin_exp_conv hc hlc hs.1
    _ = _ := by unfold X; ring

set_option maxHeartbeats 1600000 in
/-- One step of the iterated Duhamel estimate: an a priori constant `J` improves to
`A C₀ + J κ` with `κ` as small as the cutoffs allow. -/
private lemma lin_vidav_core
    {E : ℝ → NearPhase → ℝ≥0∞} (hEm : Measurable (Function.uncurry E))
    {ρN ρR : Vec3 → Vec3 → ℝ≥0∞} (hNm : Measurable (Function.uncurry ρN))
    (hRm : Measurable (Function.uncurry ρR))
    {c lam T R δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hlc : lam ≤ c / 2) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A J ε C1 b Cm : ℝ≥0∞}
    (hC1 : ∀ v, (∫⁻ w, ρN v w) ≤ C1) (hε : ∀ v, (∫⁻ w, ρR v w) ≤ ε)
    (hbd : ∀ v w, ρN v w ≤ (Metric.closedBall (0 : Vec3) R).indicator (fun _ => b) w)
    (hDuh : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : NearPhase,
      E t z ≤ A * ENNReal.ofReal (Real.exp (-c * t)) +
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
          ∫⁻ w, (ρN z.2 w + ρR z.2 w) * E s ((shift3D (s - t) z).1, w))
    (hmass : ∀ r ∈ Icc (0 : ℝ) T, (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
      Cm * A * ENNReal.ofReal (Real.exp (-lam * r)))
    (hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, E s z ≤ J * ENNReal.ofReal (Real.exp (-lam * s))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, E t z ≤
      (A * (1 + ENNReal.ofReal (2 / c) * (C1 +
          b * b * ENNReal.ofReal ((2 * R + 3 / δ) ^ 3) * Cm * ENNReal.ofReal (2 / c))) +
        J * (ENNReal.ofReal (2 / c) * (ε + C1 * ε * ENNReal.ofReal (2 / c) +
          b * b * volume (Metric.closedBall (0 : Vec3) R) * volume (Metric.closedBall (0 : Vec3) R) *
            ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)))) *
        ENNReal.ofReal (Real.exp (-lam * t)) := by
  let Bl := Metric.closedBall (0 : Vec3) R
  let D := ENNReal.ofReal (2 / c)
  let e : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-lam * r))
  let KJ := b * b * volume Bl * volume Bl * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)
  let KA := b * b * ENNReal.ofReal ((2 * R + 3 / δ) ^ 3) * Cm * D
  have hem : Measurable e := by unfold e; fun_prop
  have hecm (t : ℝ) : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-c * (t - s)))) := by fun_prop
  have hce (t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal (Real.exp (-c * t)) ≤ e t :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hNs (v : Vec3) : Measurable (ρN v) := hNm.comp (measurable_const.prodMk measurable_id)
  have hRs (v : Vec3) : Measurable (ρR v) := hRm.comp (measurable_const.prodMk measurable_id)
  have hEs (s : ℝ) (x : Torus3) : Measurable (fun w => E s (x, w)) :=
    hEm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  -- the small kernel
  have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (v : Vec3) (x : Torus3) :
      (∫⁻ w, (ρN v w + ρR v w) * E s (x, w)) ≤ (∫⁻ w, ρN v w * E s (x, w)) + ε * J * e s := by
    simp_rw [add_mul]
    have hm : Measurable (fun w => ρN v w * E s (x, w)) := (hNs v).mul (hEs s x)
    rw [lintegral_add_left hm]
    gcongr
    calc (∫⁻ w, ρR v w * E s (x, w)) ≤ ∫⁻ w, ρR v w * (J * e s) :=
          lintegral_mono fun w => by dsimp only; gcongr; exact hJ s hs (x, w)
      _ = (∫⁻ w, ρR v w) * (J * e s) := lintegral_mul_const _ (hRs v)
      _ ≤ ε * (J * e s) := by gcongr; exact hε v
      _ = ε * J * e s := by ring
  -- the bounded kernel, estimated after a second use of Duhamel's formula
  have hmain (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (v : Vec3) (y : Torus3) :
      (∫⁻ w, ρN v w * E s (y, w)) ≤ (C1 * (A + ε * J * D) + (J * KJ + A * KA)) * e s := by
    let Z : Vec3 → ℝ≥0∞ := fun w => ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (Real.exp (-c * (s - r))) *
      (b * ∫⁻ w' in Bl, E r ((shift3D (r - s) (y, w)).1, w'))
    have hZm : Measurable Z := by
      have h1 : Measurable (fun p : ℝ × Vec3 => ∫⁻ w' in Bl, E p.1 ((shift3D (p.1 - s) (y, p.2)).1, w')) :=
        (lin_char_joint_meas hEm s y).lintegral_prod_right'
      have h2 : Measurable (fun p : Vec3 × ℝ => ENNReal.ofReal (Real.exp (-c * (s - p.2))) *
          (b * ∫⁻ w' in Bl, E p.2 ((shift3D (p.2 - s) (y, p.1)).1, w'))) :=
        ((hecm s).comp measurable_snd).mul ((h1.comp measurable_swap).const_mul b)
      exact h2.lintegral_prod_right'
    have hE (w : Vec3) : E s (y, w) ≤ (A + ε * J * D) * e s + Z w := by
      have h1 := hDuh s hs (y, w)
      have h2 (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
          ENNReal.ofReal (Real.exp (-c * (s - r))) *
            (∫⁻ w', (ρN w w' + ρR w w') * E r ((shift3D (r - s) (y, w)).1, w')) ≤
          (ε * J) * (ENNReal.ofReal (Real.exp (-c * (s - r))) * e r) +
            ENNReal.ofReal (Real.exp (-c * (s - r))) *
              (b * ∫⁻ w' in Bl, E r ((shift3D (r - s) (y, w)).1, w')) := by
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans hs.2⟩
        have h3 := hsmall r hrT w (shift3D (r - s) (y, w)).1
        have h4 : (∫⁻ w', ρN w w' * E r ((shift3D (r - s) (y, w)).1, w')) ≤
            b * ∫⁻ w' in Bl, E r ((shift3D (r - s) (y, w)).1, w') := by
          rw [← lintegral_const_mul _ (hEs r _), ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun w' => ?_
          have h5 := hbd w w'
          by_cases hw' : w' ∈ Bl
          · rw [Set.indicator_of_mem hw'] at h5 ⊢
            gcongr
          · rw [Set.indicator_of_notMem hw'] at h5 ⊢
            rw [le_antisymm h5 bot_le, zero_mul]
        calc _ ≤ ENNReal.ofReal (Real.exp (-c * (s - r))) *
              ((b * ∫⁻ w' in Bl, E r ((shift3D (r - s) (y, w)).1, w')) + ε * J * e r) := by
              gcongr; exact h3.trans (by gcongr)
          _ = _ := by ring
      have h6 : (∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (Real.exp (-c * (s - r))) *
            (∫⁻ w', (ρN w w' + ρR w w') * E r ((shift3D (r - s) (y, w)).1, w'))) ≤
          (ε * J) * (D * e s) + Z w := by
        refine (setLIntegral_mono' measurableSet_Ioc h2).trans ?_
        have hm : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-c * (s - r))) * e r) :=
          (hecm s).mul hem
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
        gcongr
        exact lin_exp_conv hc hlc hs.1
      calc E s (y, w) ≤ A * ENNReal.ofReal (Real.exp (-c * s)) + ((ε * J) * (D * e s) + Z w) :=
            h1.trans (by gcongr)
        _ ≤ A * e s + ((ε * J) * (D * e s) + Z w) := by gcongr; exact hce s hs.1
        _ = _ := by ring
    calc (∫⁻ w, ρN v w * E s (y, w))
        ≤ ∫⁻ w, (ρN v w * ((A + ε * J * D) * e s) + ρN v w * Z w) :=
          lintegral_mono fun w => by
            dsimp only
            rw [← mul_add]
            gcongr
            exact hE w
      _ = (∫⁻ w, ρN v w) * ((A + ε * J * D) * e s) + ∫⁻ w, ρN v w * Z w := by
          rw [lintegral_add_left ((hNs v).mul_const _), lintegral_mul_const _ (hNs v)]
      _ ≤ C1 * ((A + ε * J * D) * e s) + (J * KJ + A * KA) * e s := by
          gcongr
          · exact hC1 v
          · calc (∫⁻ w, ρN v w * Z w) ≤ ∫⁻ w in Bl, b * Z w := by
                  rw [← lintegral_indicator measurableSet_closedBall]
                  refine lintegral_mono fun w => ?_
                  have h5 := hbd v w
                  by_cases hw : w ∈ Bl
                  · rw [Set.indicator_of_mem hw] at h5 ⊢
                    gcongr
                  · rw [Set.indicator_of_notMem hw] at h5 ⊢
                    rw [le_antisymm h5 bot_le, zero_mul]
              _ ≤ _ := lin_vidav_inner hEm hc hlam hlc hR hδ hδ1 hmass hJ hs y
      _ = _ := by ring
  intro t ht z
  let K0 := C1 * (A + ε * J * D) + (J * KJ + A * KA) + ε * J
  have h1 : (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
      ∫⁻ w, (ρN z.2 w + ρR z.2 w) * E s ((shift3D (s - t) z).1, w)) ≤ K0 * (D * e t) := by
    calc _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, K0 * (ENNReal.ofReal (Real.exp (-c * (t - s))) * e s) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
          have h2 := (hsmall s hsT z.2 (shift3D (s - t) z).1).trans
            (add_le_add_left (hmain s hsT z.2 (shift3D (s - t) z).1) _)
          calc _ ≤ ENNReal.ofReal (Real.exp (-c * (t - s))) *
                ((C1 * (A + ε * J * D) + (J * KJ + A * KA)) * e s + ε * J * e s) := by gcongr
            _ = _ := by unfold K0; ring
      _ = K0 * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) * e s :=
          lintegral_const_mul _ ((hecm t).mul hem)
      _ ≤ K0 * (D * e t) := by gcongr; exact lin_exp_conv hc hlc ht.1
  calc E t z ≤ A * ENNReal.ofReal (Real.exp (-c * t)) + K0 * (D * e t) := (hDuh t ht z).trans (by gcongr)
    _ ≤ A * e t + K0 * (D * e t) := by gcongr; exact hce t ht.1
    _ = (A * (1 + D * (C1 + KA)) + J * (D * (ε + C1 * ε * D + KJ))) * e t := by unfold K0; ring

/-- The weighted kernel `(⟨v⟩² / ⟨w⟩²) |k(v, w)|` as an extended nonnegative number. -/
private noncomputable def linRowENN (k : Vec3 → Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal ((ang v ^ 2 / ang w ^ 2) * |k v w|)

private lemma linRowENN_meas {k : Vec3 → Vec3 → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (linRowENN k)) := by
  have h1 : Measurable (fun p : Vec3 × Vec3 => (ang p.1 ^ 2 / ang p.2 ^ 2) * |k p.1 p.2|) :=
    (((measurable_ang.comp measurable_fst).pow_const 2).div
      ((measurable_ang.comp measurable_snd).pow_const 2)).mul (continuous_abs.measurable.comp hk)
  exact ENNReal.measurable_ofReal.comp h1

private lemma lin_row_lintegral_le {k : Vec3 → Vec3 → ℝ} {v : Vec3} {C : ℝ}
    (hi : Integrable (fun w => (ang v ^ 2 / ang w ^ 2) * |k v w|))
    (hC : (∫ w, (ang v ^ 2 / ang w ^ 2) * |k v w|) ≤ C) :
    (∫⁻ w, linRowENN k v w) ≤ ENNReal.ofReal C := by
  unfold linRowENN
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => by positivity)]
  exact ENNReal.ofReal_le_ofReal hC

/-- Cutoff kernels: a bounded part with compact support and a remainder with small rows. -/
private lemma lin_row_cutoffs (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ N : ℕ, 0 < N → ∃ (kN kR : Vec3 → Vec3 → ℝ) (R b : ℝ),
      0 ≤ R ∧ 0 ≤ b ∧ Measurable (Function.uncurry kN) ∧ Measurable (Function.uncurry kR) ∧
      (∀ v w, |gradKernel m0 temp u v w| ≤ |kN v w| + |kR v w|) ∧
      (∀ v, (∫⁻ w, linRowENN kN v w) ≤ ENNReal.ofReal (Ck + 1)) ∧
      (∀ v, (∫⁻ w, linRowENN kR v w) ≤ ENNReal.ofReal (N : ℝ)⁻¹) ∧
      (∀ v w, linRowENN kN v w ≤
        (Metric.closedBall (0 : Vec3) R).indicator (fun _ => ENNReal.ofReal b) w) := by
  let k := gradKernel m0 temp u
  have hkm : Measurable (Function.uncurry k) := gradKernel_measurable m0 temp u
  obtain ⟨Ck, hCk, hrow, hcut⟩ := grad_cutoffs k hkm (grad_row_estimate m0 temp u hm0 htemp)
  obtain ⟨Cr, _, hrow0⟩ := grad_row_estimate m0 temp u hm0 htemp
  refine ⟨Ck, hCk, fun N hN => ?_⟩
  obtain ⟨kN, hkNm, ⟨B0, R0, hkN⟩, herr⟩ := hcut N hN
  let B := max B0 0
  let R := max R0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hR : 0 ≤ R := le_max_right _ _
  have hkNB (v w : Vec3) : |kN v w| ≤ B := (hkN v w).1.trans (le_max_left _ _)
  have hkN0 (v w : Vec3) (h : R < ‖v‖ ∨ R < ‖w‖) : kN v w = 0 :=
    (hkN v w).2 (h.imp (lt_of_le_of_lt (le_max_left _ _)) (lt_of_le_of_lt (le_max_left _ _)))
  let kR : Vec3 → Vec3 → ℝ := fun v w => k v w - kN v w
  have hkRm : Measurable (Function.uncurry kR) := hkm.sub hkNm
  let b := (1 + R ^ 2) * B
  have hb : 0 ≤ b := by unfold b; positivity
  have hwm {k' : Vec3 → Vec3 → ℝ} (hk' : Measurable (Function.uncurry k')) (v : Vec3) :
      Measurable (fun w => (ang v ^ 2 / ang w ^ 2) * |k' v w|) :=
    (measurable_const.div (measurable_ang.pow_const 2)).mul
      (continuous_abs.measurable.comp (hk'.comp (measurable_const.prodMk measurable_id)))
  have hptN (v w : Vec3) : (ang v ^ 2 / ang w ^ 2) * |kN v w| ≤
      (Metric.closedBall (0 : Vec3) R).indicator (fun _ => b) w := by
    by_cases h : R < ‖v‖ ∨ R < ‖w‖
    · rw [hkN0 v w h, abs_zero, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => hb) _
    · push Not at h
      rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact h.2)]
      have h1 : ang v ^ 2 ≤ 1 + R ^ 2 := by
        rw [ang_sq]; have := pow_le_pow_left₀ (norm_nonneg v) h.1 2; linarith
      have h2 : 1 ≤ ang w ^ 2 := one_le_pow₀ (one_le_ang w)
      have h3 : ang v ^ 2 / ang w ^ 2 ≤ 1 + R ^ 2 := (div_le_self (sq_nonneg _) h2).trans h1
      exact mul_le_mul h3 (hkNB v w) (abs_nonneg _) (by positivity)
  have hiN (v : Vec3) : Integrable (fun w => (ang v ^ 2 / ang w ^ 2) * |kN v w|) := by
    have h1 : Integrable ((Metric.closedBall (0 : Vec3) R).indicator (fun _ => b)) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine h1.mono' (hwm hkNm v).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hptN v w
  have hik (v : Vec3) : Integrable (fun w => (ang v ^ 2 / ang w ^ 2) * |k v w|) := by
    refine (hrow0 v).1.mono' (hwm hkm v).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact grad_weight_domination k v w
  have hiR (v : Vec3) : Integrable (fun w => (ang v ^ 2 / ang w ^ 2) * |kR v w|) := by
    refine ((hik v).add (hiN v)).mono' (hwm hkRm v).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ (ang v ^ 2 / ang w ^ 2) * |k v w| + (ang v ^ 2 / ang w ^ 2) * |kN v w|
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  refine ⟨kN, kR, R, b, hR, hb, hkNm, hkRm, fun v w => ?_, fun v => ?_, fun v => ?_, fun v w => ?_⟩
  · have h1 := abs_add_le (kN v w) (kR v w)
    have h2 : kN v w + kR v w = k v w := by unfold kR; ring
    rwa [h2] at h1
  · refine lin_row_lintegral_le (hiN v) ?_
    calc (∫ w, (ang v ^ 2 / ang w ^ 2) * |kN v w|)
        ≤ ∫ w, ((ang v ^ 2 / ang w ^ 2) * |k v w| + (ang v ^ 2 / ang w ^ 2) * |kR v w|) := by
          refine integral_mono (hiN v) ((hik v).add (hiR v)) fun w => ?_
          dsimp only
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := abs_sub (k v w) (kR v w)
          have h2 : k v w - kR v w = kN v w := by unfold kR; ring
          rwa [h2] at h1
      _ = (∫ w, (ang v ^ 2 / ang w ^ 2) * |k v w|) + ∫ w, (ang v ^ 2 / ang w ^ 2) * |kR v w| :=
          integral_add (hik v) (hiR v)
      _ ≤ Ck + 1 := add_le_add (hrow v) ((herr v).trans hN1)
  · exact lin_row_lintegral_le (hiR v) (herr v)
  · have h1 := ENNReal.ofReal_le_ofReal (hptN v w)
    refine h1.trans_eq ?_
    by_cases hw : w ∈ Metric.closedBall (0 : Vec3) R
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, ENNReal.ofReal_zero]

/-- The operator `K` in the weighted norm is dominated by its weighted kernel. -/
private lemma lin_K_row_bound
    (hZ5 : ZhuCarlemanZ5) {m0 temp A : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : LinXBound (maxwellian m0 u temp) A g) (v : Vec3) :
    ENNReal.ofReal (linXWeight (maxwellian m0 u temp) v * |linOpK (maxwellian m0 u temp) g v|) ≤
      ∫⁻ w, linRowENN (gradKernel m0 temp u) v w *
        ENNReal.ofReal (linXWeight (maxwellian m0 u temp) w * |g w|) := by
  let M := maxwellian m0 u temp
  let k := gradKernel m0 temp u
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hr (v : Vec3) : 0 < Real.sqrt (M v) := Real.sqrt_pos.mpr (hMp v)
  rw [lin_K_eq_kernel hZ5 hm0 htemp hA hg v]
  have h1 : linXWeight M v * |Real.sqrt (M v) * ∫ w, k v w * (g w / Real.sqrt (M w))| =
      ang v ^ 2 * |∫ w, k v w * (g w / Real.sqrt (M w))| := by
    unfold linXWeight
    rw [abs_mul, abs_of_pos (hr v)]
    have := (hr v).ne'
    field_simp
  change ENNReal.ofReal (linXWeight M v * |Real.sqrt (M v) * ∫ w, k v w * (g w / Real.sqrt (M w))|) ≤ _
  rw [h1, ENNReal.ofReal_mul (sq_nonneg _)]
  have h2 : ENNReal.ofReal |∫ w, k v w * (g w / Real.sqrt (M w))| ≤
      ∫⁻ w, ENNReal.ofReal |k v w * (g w / Real.sqrt (M w))| := by
    have h3 := enorm_integral_le_lintegral_enorm (μ := (volume : Measure Vec3))
      (fun w => k v w * (g w / Real.sqrt (M w)))
    simpa only [Real.enorm_eq_ofReal_abs] using h3
  calc ENNReal.ofReal (ang v ^ 2) * ENNReal.ofReal |∫ w, k v w * (g w / Real.sqrt (M w))|
      ≤ ENNReal.ofReal (ang v ^ 2) * ∫⁻ w, ENNReal.ofReal |k v w * (g w / Real.sqrt (M w))| := by gcongr
    _ = ∫⁻ w, ENNReal.ofReal (ang v ^ 2) * ENNReal.ofReal |k v w * (g w / Real.sqrt (M w))| :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := by
        refine lintegral_congr fun w => ?_
        unfold linRowENN linXWeight
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [abs_mul, abs_div, abs_of_pos (hr w)]
        have h4 := (hr w).ne'
        have h5 := (ang_pos w).ne'
        change ang v ^ 2 * (|k v w| * (|g w| / Real.sqrt (M w))) =
          ang v ^ 2 / ang w ^ 2 * |k v w| * (ang w ^ 2 / Real.sqrt (M w) * |g w|)
        field_simp

/-- Duhamel's formula as an inequality between lower integrals. -/
private lemma lin_duh_lintegral {ν c a W t A : ℝ} (hν : c ≤ ν) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (ha : W * |a| ≤ A) (P : ℝ → ℝ) :
    ENNReal.ofReal (W * |nearDuh ν a P t|) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-c * t)) +
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-c * (t - s))) *
          ENNReal.ofReal (W * |P s|) := by
  have hA : 0 ≤ A := (mul_nonneg hW (abs_nonneg _)).trans ha
  have hexp (r : ℝ) (hr : 0 ≤ r) : Real.exp (-ν * r) ≤ Real.exp (-c * r) :=
    Real.exp_le_exp.mpr (by nlinarith)
  let I := ∫ s in Ioc (0 : ℝ) t, nearAccum ν P s
  have h1 : W * |nearDuh ν a P t| ≤ A * Real.exp (-c * t) + W * Real.exp (-ν * t) * |I| := by
    unfold nearDuh
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : |a + I| ≤ |a| + |I| := abs_add_le _ _
    calc W * (Real.exp (-ν * t) * |a + I|)
        ≤ W * (Real.exp (-ν * t) * (|a| + |I|)) := by gcongr
      _ = (W * |a|) * Real.exp (-ν * t) + W * Real.exp (-ν * t) * |I| := by ring
      _ ≤ A * Real.exp (-c * t) + W * Real.exp (-ν * t) * |I| :=
          add_le_add (mul_le_mul ha (hexp t ht) (Real.exp_pos _).le hA) le_rfl
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hA (Real.exp_pos _).le) (by positivity), ENNReal.ofReal_mul hA]
  gcongr
  rw [ENNReal.ofReal_mul (by positivity)]
  have h3 : ENNReal.ofReal |I| ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal |nearAccum ν P s| := by
    have h4 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (0 : ℝ) t)) (nearAccum ν P)
    simpa only [Real.enorm_eq_ofReal_abs] using h4
  calc ENNReal.ofReal (W * Real.exp (-ν * t)) * ENNReal.ofReal |I|
      ≤ ENNReal.ofReal (W * Real.exp (-ν * t)) * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal |nearAccum ν P s| := by
        gcongr
    _ = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (W * Real.exp (-ν * t)) * ENNReal.ofReal |nearAccum ν P s| :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold nearAccum
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h5 : Real.exp (-ν * t) * Real.exp (ν * s) = Real.exp (-ν * (t - s)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc W * Real.exp (-ν * t) * (Real.exp (ν * s) * |P s|)
            = (Real.exp (-ν * t) * Real.exp (ν * s)) * (W * |P s|) := by ring
          _ ≤ Real.exp (-c * (t - s)) * (W * |P s|) := by
              rw [h5]
              exact mul_le_mul_of_nonneg_right (hexp (t - s) (by linarith [hs.2]))
                (mul_nonneg hW (abs_nonneg _))

/-- Slices of the weighted space are square integrable against `1/M`. -/
private lemma lin_phase_sq
    {m0 temp A : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    {g : NearPhase → ℝ} (hgm : Measurable g)
    (hgb : ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g z| ≤ A) :
    Integrable (fun z : NearPhase => g z ^ 2 / maxwellian m0 u temp z.2) ∧
      (∫ z : NearPhase, g z ^ 2 / maxwellian m0 u temp z.2) ≤ A ^ 2 * ∫ v : Vec3, nearWeight v := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  obtain ⟨hW, hWe⟩ := near_lift_integral nearWeight
    (by unfold nearWeight; fun_prop) nearWeight_integrable
  have hpt (z : NearPhase) : g z ^ 2 / M z.2 ≤ A ^ 2 * nearWeight z.2 := by
    have hb := hgb z
    change linXWeight M z.2 * |g z| ≤ A at hb
    unfold linXWeight at hb
    have hsq := pow_le_pow_left₀ (by have := (ang_pos z.2).le; positivity) hb 2
    rw [mul_pow, div_pow, Real.sq_sqrt (hMp z.2).le, sq_abs] at hsq
    have hpos : 0 < (ang z.2 ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (ang_pos z.2)) 2
    have h3 : g z ^ 2 / M z.2 ≤ A ^ 2 * ((ang z.2 ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      calc g z ^ 2 / M z.2 * (ang z.2 ^ 2) ^ 2 = (ang z.2 ^ 2) ^ 2 / M z.2 * g z ^ 2 := by ring
        _ ≤ A ^ 2 := hsq
    refine h3.trans_eq ?_
    unfold nearWeight
    rw [ang_sq]
  have hi : Integrable (fun z : NearPhase => g z ^ 2 / M z.2) := by
    refine (hW.const_mul (A ^ 2)).mono'
      ((hgm.pow_const 2).div (hMm.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp z.2).le)]
    exact hpt z
  refine ⟨hi, ?_⟩
  calc (∫ z : NearPhase, g z ^ 2 / M z.2) ≤ ∫ z : NearPhase, A ^ 2 * nearWeight z.2 :=
        integral_mono hi (hW.const_mul _) hpt
    _ = A ^ 2 * ∫ v : Vec3, nearWeight v := by rw [integral_const_mul, hWe]

/-- Mass of a weighted function on a velocity ball, from its `L²(1/M)` norm. -/
private lemma lin_mass_bound
    {m0 temp Kc R : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) (hK : 0 < Kc)
    {g : NearPhase → ℝ} (hgm : Measurable g)
    (hgi : Integrable (fun z : NearPhase => g z ^ 2 / maxwellian m0 u temp z.2))
    (hg : (∫ z : NearPhase, g z ^ 2 / maxwellian m0 u temp z.2) ≤ Kc ^ 2) :
    (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R,
        ENNReal.ofReal (linXWeight (maxwellian m0 u temp) w * |g (x, w)|)) ≤
      ENNReal.ofReal (((volume (Metric.closedBall (0 : Vec3) R)).toReal + (1 + R ^ 2) ^ 2) * Kc) := by
  let M := maxwellian m0 u temp
  let Bl := Metric.closedBall (0 : Vec3) R
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hV : volume Bl ≠ ⊤ := measure_closedBall_lt_top.ne
  let CR : ℝ := (1 + R ^ 2) ^ 2 / Kc
  have hCR : 0 ≤ CR := by unfold CR; positivity
  have hpt (x : Torus3) (w : Vec3) (hw : w ∈ Bl) :
      ENNReal.ofReal (linXWeight M w * |g (x, w)|) ≤
        ENNReal.ofReal Kc + ENNReal.ofReal (CR * (g (x, w) ^ 2 / M w)) := by
    have hr := Real.sqrt_pos.mpr (hMp w)
    rw [← ENNReal.ofReal_add hK.le (mul_nonneg hCR (div_nonneg (sq_nonneg _) (hMp w).le))]
    refine ENNReal.ofReal_le_ofReal ?_
    let a : ℝ := |g (x, w)| / Real.sqrt (M w)
    have ha : 0 ≤ a := by unfold a; positivity
    have ha2 : a ^ 2 = g (x, w) ^ 2 / M w := by
      unfold a; rw [div_pow, Real.sq_sqrt (hMp w).le, sq_abs]
    have h1 : linXWeight M w * |g (x, w)| = ang w ^ 2 * a := by
      unfold linXWeight a; ring
    have h2 : ang w ^ 2 ≤ 1 + R ^ 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [ang_sq]; have := pow_le_pow_left₀ (norm_nonneg w) hw 2; linarith
    rw [h1, ← ha2]
    have h3 : ang w ^ 2 * a ≤ (1 + R ^ 2) * a := mul_le_mul_of_nonneg_right h2 ha
    refine h3.trans ?_
    unfold CR
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hK]
    nlinarith [sq_nonneg ((1 + R ^ 2) * a - Kc), sq_nonneg ((1 + R ^ 2) * a)]
  have hGm : Measurable (fun z : NearPhase => ENNReal.ofReal (CR * (g z ^ 2 / M z.2))) :=
    ENNReal.measurable_ofReal.comp
      (((hgm.pow_const 2).div (hMm.comp measurable_snd)).const_mul CR)
  calc (∫⁻ x : Torus3, ∫⁻ w in Bl, ENNReal.ofReal (linXWeight M w * |g (x, w)|))
      ≤ ∫⁻ x : Torus3, (ENNReal.ofReal Kc * volume Bl +
          ∫⁻ w, ENNReal.ofReal (CR * (g (x, w) ^ 2 / M w))) := by
        refine lintegral_mono fun x => ?_
        calc (∫⁻ w in Bl, ENNReal.ofReal (linXWeight M w * |g (x, w)|))
            ≤ ∫⁻ w in Bl, (ENNReal.ofReal Kc + ENNReal.ofReal (CR * (g (x, w) ^ 2 / M w))) :=
              setLIntegral_mono' measurableSet_closedBall (hpt x)
          _ = ENNReal.ofReal Kc * volume Bl + ∫⁻ w in Bl, ENNReal.ofReal (CR * (g (x, w) ^ 2 / M w)) := by
              rw [lintegral_add_left measurable_const, setLIntegral_const]
          _ ≤ _ := by gcongr; exact Measure.restrict_le_self
    _ = ENNReal.ofReal Kc * volume Bl + ∫⁻ z : NearPhase, ENNReal.ofReal (CR * (g z ^ 2 / M z.2)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod _ hGm.aemeasurable]
    _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (volume Bl).toReal + ENNReal.ofReal (CR * Kc ^ 2) := by
        rw [ENNReal.ofReal_toReal hV, ← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul CR)
          (Eventually.of_forall fun z => mul_nonneg hCR (div_nonneg (sq_nonneg _) (hMp z.2).le)),
          integral_const_mul]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold CR
        field_simp
        rfl

set_option maxHeartbeats 1800000 in
/-- Vidav double-Duhamel `Y → X` exponential decay upgrade:
from exponential `Y`-decay `hY`, deduce exponential `X`-decay of `S g0 t` on zero-moment data. -/
private lemma lin_X_exp_decay
    (hZ5 : ZhuCarlemanZ5) {m0 temp Llin CY lam1 : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hLlin : 0 < Llin) (hCY : 0 < CY) (hlam1 : 0 < lam1)
    (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ)
    (hS : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g0 z| ≤ A) →
      Measurable (Function.uncurry (S g0)) ∧
      S g0 0 = g0 ∧
      (∀ t ≥ 0, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |S g0 t z| ≤ (2 * A) * Real.exp (Llin * t)) ∧
      (∀ t ≥ 0, ∀ z : NearPhase,
        S g0 t z = nearDuh (nu (maxwellian m0 u temp) z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK (maxwellian m0 u temp) (fun w => S g0 s ((shift3D (s - t) z).1, w)) z.2) t) ∧
      (∀ z : NearPhase, ∀ t ≥ 0,
        IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp)
          (fun w => S g0 s ((shift3D s z).1, w)) z.2) volume 0 t ∧
        S g0 t (shift3D t z) =
          g0 z + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp)
            (fun w => S g0 s ((shift3D s z).1, w)) z.2))
    (hY : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g0 z| ≤ A) →
      NearZeroMoments g0 →
      ∀ t ≥ 0, (∫ z : NearPhase, S g0 t z ^ 2 / maxwellian m0 u temp z.2) ≤
        (CY * Real.exp (-lam1 * t)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / maxwellian m0 u temp z.2) :
    let M := maxwellian m0 u temp
    ∃ CX lam0 : ℝ, 0 < CX ∧ 0 < lam0 ∧
      ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        NearZeroMoments g0 →
        ∀ t ≥ 0, ∀ z : NearPhase,
          linXWeight M z.2 * |S g0 t z| ≤ CX * Real.exp (-lam0 * t) * A := by
  intro M
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  obtain ⟨c, hc, hν_ang⟩ := near_nu_M_ang_lower m0 temp u hm0 htemp
  have hν (v : Vec3) : c ≤ nu M v :=
    (le_mul_of_one_le_right hc.le (one_le_ang v)).trans (hν_ang v)
  obtain ⟨Ck, hCk, hcut⟩ := lin_row_cutoffs m0 temp u hm0 htemp
  let lam : ℝ := min (c / 2) lam1
  have hlam : 0 < lam := lt_min (by positivity) hlam1
  have hlc : lam ≤ c / 2 := min_le_left _ _
  have hl1 : lam ≤ lam1 := min_le_right _ _
  -- the cutoff level
  let X1 : ℝ := 2 / c * (1 + (Ck + 1) * (2 / c))
  have hX1 : 0 < X1 := by unfold X1; positivity
  let N : ℕ := Nat.ceil (4 * X1) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNX : X1 * (N : ℝ)⁻¹ ≤ 1 / 4 := by
    have h1 : 4 * X1 ≤ (N : ℝ) := by
      unfold N; push_cast; linarith [Nat.le_ceil (4 * X1)]
    rw [mul_inv_le_iff₀ (Nat.cast_pos.mpr hN)]
    linarith
  obtain ⟨kN, kR, R, b, hR, hb, hkNm, hkRm, hsplit, hC1, hε, hbd⟩ := hcut N hN
  let Vr : ℝ := (volume (Metric.closedBall (0 : Vec3) R)).toReal
  have hVr : 0 ≤ Vr := ENNReal.toReal_nonneg
  have hV : volume (Metric.closedBall (0 : Vec3) R) = ENNReal.ofReal Vr :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  let X2 : ℝ := 2 / c * (b * b * Vr * Vr * Real.exp lam)
  have hX2 : 0 ≤ X2 := by unfold X2; positivity
  let δ : ℝ := min 1 (1 / (4 * (X2 + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδX : X2 * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (X2 + 1)) := min_le_right _ _
    calc X2 * δ ≤ X2 * (1 / (4 * (X2 + 1))) := mul_le_mul_of_nonneg_left h1 hX2
      _ = (1 / 4) * (X2 / (X2 + 1)) := by field_simp
      _ ≤ (1 / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_one (by positivity)]; linarith
      _ = 1 / 4 := mul_one _
  -- the mass constant
  let Jw : ℝ := ∫ v : Vec3, nearWeight v
  have hJw : 0 ≤ Jw := integral_nonneg fun _ => by unfold nearWeight; positivity
  let Cm : ℝ := (Vr + (1 + R ^ 2) ^ 2) * (CY * (Jw + 1))
  have hCm : 0 ≤ Cm := by unfold Cm; positivity
  let CC : ℝ := 1 + 2 / c * ((Ck + 1) + b * b * (2 * R + 3 / δ) ^ 3 * Cm * (2 / c))
  have hCC : 0 < CC := by unfold CC; positivity
  have hCC_eq : (1 + ENNReal.ofReal (2 / c) * (ENNReal.ofReal (Ck + 1) +
      ENNReal.ofReal b * ENNReal.ofReal b * ENNReal.ofReal ((2 * R + 3 / δ) ^ 3) *
        ENNReal.ofReal Cm * ENNReal.ofReal (2 / c))) = ENNReal.ofReal CC := by
    unfold CC
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hκ : ENNReal.ofReal (2 / c) * (ENNReal.ofReal (N : ℝ)⁻¹ +
      ENNReal.ofReal (Ck + 1) * ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (2 / c) +
      ENNReal.ofReal b * ENNReal.ofReal b * volume (Metric.closedBall (0 : Vec3) R) *
        volume (Metric.closedBall (0 : Vec3) R) * ENNReal.ofReal δ * ENNReal.ofReal (Real.exp lam)) ≤
      ENNReal.ofReal (1 / 2) := by
    have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
    rw [hV, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 / c * ((N : ℝ)⁻¹ + (Ck + 1) * (N : ℝ)⁻¹ * (2 / c) +
        b * b * Vr * Vr * δ * Real.exp lam) = X1 * (N : ℝ)⁻¹ + X2 * δ := by
      unfold X1 X2; ring
    rw [h1]; linarith
  refine ⟨2 * CC, lam, by positivity, hlam, fun g0 A hA hg0m hg0b hg0z t ht z => ?_⟩
  obtain ⟨hSm, _, hSb, hSd, _⟩ := hS g0 A hA hg0m hg0b
  rcases hA.eq_or_lt with hA0 | hApos
  · have h1 := hSb t ht z
    rw [← hA0] at h1 ⊢
    simpa only [mul_zero, zero_mul] using h1
  let E : ℝ → NearPhase → ℝ≥0∞ := fun s z => ENNReal.ofReal (linXWeight M z.2 * |S g0 s z|)
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hEm : Measurable (Function.uncurry E) :=
    ENNReal.measurable_ofReal.comp (((linXWeight_meas hMm).comp measurable_snd.snd).mul
      (continuous_abs.measurable.comp hSm))
  have hDuh : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : NearPhase,
      E r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-c * r)) +
        ∫⁻ s in Ioc (0 : ℝ) r, ENNReal.ofReal (Real.exp (-c * (r - s))) *
          ∫⁻ w, (linRowENN kN z.2 w + linRowENN kR z.2 w) * E s ((shift3D (s - r) z).1, w) := by
    intro r hr z
    have h1 := lin_duh_lintegral (hν z.2) (linXWeight_pos (hMp z.2)).le hr.1
      (hg0b (shift3D (-r) z)) (fun s => linOpK M (fun w => S g0 s ((shift3D (s - r) z).1, w)) z.2)
    change ENNReal.ofReal (linXWeight M z.2 * |S g0 r z|) ≤ _
    rw [hSd r hr.1 z]
    refine h1.trans (add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_))
    gcongr
    have hAs : 0 ≤ 2 * A * Real.exp (Llin * s) := by positivity
    have hsl : LinXBound M (2 * A * Real.exp (Llin * s)) (fun w => S g0 s ((shift3D (s - r) z).1, w)) :=
      ⟨hSm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hSb s hs.1.le ((shift3D (s - r) z).1, w)⟩
    refine (lin_K_row_bound hZ5 hm0 htemp hAs hsl z.2).trans (lintegral_mono fun w => ?_)
    dsimp only
    gcongr
    unfold linRowENN
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsplit z.2 w) (by positivity))
  have hmass : ∀ r ∈ Icc (0 : ℝ) t,
      (∫⁻ x : Torus3, ∫⁻ w in Metric.closedBall (0 : Vec3) R, E r (x, w)) ≤
        ENNReal.ofReal Cm * ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-lam * r)) := by
    intro r hr
    have hrm : Measurable (S g0 r) := hSm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hri, _⟩ := lin_phase_sq hm0 htemp (by positivity) hrm (hSb r hr.1)
    obtain ⟨_, h0⟩ := lin_phase_sq hm0 htemp hA hg0m hg0b
    let Kc : ℝ := CY * (Jw + 1) * A * Real.exp (-lam1 * r)
    have hKc : 0 < Kc := by unfold Kc; positivity
    have h1 := hY g0 A hA hg0m hg0b hg0z r hr.1
    have h2 : (∫ z : NearPhase, S g0 r z ^ 2 / M z.2) ≤ Kc ^ 2 := by
      refine h1.trans ?_
      calc (CY * Real.exp (-lam1 * r)) ^ 2 * ∫ z : NearPhase, g0 z ^ 2 / M z.2
          ≤ (CY * Real.exp (-lam1 * r)) ^ 2 * (A ^ 2 * Jw) := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
        _ = ((CY * Real.exp (-lam1 * r)) * A) ^ 2 * Jw := by ring
        _ ≤ ((CY * Real.exp (-lam1 * r)) * A) ^ 2 * (Jw + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = Kc ^ 2 := by unfold Kc; ring
    refine (lin_mass_bound (R := R) hm0 htemp hKc hrm hri h2).trans ?_
    rw [← ENNReal.ofReal_mul hCm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-lam1 * r) ≤ Real.exp (-lam * r) :=
      Real.exp_le_exp.mpr (by nlinarith [hr.1])
    calc (Vr + (1 + R ^ 2) ^ 2) * Kc
        = Cm * A * Real.exp (-lam1 * r) := by unfold Cm Kc; ring
      _ ≤ Cm * A * Real.exp (-lam * r) := mul_le_mul_of_nonneg_left h3 (by positivity)
  let J0 : ℝ := 2 * A * Real.exp ((Llin + lam) * t)
  have hJ0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, E s z ≤
      ENNReal.ofReal J0 * ENNReal.ofReal (Real.exp (-lam * s)) := by
    intro s hs z
    rw [← ENNReal.ofReal_mul (by unfold J0; positivity)]
    refine ENNReal.ofReal_le_ofReal ((hSb s hs.1 z).trans ?_)
    unfold J0
    rw [mul_assoc (2 * A), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs.2 (add_pos hLlin hlam).le]
  have hiter : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z, E s z ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * ENNReal.ofReal (Real.exp (-lam * s)) := by
    intro n
    induction n with
    | zero =>
      intro s hs z
      refine (hJ0 s hs z).trans ?_
      gcongr
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ n ih =>
      intro s hs z
      have hJn : 0 ≤ (1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC) := by unfold J0; positivity
      have h1 := lin_vidav_core hEm (linRowENN_meas hkNm) (linRowENN_meas hkRm) hc hlam hlc hR hδ hδ1
        hC1 hε hbd hDuh hmass ih s hs z
      rw [hCC_eq] at h1
      refine h1.trans ?_
      gcongr
      calc _ ≤ ENNReal.ofReal A * ENNReal.ofReal CC +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * ENNReal.ofReal (1 / 2) := by gcongr
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * J0 + 2 * (A * CC)) := by
            rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hJn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            rw [pow_succ]; ring
  have hreal (n : ℕ) : linXWeight M z.2 * |S g0 t z| ≤
      ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * Real.exp (-lam * t) := by
    have hJn : 0 ≤ (1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC) := by unfold J0; positivity
    have h1 := hiter n t ⟨ht, le_rfl⟩ z
    rw [← ENNReal.ofReal_mul hJn] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hJn (Real.exp_pos _).le)).mp h1
  have hlim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n * J0 + 2 * (A * CC)) * Real.exp (-lam * t)) atTop
      (𝓝 ((0 * J0 + 2 * (A * CC)) * Real.exp (-lam * t))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const J0).add_const _).mul_const _
  have h2 := ge_of_tendsto hlim (Eventually.of_forall hreal)
  calc linXWeight M z.2 * |S g0 t z| ≤ (0 * J0 + 2 * (A * CC)) * Real.exp (-lam * t) := h2
    _ = 2 * CC * Real.exp (-lam * t) * A := by ring

end BoltzmannRelaxation
