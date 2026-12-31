-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

local instance : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩

lemma weak_ae_vel {p M : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hg : weightedSupENN3D p g ≤ ENNReal.ofReal M) :
    ∀ᵐ x : Torus3 ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ xv : Torus3 × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang xv.2 ^ p * |g xv|) ≤ ENNReal.ofReal M := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
      (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))] with xv hxv
    exact le_trans hxv hg
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

lemma measurable_gain_space {g h : ℝ → Torus3 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Torus3 × Vec3 =>
      Qplus (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold Qplus
  let v_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Torus3 × Vec3) × Vec3) × Sphere2 =>
      ‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p)))) :=
    (hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable


lemma stMeasure_eq_restrict :
    stMeasure = (volume : Measure (ℝ × Torus3 × Vec3)).restrict (Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold stMeasure
  rw [Measure.volume_eq_prod (α := ℝ) (β := Torus3 × Vec3), Measure.restrict_prod_eq_prod_univ]

lemma txMeasure_eq_restrict :
    txMeasure = (volume : Measure (ℝ × Torus3)).restrict (Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold txMeasure
  rw [Measure.volume_eq_prod (α := ℝ) (β := Torus3), Measure.restrict_prod_eq_prod_univ]

lemma txMeasure_univ : txMeasure Set.univ = 1 := by
  unfold txMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo,
    c_torus_volume]
  norm_num
lemma vel_avg_conv_of_ang_bound
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn gn : ℕ → ℝ → Torus3 × Vec3 → ℝ) (G : ℝ → Torus3 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hgn_meas : ∀ n, Measurable (Function.uncurry (gn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN3D p (fn n t) ≤ ENNReal.ofReal W)
    (hgn_bd : ∀ n t xv, 0 ≤ gn n t xv ∧ gn n t xv ≤ W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (hdiff_L1 : Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus3 × Vec3,
        ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure)
      atTop (nhds 0))
    (hglps_cc : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {φ : Vec3 → ℝ} (hφ_cont : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ v : Vec3, |φ v| ≤ C * ang v) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
      atTop (nhds 0) := by
  -- Helper: a.e. in `(t, x)`, `fn n t (x, ·)` satisfies `ang^p * fn ≤ W` a.e. in `v`
  have hfn_ae_slice : ∀ n, ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus3 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
        (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus3) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus3) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
        rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    exact Measure.ae_ae_of_ae_prod h2
  have hG_le_W : ∀ t xv, G t xv ≤ W := fun t xv => by
    have ⟨hnn, h2⟩ := hG_bd t xv
    have h1 : 1 ≤ ang xv.2 ^ p := Real.one_le_rpow (one_le_ang xv.2) (by linarith)
    nlinarith
  -- Step 1: For compactly supported continuous `ψ`, `fn` inherits `L¹((0, 1) × 𝕋)` convergence
  have hfn_cc : ∀ ψ : Vec3 → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure)
        atTop (nhds 0) := by
    intro ψ hψ_cont hψ_supp
    obtain ⟨M, hM_bd⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    have hψ_le : ∀ v, |ψ v| ≤ M' := fun v => by
      by_cases hv : v ∈ tsupport ψ
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM_bd v hv) (le_max_left M 0)
      · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hM'_nn
    have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure) ≤
        ENNReal.ofReal M' *
          (∫⁻ txv : ℝ × Torus3 × Vec3, ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure) +
        (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure) := by
      intro n
      have hsplit_st : (∫⁻ txv : ℝ × Torus3 × Vec3,
          ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure) =
          ∫⁻ tx : ℝ × Torus3, ∫⁻ v : Vec3,
            ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| ∂volume ∂txMeasure := by
        have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
          (volume : Measure Torus3) (volume : Measure Vec3)
        have hm_abs : Measurable (fun txv : ℝ × Torus3 × Vec3 =>
            ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hfn_meas n).sub (hgn_meas n)))
        unfold stMeasure txMeasure
        rw [Measure.volume_eq_prod (α := Torus3) (β := Vec3)]
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.prodAssoc).measurableEmbedding]
        exact MeasureTheory.lintegral_prod _ (hm_abs.comp (MeasurableEquiv.prodAssoc).measurable).aemeasurable
      rw [hsplit_st, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_inner : Measurable (fun tx : ℝ × Torus3 =>
          ENNReal.ofReal M' * ∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)|) := by
        have hm1 : Measurable (fun p : (ℝ × Torus3) × Vec3 =>
            ENNReal.ofReal |fn n p.1.1 (p.1.2, p.2) - gn n p.1.1 (p.1.2, p.2)|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            (((hfn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
             ((hgn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))))
        exact measurable_const.mul hm1.lintegral_prod_right'
      rw [← lintegral_add_left hm_inner]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_le_W : ∀ᵐ v : Vec3 ∂volume, fn n tx.1 (tx.2, v) ≤ W := by
        filter_upwards [htx] with v hv
        have h1 : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
        nlinarith [hfn_nn n tx.1 (tx.2, v)]
      have hint1 : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v) volume := by
        refine (hψ_int.abs.const_mul W).mono' ?_ ?_
        · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
            ((hgn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
            hψ_cont.measurable).aestronglyMeasurable
        · filter_upwards [hfn_le_W] with v hv
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v), (hgn_bd n tx.1 (tx.2, v)).2],
                 by linarith [(hgn_bd n tx.1 (tx.2, v)).1]⟩
      have hint2 : Integrable (fun v : Vec3 => (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v) volume := by
        refine (hψ_int.abs.const_mul W).mono' ?_ ?_
        · exact ((((hgn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
            (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
            hψ_cont.measurable).aestronglyMeasurable
        · filter_upwards with v
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          exact ⟨by linarith [(hgn_bd n tx.1 (tx.2, v)).1, hG_le_W tx.1 (tx.2, v)],
                 by linarith [(hgn_bd n tx.1 (tx.2, v)).2, (hG_bd tx.1 (tx.2, v)).1]⟩
      have hsplit_int : ∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v =
          (∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v) +
          (∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v) := by
        rw [← integral_add hint1 hint2]
        congr 1; ext v; ring
      have htri : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ≤
          |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| +
          |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| := by
        rw [hsplit_int]; exact abs_add_le _ _
      have hfirst : ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| ≤
          ENNReal.ofReal M' * ∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v|
            ≤ ENNReal.ofReal (∫ v : Vec3, |(fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ v : Vec3, ENNReal.ofReal |(fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| :=
              ofReal_integral_eq_lintegral_ofReal hint1.abs (Eventually.of_forall fun _ => abs_nonneg _)
          _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal M' * ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| := by
              refine lintegral_mono fun v => ?_
              rw [abs_mul, ← ENNReal.ofReal_mul hM'_nn, mul_comm M']
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hψ_le v) (abs_nonneg _))
      calc ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v|
          ≤ ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| +
            ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| := by
              rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal htri
        _ ≤ ENNReal.ofReal M' * (∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)|) +
            ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| :=
              add_le_add hfirst le_rfl
    have h1 : Tendsto (fun n => ENNReal.ofReal M' *
        ∫⁻ txv : ℝ × Torus3 × Vec3, ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure)
        atTop (nhds (ENNReal.ofReal M' * 0)) :=
      (ENNReal.Tendsto.const_mul hdiff_L1 (Or.inr ENNReal.ofReal_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add (hglps_cc ψ hψ_cont hψ_supp)) (fun _ => zero_le) hbound
  -- Step 2: Extend from `C_c` to continuous `φ` with `|φ v| ≤ C * ang v` via bump truncation
  have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (4 * (C * W + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 2 * C * W * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 2 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : (2 * (C * W + 1)) * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 2 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 2 * (C * W + 1))
      have hsimp : 2 * (C * W + 1) * (r / (4 * (C * W + 1))) = r / 2 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  let b : ContDiffBump (0 : Vec3) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  let φR : Vec3 → ℝ := fun v => b v * φ v
  have hφR_cont : Continuous φR := b.continuous.mul hφ_cont
  have hφR_supp : HasCompactSupport φR := b.hasCompactSupport.mul_right
  have hlim_R := hfn_cc φR hφR_cont hφR_supp
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim_R) (ENNReal.ofReal (r / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hr_pos))
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hpoint : ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ≤
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| +
        ENNReal.ofReal (r / 2) := by
    filter_upwards [hfn_ae_slice n] with tx htx
    have hdom_fn : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v) volume := by
      refine (hint_ang.const_mul (2 * C * W)).mono' ?_ ?_
      · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          hφ_cont.measurable).aestronglyMeasurable
      · filter_upwards [htx] with v hv
        rw [Real.norm_eq_abs, abs_mul]
        have hang_pos : 0 < ang v := ang_pos v
        have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
          rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
          linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
        have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
          rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
          linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
        have hdiff_v : |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| ≤ 2 * W * ang v ^ (-p) := by
          rw [abs_le]
          exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v)], by linarith [(hG_bd tx.1 (tx.2, v)).1]⟩
        have hpow : ang v ^ (-p) * ang v = ang v ^ (1 - p) := by
          rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hang_pos]; congr 1; ring
        calc |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| * |φ v|
            ≤ (2 * W * ang v ^ (-p)) * (C * ang v) :=
              mul_le_mul hdiff_v (hφ_bd v) (abs_nonneg _) (by positivity)
          _ = 2 * C * W * (ang v ^ (-p) * ang v) := by ring
          _ = 2 * C * W * ang v ^ (1 - p) := by rw [hpow]
    have hdom_φR : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) volume := by
      refine hdom_fn.norm.mono' ?_ ?_
      · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          hφR_cont.measurable).aestronglyMeasurable
      · filter_upwards with v
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        have := mul_le_mul_of_nonneg_right (b.le_one (x := v)) (abs_nonneg (φ v))
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have htail_est : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)| ≤ r / 2 := by
      calc |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)|
          ≤ ∫ v : Vec3, |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v : Vec3, ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => 2 * C * W * ang v ^ (1 - p)) v := by
            refine integral_mono_ae ?_ ?_ ?_
            · have hsub : (fun v : Vec3 => |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)|) =
                  (fun v => |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v -
                    (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v|) := by ext v; congr 1; ring
              rw [hsub]; exact (hdom_fn.sub hdom_φR).abs
            · exact (hint_ang.const_mul (2 * C * W)).indicator
                (measurableSet_le measurable_const continuous_norm.measurable)
            · filter_upwards [htx] with v hv
              by_cases hR_v : R ≤ ‖v‖
              · rw [Set.indicator_of_mem (show v ∈ {v : Vec3 | R ≤ ‖v‖} from hR_v), abs_mul]
                have hang_pos : 0 < ang v := ang_pos v
                have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
                  rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
                  linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
                have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
                  rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
                  linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
                have hdiff_v : |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| ≤ 2 * W * ang v ^ (-p) := by
                  rw [abs_le]
                  exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v)], by linarith [(hG_bd tx.1 (tx.2, v)).1]⟩
                have h1mb : |φ v - φR v| ≤ C * ang v := by
                  dsimp only [φR]
                  rw [show φ v - b v * φ v = (1 - b v) * φ v by ring, abs_mul,
                    abs_of_nonneg (sub_nonneg.mpr b.le_one)]
                  have hle1 : 1 - b v ≤ 1 := by linarith [b.nonneg (x := v)]
                  calc (1 - b v) * |φ v| ≤ 1 * (C * ang v) :=
                        mul_le_mul hle1 (hφ_bd v) (abs_nonneg _) zero_le_one
                    _ = C * ang v := one_mul _
                have hpow : ang v ^ (-p) * ang v = ang v ^ (1 - p) := by
                  rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
                    ← Real.rpow_add hang_pos]; congr 1; ring
                calc |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| * |φ v - φR v|
                    ≤ (2 * W * ang v ^ (-p)) * (C * ang v) :=
                      mul_le_mul hdiff_v h1mb (abs_nonneg _) (by positivity)
                  _ = 2 * C * W * ang v ^ (1 - p) := by rw [← hpow]; ring
              · push Not at hR_v
                have hmem : v ∈ Metric.closedBall (0 : Vec3) b.rIn := by
                  simpa [b, Metric.mem_closedBall, dist_zero_right] using le_of_lt hR_v
                have hb1 : b v = 1 := b.one_of_mem_closedBall hmem
                have hnot : v ∉ {v : Vec3 | R ≤ ‖v‖} := not_le.mpr hR_v
                simp [φR, hb1, Set.indicator_of_notMem hnot]
        _ = 2 * C * W * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) := by
            rw [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable),
              integral_const_mul]
        _ ≤ r / 2 := htail_R
    have hsplit_eq : (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v) =
        (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) +
        (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)) := by
      rw [← integral_add hdom_φR (by
        have hsub : (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)) =
            (fun v => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v -
              (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) := by ext v; ring
        rw [hsub]; exact hdom_fn.sub hdom_φR)]
      congr 1; ext v; ring
    have htri : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ≤
        |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| + r / 2 := by
      rw [hsplit_eq]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl htail_est)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (half_pos hr_pos).le]
    exact ENNReal.ofReal_le_ofReal htri
  calc (∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
      ≤ ∫⁻ tx : ℝ × Torus3,
          (ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| +
            ENNReal.ofReal (r / 2)) ∂txMeasure := lintegral_mono_ae hpoint
    _ = (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| ∂txMeasure) +
        ENNReal.ofReal (r / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, txMeasure_univ, mul_one]
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add (hN n hn) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr_pos).le (half_pos hr_pos).le, add_halves]

/-- **Helper C3 (`vel_double_avg_conv`):**
Via Stone–Weierstrass on `B(0, R + 1) × B(0, R + 1)`, for any continuous `Ψ : ℝ³ × ℝ³ → ℝ` with
`|Ψ(v, w)| ≤ C ⟨v⟩ ⟨w⟩`, the quadratic velocity averages
`∫∫ (f_n(v) f_n(w) - G(v) G(w)) Ψ(v, w) dv dw` converge to `0` in `L¹((0, 1) × 𝕋)`. -/
lemma vel_double_avg_conv
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus3 × Vec3 → ℝ) (G : ℝ → Torus3 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN3D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (havg : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {Ψ : Vec3 × Vec3 → ℝ} (hΨ_cont : Continuous Ψ)
    {C : ℝ} (hC : 0 ≤ C) (hΨ_bd : ∀ v w : Vec3, |Ψ (v, w)| ≤ C * ang v * ang w) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            Ψ (v, w)| ∂txMeasure)
      atTop (nhds 0) := by
  have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let I1 : ℝ := ∫ v : Vec3, ang v ^ (1 - p)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  -- Helper: a.e. slice weighted bound for `fn n`
  have hfn_ae_slice : ∀ n, ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus3 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
        (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus3) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus3) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    exact Measure.ae_ae_of_ae_prod h2
  -- Helper: single-slice bound `|∫ h(v) * a(v)| ≤ M * W * I1` when `|a| ≤ M`
  have hslice_int_bd : ∀ (h a : Vec3 → ℝ) (M : ℝ),
      Measurable h → (∀ v, 0 ≤ h v) → (∀ᵐ v, ang v ^ p * h v ≤ W) →
      Continuous a → 0 ≤ M → (∀ v, |a v| ≤ M) →
      Integrable (fun v => h v * a v) volume ∧ |∫ v, h v * a v| ≤ M * W * I1 := by
    intro h a M hh_m hh_nn hh_bd ha_c hM ha_bd
    have hint : Integrable (fun v => h v * a v) volume := by
      refine (hint_ang.const_mul (M * W)).mono' (hh_m.mul ha_c.measurable).aestronglyMeasurable ?_
      filter_upwards [hh_bd] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn v)]
      have hang_pos : 0 < ang v := ang_pos v
      have h1 : h v ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
        linarith [mul_comm (h v) (ang v ^ p)]
      have h2 : ang v ^ (-p) ≤ ang v ^ (1 - p) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
      calc h v * |a v| ≤ (W * ang v ^ (-p)) * M :=
            mul_le_mul h1 (ha_bd v) (abs_nonneg _) (by positivity)
        _ ≤ (W * ang v ^ (1 - p)) * M := by gcongr
        _ = M * W * ang v ^ (1 - p) := by ring
    refine ⟨hint, ?_⟩
    calc |∫ v, h v * a v| ≤ ∫ v, |h v * a v| := abs_integral_le_integral_abs
      _ ≤ ∫ v, M * W * ang v ^ (1 - p) := by
          refine integral_mono_ae hint.abs (hint_ang.const_mul (M * W)) ?_
          filter_upwards [hh_bd] with v hv
          rw [abs_mul, abs_of_nonneg (hh_nn v)]
          have hang_pos : 0 < ang v := ang_pos v
          have h1 : h v ≤ W * ang v ^ (-p) := by
            rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
            linarith [mul_comm (h v) (ang v ^ p)]
          have h2 : ang v ^ (-p) ≤ ang v ^ (1 - p) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
          calc h v * |a v| ≤ (W * ang v ^ (-p)) * M :=
                mul_le_mul h1 (ha_bd v) (abs_nonneg _) (by positivity)
            _ ≤ (W * ang v ^ (1 - p)) * M := by gcongr
            _ = M * W * ang v ^ (1 - p) := by ring
      _ = M * W * I1 := integral_const_mul _ _
  -- Step 1: Product functions `(v, w) ↦ a(v) * b(w)` with `a, b` bounded continuous
  have hprod_conv : ∀ (a b : Vec3 → ℝ) (Ma Mb : ℝ),
      Continuous a → Continuous b → 0 ≤ Ma → 0 ≤ Mb →
      (∀ v, |a v| ≤ Ma) → (∀ w, |b w| ≤ Mb) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)| ∂txMeasure)
        atTop (nhds 0) := by
    intro a b Ma Mb ha_c hb_c hMa hMb ha_bd hb_bd
    have ha_ang : ∀ v, |a v| ≤ Ma * ang v := fun v =>
      le_trans (ha_bd v) (by nlinarith [one_le_ang v])
    have hb_ang : ∀ w, |b w| ≤ Mb * ang w := fun w =>
      le_trans (hb_bd w) (by nlinarith [one_le_ang w])
    have hlim_a := havg a Ma ha_c hMa ha_ang
    have hlim_b := havg b Mb hb_c hMb hb_ang
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)| ∂txMeasure) ≤
        ENNReal.ofReal (Mb * W * I1) *
          (∫⁻ tx : ℝ × Torus3,
            ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| ∂txMeasure) +
        ENNReal.ofReal (Ma * W * I1) *
          (∫⁻ tx : ℝ × Torus3,
            ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| ∂txMeasure) := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_b : Measurable (fun tx : ℝ × Torus3 =>
          ENNReal.ofReal (Ma * W * I1) *
            ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w|) := by
        have hm1 : Measurable (fun tx : ℝ × Torus3 =>
            ∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) :=
          (((((hfn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
            (hG_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).mul
            (hb_c.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
        exact measurable_const.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm1))
      rw [← lintegral_add_right _ hm_b]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
        (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
        hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      obtain ⟨hfa_int, _⟩ := hslice_int_bd _ a Ma hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx ha_c hMa ha_bd
      obtain ⟨hfb_int, hfb_bd⟩ := hslice_int_bd _ b Mb hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx hb_c hMb hb_bd
      obtain ⟨hGa_int, hGa_bd⟩ := hslice_int_bd _ a Ma hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
        (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) ha_c hMa ha_bd
      obtain ⟨hGb_int, _⟩ := hslice_int_bd _ b Mb hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
        (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) hb_c hMb hb_bd
      have hfac : (∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)) =
          (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) *
            (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) +
          (∫ v : Vec3, G tx.1 (tx.2, v) * a v) *
            (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) := by
        have hinner : ∀ v : Vec3,
            (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a v * b w)) =
            (fn n tx.1 (tx.2, v) * a v) * (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) -
            (G tx.1 (tx.2, v) * a v) * (∫ w : Vec3, G tx.1 (tx.2, w) * b w) := by
          intro v
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a v * b w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a v) * (fn n tx.1 (tx.2, w) * b w) -
                (G tx.1 (tx.2, v) * a v) * (G tx.1 (tx.2, w) * b w)) := by ext w; ring
          rw [hrew, integral_sub (hfb_int.const_mul _) (hGb_int.const_mul _),
            integral_const_mul, integral_const_mul]
        simp_rw [hinner]
        rw [integral_sub (hfa_int.mul_const _) (hGa_int.mul_const _),
          integral_mul_const, integral_mul_const]
        have hsub_a : (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) =
            (∫ v : Vec3, fn n tx.1 (tx.2, v) * a v) - (∫ v : Vec3, G tx.1 (tx.2, v) * a v) := by
          rw [← integral_sub hfa_int hGa_int]; congr 1; ext v; ring
        have hsub_b : (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) =
            (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) - (∫ w : Vec3, G tx.1 (tx.2, w) * b w) := by
          rw [← integral_sub hfb_int hGb_int]; congr 1; ext w; ring
        rw [hsub_a, hsub_b]; ring
      rw [hfac]
      have htri : |(∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) *
              (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) +
            (∫ v : Vec3, G tx.1 (tx.2, v) * a v) *
              (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w)| ≤
          (Mb * W * I1) * |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
          (Ma * W * I1) * |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hfb_bd (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hGa_bd (abs_nonneg _)
      calc ENNReal.ofReal _
          ≤ ENNReal.ofReal ((Mb * W * I1) * |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
              (Ma * W * I1) * |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w|) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal (Mb * W * I1) * ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
            ENNReal.ofReal (Ma * W * I1) * ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| := by
            have h1nn : 0 ≤ Mb * W * I1 := mul_nonneg (mul_nonneg hMb hW) hI1_nn
            have h2nn : 0 ≤ Ma * W * I1 := mul_nonneg (mul_nonneg hMa hW) hI1_nn
            rw [ENNReal.ofReal_add (mul_nonneg h1nn (abs_nonneg _)) (mul_nonneg h2nn (abs_nonneg _)),
              ENNReal.ofReal_mul h1nn, ENNReal.ofReal_mul h2nn]
    have h1 := ENNReal.Tendsto.const_mul hlim_a (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Mb * W * I1))
    have h2 := ENNReal.Tendsto.const_mul hlim_b (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Ma * W * I1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ => zero_le) hbound
  -- Step 2: Finite sums of bounded continuous products
  have hsum_conv : ∀ (m : ℕ) (a b : Fin m → Vec3 → ℝ),
      (∀ i, Continuous (a i) ∧ Continuous (b i) ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a i v| ≤ M) ∧
        (∃ M, 0 ≤ M ∧ ∀ w, |b i w| ≤ M)) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)| ∂txMeasure)
        atTop (nhds 0) := by
    intro m a b hab
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)| ∂txMeasure) ≤
        ∑ i : Fin m, ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure := by
      intro n
      have hm_all : ∀ i : Fin m, Measurable (fun tx : ℝ × Torus3 =>
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)|) := fun i => by
        have hm_i : Measurable (fun tx : ℝ × Torus3 =>
            ∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) := by
          have h1 : Measurable (fun p : ((ℝ × Torus3) × Vec3) × Vec3 =>
              (fn n p.1.1.1 (p.1.1.2, p.1.2) * fn n p.1.1.1 (p.1.1.2, p.2) -
                G p.1.1.1 (p.1.1.2, p.1.2) * G p.1.1.1 (p.1.1.2, p.2)) *
                (a i p.1.2 * b i p.2)) := by
            have hfm1 : Measurable (fun p : ((ℝ × Torus3) × Vec3) × Vec3 => fn n p.1.1.1 (p.1.1.2, p.1.2)) :=
              (hfn_meas n).comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd))
            have hfm2 : Measurable (fun p : ((ℝ × Torus3) × Vec3) × Vec3 => fn n p.1.1.1 (p.1.1.2, p.2)) :=
              (hfn_meas n).comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
            have hGm1 : Measurable (fun p : ((ℝ × Torus3) × Vec3) × Vec3 => G p.1.1.1 (p.1.1.2, p.1.2)) :=
              hG_meas.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd))
            have hGm2 : Measurable (fun p : ((ℝ × Torus3) × Vec3) × Vec3 => G p.1.1.1 (p.1.1.2, p.2)) :=
              hG_meas.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
            exact ((hfm1.mul hfm2).sub (hGm1.mul hGm2)).mul
              (((hab i).1.measurable.comp measurable_fst.snd).mul
               ((hab i).2.1.measurable.comp measurable_snd))
          exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
        exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm_i)
      have hlint_sum : ∀ S : Finset (Fin m),
          (∫⁻ tx : ℝ × Torus3, ∑ i ∈ S, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure) =
          ∑ i ∈ S, ∫⁻ tx : ℝ × Torus3, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          simp_rw [Finset.sum_insert hi]
          rw [lintegral_add_left (hm_all i), ih]
      rw [← hlint_sum Finset.univ]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
        (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
        hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hint_term : ∀ i : Fin m,
          (∀ v : Vec3, Integrable (fun w : Vec3 =>
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume) ∧
          Integrable (fun v : Vec3 => ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume := by
        intro i
        obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
        obtain ⟨hfa_int, _⟩ := hslice_int_bd _ (a i) Ma hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx ha_c hMa ha_bd
        obtain ⟨hfb_int, _⟩ := hslice_int_bd _ (b i) Mb hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx hb_c hMb hb_bd
        obtain ⟨hGa_int, _⟩ := hslice_int_bd _ (a i) Ma hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
          (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) ha_c hMa ha_bd
        obtain ⟨hGb_int, _⟩ := hslice_int_bd _ (b i) Mb hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
          (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) hb_c hMb hb_bd
        have h1 : ∀ v : Vec3, Integrable (fun w : Vec3 =>
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume := fun v => by
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a i v * b i w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a i v) * (fn n tx.1 (tx.2, w) * b i w) -
                (G tx.1 (tx.2, v) * a i v) * (G tx.1 (tx.2, w) * b i w)) := by ext w; ring
          rw [hrew]; exact (hfb_int.const_mul _).sub (hGb_int.const_mul _)
        refine ⟨h1, ?_⟩
        have h2 : (fun v : Vec3 => ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            (fun v => (fn n tx.1 (tx.2, v) * a i v) * (∫ w, fn n tx.1 (tx.2, w) * b i w) -
              (G tx.1 (tx.2, v) * a i v) * (∫ w, G tx.1 (tx.2, w) * b i w)) := by
          ext v
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a i v * b i w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a i v) * (fn n tx.1 (tx.2, w) * b i w) -
                (G tx.1 (tx.2, v) * a i v) * (G tx.1 (tx.2, w) * b i w)) := by ext w; ring
          rw [hrew, integral_sub (hfb_int.const_mul _) (hGb_int.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [h2]; exact (hfa_int.mul_const _).sub (hGa_int.mul_const _)
      have hpull : (∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)) =
          ∑ i : Fin m, ∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w) := by
        simp_rw [Finset.mul_sum]
        have hinner : ∀ (v : Vec3) (S : Finset (Fin m)),
            (∫ w : Vec3, ∑ i ∈ S,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            ∑ i ∈ S, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w) := by
          classical
          intro v S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i S hi ih =>
            have hsum_int : Integrable (fun w : Vec3 => ∑ j ∈ S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) volume := by
              clear ih hi
              induction S using Finset.induction_on with
              | empty => simp
              | @insert j S' hj ih' =>
                have : (fun w : Vec3 => ∑ k ∈ insert j S',
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w)) =
                    fun w => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a j v * b j w) + ∑ k ∈ S',
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w) := by ext w; exact Finset.sum_insert hj
                rw [this]; exact ((hint_term j).1 v).add ih'
            have hrew : (fun w : Vec3 => ∑ j ∈ insert i S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) =
                fun w => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a i v * b i w) + ∑ j ∈ S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w) := by ext w; exact Finset.sum_insert hi
            rw [hrew, integral_add ((hint_term i).1 v) hsum_int, ih, Finset.sum_insert hi]
        simp_rw [hinner _ Finset.univ]
        have houter : ∀ S : Finset (Fin m),
            (∫ v : Vec3, ∑ i ∈ S, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            ∑ i ∈ S, ∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w) := by
          classical
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i S hi ih =>
            have hsum_int : Integrable (fun v : Vec3 => ∑ j ∈ S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) volume := by
              clear ih hi
              induction S using Finset.induction_on with
              | empty => simp
              | @insert j S' hj ih' =>
                have : (fun v : Vec3 => ∑ k ∈ insert j S', ∫ w : Vec3,
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w)) =
                    fun v => (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a j v * b j w)) + ∑ k ∈ S', ∫ w : Vec3,
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w) := by ext v; exact Finset.sum_insert hj
                rw [this]; exact (hint_term j).2.add ih'
            have hrew : (fun v : Vec3 => ∑ j ∈ insert i S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) =
                fun v => (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a i v * b i w)) + ∑ j ∈ S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w) := by ext v; exact Finset.sum_insert hi
            rw [hrew, integral_add (hint_term i).2 hsum_int, ih, Finset.sum_insert hi]
        exact houter Finset.univ
      rw [hpull, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    have hsum0 : ∀ S : Finset (Fin m), Tendsto (fun n => ∑ i ∈ S, ∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            (a i v * b i w)| ∂txMeasure) atTop (nhds 0) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        have hi_lim : Tendsto (fun n => ∫⁻ tx : ℝ × Torus3,
            ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)| ∂txMeasure) atTop (nhds 0) := by
          obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
          exact hprod_conv (a i) (b i) Ma Mb ha_c hb_c hMa hMb ha_bd hb_bd
        have hadd : Tendsto (fun n =>
            (∫⁻ tx : ℝ × Torus3, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)| ∂txMeasure) +
            ∑ j ∈ S, ∫⁻ tx : ℝ × Torus3, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a j v * b j w)| ∂txMeasure) atTop (nhds (0 + 0)) := hi_lim.add ih
        rw [add_zero] at hadd
        exact hadd.congr fun n => (Finset.sum_insert hi).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsum0 Finset.univ) (fun _ => zero_le) hbound
  -- Step 3: General `Ψ` via bump cutoff `b_R(v) b_R(w)` + Stone–Weierstrass on `B(0, R+1)²`
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  -- Pick `R ≥ 1` so velocity tail `{‖v‖ ≥ R ∨ ‖w‖ ≥ R}` contributes `≤ r / 3`
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (12 * (C * W ^ 2 * I1 + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 4 * C * W ^ 2 * I1 * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) ≤ r / 3 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : 4 * (C * W ^ 2 * I1 + 1) * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) ≤ r / 3 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 4 * (C * W ^ 2 * I1 + 1))
      have hsimp : 4 * (C * W ^ 2 * I1 + 1) * (r / (12 * (C * W ^ 2 * I1 + 1))) = r / 3 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  let bR : ContDiffBump (0 : Vec3) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  -- Stone–Weierstrass on `K × K` where `K = closedBall 0 (R + 1)`
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall (0 : Vec3) (R + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let S : Set C(K × K, ℝ) :=
    {f | (∃ a : Vec3 → ℝ, Continuous a ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a v| ≤ M) ∧ ∀ q : K × K, f q = a q.1.1) ∨
         (∃ b : Vec3 → ℝ, Continuous b ∧ (∃ M, 0 ≤ M ∧ ∀ w, |b w| ≤ M) ∧ ∀ q : K × K, f q = b q.2.1)}
  let A : Subalgebra ℝ C(K × K, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    intro q1 q2 hne
    by_cases h1 : q1.1 ≠ q2.1
    · let a : Vec3 → ℝ := fun v => dist v q1.1.1 / (1 + dist v q1.1.1)
      have ha_c : Continuous a := by
        refine (continuous_id.dist continuous_const).div (continuous_const.add (continuous_id.dist continuous_const)) ?_
        intro v; linarith [dist_nonneg (x := v) (y := q1.1.1)]
      have ha_bd : ∀ v, |a v| ≤ 1 := fun v => by
        dsimp only [a]
        rw [abs_of_nonneg (div_nonneg dist_nonneg (by linarith [dist_nonneg (x := v) (y := q1.1.1)]))]
        rw [div_le_one (by linarith [dist_nonneg (x := v) (y := q1.1.1)])]
        linarith
      let f : C(K × K, ℝ) := ⟨fun q => a q.1.1, ha_c.comp (continuous_subtypeVal.comp continuous_fst)⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, ha_c, ⟨1, zero_le_one, ha_bd⟩, fun _ => rfl⟩)), ?_⟩
      change a q1.1.1 ≠ a q2.1.1
      dsimp only [a]
      rw [dist_self, zero_div]
      have hpos : 0 < dist q2.1.1 q1.1.1 := dist_pos.mpr (fun h => h1 (Subtype.ext h.symm))
      exact ne_of_lt (div_pos hpos (by linarith))
    · push Not at h1
      have h2 : q1.2 ≠ q2.2 := fun h2 => hne (Prod.ext h1 h2)
      let b : Vec3 → ℝ := fun w => dist w q1.2.1 / (1 + dist w q1.2.1)
      have hb_c : Continuous b := by
        refine (continuous_id.dist continuous_const).div (continuous_const.add (continuous_id.dist continuous_const)) ?_
        intro w; linarith [dist_nonneg (x := w) (y := q1.2.1)]
      have hb_bd : ∀ w, |b w| ≤ 1 := fun w => by
        dsimp only [b]
        rw [abs_of_nonneg (div_nonneg dist_nonneg (by linarith [dist_nonneg (x := w) (y := q1.2.1)]))]
        rw [div_le_one (by linarith [dist_nonneg (x := w) (y := q1.2.1)])]
        linarith
      let f : C(K × K, ℝ) := ⟨fun q => b q.2.1, hb_c.comp (continuous_subtypeVal.comp continuous_snd)⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inr ⟨b, hb_c, ⟨1, zero_le_one, hb_bd⟩, fun _ => rfl⟩)), ?_⟩
      change b q1.2.1 ≠ b q2.2.1
      dsimp only [b]
      rw [dist_self, zero_div]
      have hpos : 0 < dist q2.2.1 q1.2.1 := dist_pos.mpr (fun h => h2 (Subtype.ext h.symm))
      exact ne_of_lt (div_pos hpos (by linarith))
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let ΨK : C(K × K, ℝ) := ⟨fun q => Ψ (q.1.1, q.2.1),
    hΨ_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  have hΨK_mem : ΨK ∈ closure (A : Set C(K × K, ℝ)) := by
    have : ΨK ∈ (A.topologicalClosure : Set C(K × K, ℝ)) := by rw [hA_dense]; trivial
    exact this
  let δ_sw : ℝ := r / (6 * (W ^ 2 * I1 ^ 2 + 1))
  have hδ_sw_pos : 0 < δ_sw := by positivity
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hΨK_mem δ_sw hδ_sw_pos
  -- Decompose `P ∈ A` into a finite sum of bounded continuous products
  have hP_repr : ∃ (m : ℕ) (a b : Fin m → Vec3 → ℝ),
      (∀ i, Continuous (a i) ∧ Continuous (b i) ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a i v| ≤ M) ∧
        (∃ M, 0 ≤ M ∧ ∀ w, |b i w| ≤ M)) ∧
      ∀ q : K × K, P q = ∑ i : Fin m, a i q.1.1 * b i q.2.1 := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP_mem
    · intro f hf
      rcases hf with ⟨a, ha_c, ha_bd, hf_eq⟩ | ⟨b, hb_c, hb_bd, hf_eq⟩
      · exact ⟨1, fun _ => a, fun _ => fun _ => 1,
          fun _ => ⟨ha_c, continuous_const, ha_bd, ⟨1, zero_le_one, fun _ => by simp⟩⟩,
          fun q => by simp [hf_eq q]⟩
      · exact ⟨1, fun _ => fun _ => 1, fun _ => b,
          fun _ => ⟨continuous_const, hb_c, ⟨1, zero_le_one, fun _ => by simp⟩, hb_bd⟩,
          fun q => by simp [hf_eq q]⟩
    · intro c
      exact ⟨1, fun _ => fun _ => c, fun _ => fun _ => 1,
        fun _ => ⟨continuous_const, continuous_const, ⟨|c|, abs_nonneg c, fun _ => le_rfl⟩,
          ⟨1, zero_le_one, fun _ => by simp⟩⟩,
        fun q => by simp⟩
    · rintro f1 f2 _ _ ⟨m1, a1, b1, h1, heq1⟩ ⟨m2, a2, b2, h2, heq2⟩
      refine ⟨m1 + m2, Fin.append a1 a2, Fin.append b1 b2, fun i => ?_, fun q => ?_⟩
      · refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
        · simpa [Fin.append_left] using h1 i1
        · simpa [Fin.append_right] using h2 i2
      · simp only [FunLike.coe_add, Pi.add_apply, heq1 q, heq2 q]
        rw [Fin.sum_univ_add]
        congr 1
        · exact Finset.sum_congr rfl fun i1 _ => by simp [Fin.append_left]
        · exact Finset.sum_congr rfl fun i2 _ => by simp [Fin.append_right]
    · rintro f1 f2 _ _ ⟨m1, a1, b1, h1, heq1⟩ ⟨m2, a2, b2, h2, heq2⟩
      let e := finProdFinEquiv (m := m1) (n := m2)
      refine ⟨m1 * m2,
        fun k v => a1 (e.symm k).1 v * a2 (e.symm k).2 v,
        fun k w => b1 (e.symm k).1 w * b2 (e.symm k).2 w,
        fun k => ?_, fun q => ?_⟩
      · obtain ⟨ha1_c, hb1_c, ⟨M1a, hM1a, ha1_b⟩, ⟨M1b, hM1b, hb1_b⟩⟩ := h1 (e.symm k).1
        obtain ⟨ha2_c, hb2_c, ⟨M2a, hM2a, ha2_b⟩, ⟨M2b, hM2b, hb2_b⟩⟩ := h2 (e.symm k).2
        refine ⟨ha1_c.mul ha2_c, hb1_c.mul hb2_c,
          ⟨M1a * M2a, mul_nonneg hM1a hM2a, fun v => by rw [abs_mul]; exact mul_le_mul (ha1_b v) (ha2_b v) (abs_nonneg _) hM1a⟩,
          ⟨M1b * M2b, mul_nonneg hM1b hM2b, fun w => by rw [abs_mul]; exact mul_le_mul (hb1_b w) (hb2_b w) (abs_nonneg _) hM1b⟩⟩
      · simp only [FunLike.coe_mul, Pi.mul_apply, heq1 q, heq2 q, Finset.sum_mul_sum]
        have hcomp : (∑ k : Fin (m1 * m2),
            a1 (e.symm k).1 q.1.1 * a2 (e.symm k).2 q.1.1 *
              (b1 (e.symm k).1 q.2.1 * b2 (e.symm k).2 q.2.1)) =
            ∑ ij : Fin m1 × Fin m2,
              a1 ij.1 q.1.1 * a2 ij.2 q.1.1 * (b1 ij.1 q.2.1 * b2 ij.2 q.2.1) :=
          Equiv.sum_comp e.symm (fun ij : Fin m1 × Fin m2 =>
            a1 ij.1 q.1.1 * a2 ij.2 q.1.1 * (b1 ij.1 q.2.1 * b2 ij.2 q.2.1))
        rw [hcomp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨m, a, b, hab, hP_eq⟩ := hP_repr
  let aR : Fin m → Vec3 → ℝ := fun i v => bR v * a i v
  let bRfn : Fin m → Vec3 → ℝ := fun i w => bR w * b i w
  have habR : ∀ i, Continuous (aR i) ∧ Continuous (bRfn i) ∧
      (∃ M, 0 ≤ M ∧ ∀ v, |aR i v| ≤ M) ∧ (∃ M, 0 ≤ M ∧ ∀ w, |bRfn i w| ≤ M) := by
    intro i
    obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
    refine ⟨bR.continuous.mul ha_c, bR.continuous.mul hb_c,
      ⟨Ma, hMa, fun v => by
        dsimp only [aR]; rw [abs_mul, abs_of_nonneg bR.nonneg]
        calc bR v * |a i v| ≤ 1 * Ma := mul_le_mul bR.le_one (ha_bd v) (abs_nonneg _) zero_le_one
          _ = Ma := one_mul _⟩,
      ⟨Mb, hMb, fun w => by
        dsimp only [bRfn]; rw [abs_mul, abs_of_nonneg bR.nonneg]
        calc bR w * |b i w| ≤ 1 * Mb := mul_le_mul bR.le_one (hb_bd w) (abs_nonneg _) zero_le_one
          _ = Mb := one_mul _⟩⟩
  let Φ : Vec3 × Vec3 → ℝ := fun vw => ∑ i : Fin m, aR i vw.1 * bRfn i vw.2
  have hΦ_approx : ∀ v w : Vec3, |bR v * bR w * Ψ (v, w) - Φ (v, w)| ≤ δ_sw := by
    intro v w
    by_cases hv : v ∈ K
    · by_cases hw : w ∈ K
      · have hP_vw : Φ (v, w) = bR v * bR w * P (⟨v, hv⟩, ⟨w, hw⟩) := by
          dsimp only [Φ, aR, bRfn]
          rw [hP_eq (⟨v, hv⟩, ⟨w, hw⟩), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hP_vw, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg bR.nonneg bR.nonneg)]
        have hdiff_le : |Ψ (v, w) - P (⟨v, hv⟩, ⟨w, hw⟩)| ≤ δ_sw := by
          have h1 : dist (ΨK (⟨v, hv⟩, ⟨w, hw⟩)) (P (⟨v, hv⟩, ⟨w, hw⟩)) ≤ dist ΨK P :=
            ContinuousMap.dist_apply_le_dist _
          rw [Real.dist_eq] at h1
          exact le_trans h1 (le_of_lt hP_dist)
        calc bR v * bR w * |Ψ (v, w) - P (⟨v, hv⟩, ⟨w, hw⟩)|
            ≤ (1 * 1) * δ_sw :=
              mul_le_mul (mul_le_mul bR.le_one bR.le_one bR.nonneg zero_le_one) hdiff_le (abs_nonneg _) (by norm_num)
          _ = δ_sw := by ring
      · have hbw0 : bR w = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          rw [bR.tsupport_eq]; exact hw
        simp [Φ, bRfn, hbw0, hδ_sw_pos.le]
    · have hbv0 : bR v = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [bR.tsupport_eq]; exact hv
      simp [Φ, aR, hbv0, hδ_sw_pos.le]
  have hlim_Φ := hsum_conv m aR bRfn habR
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim_Φ) (ENNReal.ofReal (r / 3))
    (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hpoint : ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
          Ψ (v, w)| ≤
      ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
          Φ (v, w)| + ENNReal.ofReal (2 * r / 3) := by
    filter_upwards [hfn_ae_slice n] with tx htx
    -- Bound the difference `Ψ - Φ` by `|(1 - bR v * bR w) Ψ| + δ_sw`
    have hdiff_pt : ∀ v w : Vec3,
        |Ψ (v, w) - Φ (v, w)| ≤
          ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v +
          ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w + δ_sw := by
      intro v w
      have h1 : |Ψ (v, w) - Φ (v, w)| ≤ |(1 - bR v * bR w) * Ψ (v, w)| + |bR v * bR w * Ψ (v, w) - Φ (v, w)| := by
        have := abs_add_le ((1 - bR v * bR w) * Ψ (v, w)) (bR v * bR w * Ψ (v, w) - Φ (v, w))
        simpa [sub_mul, one_mul] using this
      refine le_trans h1 (add_le_add ?_ (hΦ_approx v w))
      by_cases hv : R ≤ ‖v‖
      · rw [Set.indicator_of_mem (show v ∈ {v : Vec3 | R ≤ ‖v‖} from hv), abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (by nlinarith [bR.le_one (x := v), bR.le_one (x := w), bR.nonneg (x := v), bR.nonneg (x := w)]))]
        have hle1 : 1 - bR v * bR w ≤ 1 := by nlinarith [bR.nonneg (x := v), bR.nonneg (x := w)]
        have hnn2 : 0 ≤ ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w :=
          Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hC (ang_pos v).le) (ang_pos w).le) w
        calc (1 - bR v * bR w) * |Ψ (v, w)| ≤ 1 * (C * ang v * ang w) :=
              mul_le_mul hle1 (hΨ_bd v w) (abs_nonneg _) zero_le_one
          _ ≤ C * ang v * ang w + ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w := by linarith
      · by_cases hw : R ≤ ‖w‖
        · rw [Set.indicator_of_mem (show w ∈ {w : Vec3 | R ≤ ‖w‖} from hw), abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (by nlinarith [bR.le_one (x := v), bR.le_one (x := w), bR.nonneg (x := v), bR.nonneg (x := w)]))]
          have hle1 : 1 - bR v * bR w ≤ 1 := by nlinarith [bR.nonneg (x := v), bR.nonneg (x := w)]
          have hnn1 : 0 ≤ ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v :=
            Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hC (ang_pos v).le) (ang_pos w).le) v
          calc (1 - bR v * bR w) * |Ψ (v, w)| ≤ 1 * (C * ang v * ang w) :=
                mul_le_mul hle1 (hΨ_bd v w) (abs_nonneg _) zero_le_one
            _ ≤ ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v + C * ang v * ang w := by linarith
        · push Not at hv hw
          have hbv1 : bR v = 1 := bR.one_of_mem_closedBall (by simpa [bR, Metric.mem_closedBall, dist_zero_right] using le_of_lt hv)
          have hbw1 : bR w = 1 := bR.one_of_mem_closedBall (by simpa [bR, Metric.mem_closedBall, dist_zero_right] using le_of_lt hw)
          have hnv : v ∉ {v : Vec3 | R ≤ ‖v‖} := not_le.mpr hv
          have hnw : w ∉ {w : Vec3 | R ≤ ‖w‖} := not_le.mpr hw
          simp [hbv1, hbw1, Set.indicator_of_notMem hnv, Set.indicator_of_notMem hnw]
    -- Check integrability of `Ψ` and `Φ` kernels on `(v, w)`
    have hD_bd : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume,
        |fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)| ≤
          2 * W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
      filter_upwards [htx] with v hv
      filter_upwards [htx] with w hw
      have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
      have hfn_w : fn n tx.1 (tx.2, w) ≤ W * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, w)) (ang w ^ p)]
      have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
        linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
      have hG_w : G tx.1 (tx.2, w) ≤ W * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
        linarith [mul_comm (G tx.1 (tx.2, w)) (ang w ^ p), (hG_bd tx.1 (tx.2, w)).2]
      have h1 : fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) ≤ W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
        calc fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w)
            ≤ (W * ang v ^ (-p)) * (W * ang w ^ (-p)) :=
              mul_le_mul hfn_v hfn_w (hfn_nn n tx.1 (tx.2, w))
                (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
          _ = W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by ring
      have h2 : G tx.1 (tx.2, v) * G tx.1 (tx.2, w) ≤ W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
        calc G tx.1 (tx.2, v) * G tx.1 (tx.2, w)
            ≤ (W * ang v ^ (-p)) * (W * ang w ^ (-p)) :=
              mul_le_mul hG_v hG_w (hG_bd tx.1 (tx.2, w)).1
                (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
          _ = W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by ring
      rw [abs_le]
      exact ⟨by nlinarith [hfn_nn n tx.1 (tx.2, v), hfn_nn n tx.1 (tx.2, w),
                 (hG_bd tx.1 (tx.2, v)).1, (hG_bd tx.1 (tx.2, w)).1],
             by nlinarith [hfn_nn n tx.1 (tx.2, v), hfn_nn n tx.1 (tx.2, w),
                 (hG_bd tx.1 (tx.2, v)).1, (hG_bd tx.1 (tx.2, w)).1]⟩
    have hΦ_cont : Continuous Φ := by
      unfold Φ
      have h1 : ∀ i : Fin m, Continuous (fun vw : Vec3 × Vec3 => aR i vw.1 * bRfn i vw.2) :=
        fun i => ((habR i).1.comp continuous_fst).mul ((habR i).2.1.comp continuous_snd)
      have hsum : ∀ S : Finset (Fin m), Continuous (fun vw : Vec3 × Vec3 => ∑ i ∈ S, aR i vw.1 * bRfn i vw.2) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i S hi ih =>
          have : (fun vw : Vec3 × Vec3 => ∑ j ∈ insert i S, aR j vw.1 * bRfn j vw.2) =
              fun vw => aR i vw.1 * bRfn i vw.2 + ∑ j ∈ S, aR j vw.1 * bRfn j vw.2 := by
            ext vw; exact Finset.sum_insert hi
          rw [this]; exact (h1 i).add ih
      exact hsum Finset.univ
    have hΦ_bd : ∃ MΦ : ℝ, 0 ≤ MΦ ∧ ∀ v w, |Φ (v, w)| ≤ MΦ := by
      choose Ma hMa ha_b using fun i => (habR i).2.2.1
      choose Mb hMb hb_b using fun i => (habR i).2.2.2
      refine ⟨∑ i : Fin m, Ma i * Mb i, Finset.sum_nonneg fun i _ => mul_nonneg (hMa i) (hMb i), fun v w => ?_⟩
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]; exact mul_le_mul (ha_b i v) (hb_b i w) (abs_nonneg _) (hMa i)
    obtain ⟨MΦ, hMΦ, hΦ_le⟩ := hΦ_bd
    have hpow_ang : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
      rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (ang_pos v)]; congr 1; ring
    have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
      (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
      hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    -- Integrability of `D(v,w) * Ψ(v,w)` and `D(v,w) * Φ(v,w)` on `Vec3 × Vec3`
    have hint_prod_Ψ : Integrable (fun vw : Vec3 × Vec3 =>
        (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
          G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) (volume.prod volume) := by
      have hdom := ((hint_ang.const_mul (2 * C * W ^ 2)).mul_prod hint_ang)
      refine hdom.mono' ?_ ?_
      · exact ((((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
          ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))).mul
          hΨ_cont.measurable).aestronglyMeasurable
      · have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
          have hm : MeasurableSet {vw : Vec3 × Vec3 |
              |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
                2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
            measurableSet_le
              (continuous_abs.measurable.comp
                (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
                 ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
              ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
                ((measurable_ang.comp measurable_snd).pow_const (-p)))
          rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
        filter_upwards [hprod_ae] with vw hvw
        rw [Real.norm_eq_abs, abs_mul]
        calc |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| * |Ψ vw|
            ≤ (2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)) * (C * ang vw.1 * ang vw.2) :=
              mul_le_mul hvw (hΨ_bd vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
          _ = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
          _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
    have hint_prod_Φ : Integrable (fun vw : Vec3 × Vec3 =>
        (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
          G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw) (volume.prod volume) := by
      have hdom := ((hint_ang.const_mul (2 * MΦ * W ^ 2)).mul_prod hint_ang)
      refine hdom.mono' ?_ ?_
      · exact ((((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
          ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))).mul
          hΦ_cont.measurable).aestronglyMeasurable
      · have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
          have hm : MeasurableSet {vw : Vec3 × Vec3 |
              |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
                2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
            measurableSet_le
              (continuous_abs.measurable.comp
                (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
                 ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
              ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
                ((measurable_ang.comp measurable_snd).pow_const (-p)))
          rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
        filter_upwards [hprod_ae] with vw hvw
        rw [Real.norm_eq_abs, abs_mul]
        have hle1 : ang vw.1 ^ (-p) ≤ ang vw.1 ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.1) (by linarith)
        have hle2 : ang vw.2 ^ (-p) ≤ ang vw.2 ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.2) (by linarith)
        calc |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| * |Φ vw|
            ≤ (2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)) * MΦ :=
              mul_le_mul hvw (hΦ_le vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
          _ ≤ (2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p)) * MΦ := by
              have hnn1 := Real.rpow_nonneg (ang_pos vw.1).le (-p)
              have hnn2 := Real.rpow_nonneg (ang_pos vw.2).le (-p)
              have hnn1' := Real.rpow_nonneg (ang_pos vw.1).le (1 - p)
              refine mul_le_mul_of_nonneg_right ?_ hMΦ
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2 hnn2
                (mul_nonneg (by positivity) hnn1')
          _ = (2 * MΦ * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by ring
    have hdiff_est : |(∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) -
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w))| ≤
        2 * r / 3 := by
      rw [← integral_prod _ hint_prod_Ψ, ← integral_prod _ hint_prod_Φ,
        ← integral_sub hint_prod_Ψ hint_prod_Φ]
      have hrew : (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw -
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw) =
          (fun vw => (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)) := by ext vw; ring
      rw [hrew]
      let g1 : Vec3 → ℝ := ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => ang v ^ (1 - p))
      have hg1_int : Integrable g1 volume :=
        hint_ang.indicator (measurableSet_le measurable_const continuous_norm.measurable)
      have hint_m1 : Integrable (fun vw : Vec3 × Vec3 => (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        (hg1_int.const_mul (2 * C * W ^ 2)).mul_prod hint_ang
      have hint_m2 : Integrable (fun vw : Vec3 × Vec3 => (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2) (volume.prod volume) :=
        (hint_ang.const_mul (2 * C * W ^ 2)).mul_prod hg1_int
      have hint_m3 : Integrable (fun vw : Vec3 × Vec3 => (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        (hint_ang.const_mul (2 * δ_sw * W ^ 2)).mul_prod hint_ang
      have hint_12 : Integrable (fun vw : Vec3 × Vec3 =>
          (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
          (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2) (volume.prod volume) :=
        hint_m1.add hint_m2
      have hmaj_int : Integrable (fun vw : Vec3 × Vec3 =>
          (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
          (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 +
          (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        hint_12.add hint_m3
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
          |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
            G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
            2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
        have hm : MeasurableSet {vw : Vec3 × Vec3 |
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
          measurableSet_le
            (continuous_abs.measurable.comp
              (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
               ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
            ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
              ((measurable_ang.comp measurable_snd).pow_const (-p)))
        rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
      calc |∫ vw : Vec3 × Vec3, (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw) ∂volume.prod volume|
          ≤ ∫ vw : Vec3 × Vec3, |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)| ∂volume.prod volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ vw : Vec3 × Vec3,
              ((2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
               (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 +
               (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) ∂volume.prod volume := by
            refine integral_mono_ae ?_ hmaj_int ?_
            · have hrew_abs : (fun vw : Vec3 × Vec3 =>
                  |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)|) =
                  (fun vw => |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw -
                    (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw|) := by ext vw; congr 1; ring
              rw [hrew_abs]; exact (hint_prod_Ψ.sub hint_prod_Φ).abs
            · filter_upwards [hprod_ae] with vw hvw
              rw [abs_mul]
              have hstep := mul_le_mul hvw (hdiff_pt vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
              refine le_trans hstep ?_
              have hle1 : ang vw.1 ^ (-p) ≤ ang vw.1 ^ (1 - p) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.1) (by linarith)
              have hle2 : ang vw.2 ^ (-p) ≤ ang vw.2 ^ (1 - p) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.2) (by linarith)
              have ht1 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) *
                  ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang vw.1 * ang vw.2) vw.1 =
                  (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) := by
                by_cases hv : R ≤ ‖vw.1‖
                · have hvm : vw.1 ∈ {v : Vec3 | R ≤ ‖v‖} := hv
                  simp only [g1, Set.indicator_of_mem hvm]
                  calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * (C * ang vw.1 * ang vw.2)
                      = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
                    _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
                · have hvn : vw.1 ∉ {v : Vec3 | R ≤ ‖v‖} := hv
                  simp [g1, Set.indicator_of_notMem hvn]
              have ht2 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) *
                  ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang vw.1 * ang vw.2) vw.2 =
                  (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 := by
                by_cases hw : R ≤ ‖vw.2‖
                · have hwm : vw.2 ∈ {w : Vec3 | R ≤ ‖w‖} := hw
                  simp only [g1, Set.indicator_of_mem hwm]
                  calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * (C * ang vw.1 * ang vw.2)
                      = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
                    _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
                · have hwn : vw.2 ∉ {w : Vec3 | R ≤ ‖w‖} := hw
                  simp [g1, Set.indicator_of_notMem hwn]
              have ht3 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * δ_sw ≤
                  (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by
                have hnn1 := Real.rpow_nonneg (ang_pos vw.1).le (-p)
                have hnn2 := Real.rpow_nonneg (ang_pos vw.2).le (-p)
                have hnn1' := Real.rpow_nonneg (ang_pos vw.1).le (1 - p)
                have hprod_le : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) ≤
                    2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2 hnn2
                    (mul_nonneg (by positivity) hnn1')
                calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * δ_sw
                    ≤ 2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p) * δ_sw :=
                      mul_le_mul_of_nonneg_right hprod_le hδ_sw_pos.le
                  _ = (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by ring
              rw [mul_add, mul_add, ht1, ht2]
              linarith
        _ = 4 * C * W ^ 2 * I1 * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) +
            2 * δ_sw * W ^ 2 * I1 ^ 2 := by
            rw [integral_add hint_12 hint_m3, integral_add hint_m1 hint_m2,
              integral_prod_mul (f := fun v : Vec3 => 2 * C * W ^ 2 * g1 v) (g := fun w : Vec3 => ang w ^ (1 - p)),
              integral_prod_mul (f := fun v : Vec3 => 2 * C * W ^ 2 * ang v ^ (1 - p)) (g := g1),
              integral_prod_mul (f := fun v : Vec3 => 2 * δ_sw * W ^ 2 * ang v ^ (1 - p)) (g := fun w : Vec3 => ang w ^ (1 - p)),
              integral_const_mul, integral_const_mul, integral_const_mul]
            have hg1_eq : ∫ v, g1 v = ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
              integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)
            rw [hg1_eq]
            dsimp only [I1]; ring
        _ ≤ r / 3 + r / 3 := by
            refine add_le_add htail_R ?_
            have h1 : 2 * δ_sw * (W ^ 2 * I1 ^ 2 + 1) = r / 3 := by
              dsimp only [δ_sw]; field_simp; ring
            nlinarith
        _ = 2 * r / 3 := by ring
    have htri : |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)| ≤
        |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w)| +
        2 * r / 3 := by
      have := abs_sub_abs_le_abs_sub
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w))
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w))
      linarith
    rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal htri
  calc (∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            Ψ (v, w)| ∂txMeasure)
      ≤ (∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              Φ (v, w)| ∂txMeasure) + ENNReal.ofReal (2 * r / 3) := by
          refine le_trans (lintegral_mono_ae hpoint) ?_
          rw [lintegral_add_right _ measurable_const, lintegral_const, txMeasure_univ, mul_one]
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (2 * r / 3) := add_le_add (hN n hn) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Fast velocity-only measurability of `Qplus g h` (avoids `whnf` unfolding of `measurable_gain_space`). -/
private lemma measurable_Qplus_vel {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (Qplus g h) := by
  have hm_post : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * (g (vPost p.1.1 p.1.2 p.2.1) * h (wPost p.1.1 p.1.2 p.2.1))) := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => vPost p.1.1 p.1.2 p.2.1) := by
      unfold vPost; fun_prop
    have h3 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => wPost p.1.1 p.1.2 p.2.1) := by
      unfold wPost; fun_prop
    exact h1.mul ((hg.comp h2).mul (hh.comp h3))
  exact (hm_post.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

/-- **Helper C4 (`Qplus_test_conv`):**
Testing `Q⁺(f_n, f_n) - Q⁺(G, G)` against any continuous compactly supported `φ : ℝ³ → ℝ` yields
convergence to `0` in `L¹((0, 1) × 𝕋)` via `collision_exchange_integral` + `vel_double_avg_conv`. -/
lemma Qplus_test_conv
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus3 × Vec3 → ℝ) (G : ℝ → Torus3 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN3D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (havg : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {φ : Vec3 → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ v : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v| ∂txMeasure)
      atTop (nhds 0) := by
  obtain ⟨M, hM_bd⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hφ_le : ∀ v, |φ v| ≤ M' := fun v => by
    by_cases hv : v ∈ tsupport φ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM_bd v hv) (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hM'_nn
  let Ψ : Vec3 × Vec3 → ℝ := fun vw =>
    ‖vw.1 - vw.2‖ * ∫ σ : Sphere2, φ (vPost vw.1 vw.2 σ.1) ∂sphereProb
  have hΨ_cont : Continuous Ψ := by
    have h1 : Continuous (fun vw : Vec3 × Vec3 => ‖vw.1 - vw.2‖) := by fun_prop
    have h2 : Continuous (fun vw : Vec3 × Vec3 => ∫ σ : Sphere2, φ (vPost vw.1 vw.2 σ.1) ∂sphereProb) := by
      refine continuous_of_dominated (bound := fun _ : Sphere2 => M') ?_ ?_ (integrable_const M') ?_
      · intro vw
        exact (hφ_cont.comp (by unfold vPost; fun_prop : Continuous fun σ : Sphere2 => vPost vw.1 vw.2 σ.1)).aestronglyMeasurable
      · intro vw
        filter_upwards with σ
        rw [Real.norm_eq_abs]; exact hφ_le _
      · filter_upwards with σ
        exact hφ_cont.comp (by unfold vPost; fun_prop : Continuous fun vw : Vec3 × Vec3 => vPost vw.1 vw.2 σ.1)
    exact h1.mul h2
  have hΨ_bd : ∀ v w : Vec3, |Ψ (v, w)| ≤ (2 * M') * ang v * ang w := by
    intro v w
    dsimp only [Ψ]
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hsph : |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb| ≤ M' := by
      calc |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb|
          ≤ ∫ σ : Sphere2, |φ (vPost v w σ.1)| ∂sphereProb := abs_integral_le_integral_abs
        _ ≤ ∫ _σ : Sphere2, M' ∂sphereProb :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const M') (Eventually.of_forall fun σ => hφ_le _)
        _ = M' := by rw [integral_const, smul_eq_mul, Measure.real, measure_univ]; norm_num
    calc ‖v - w‖ * |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb|
        ≤ (2 * ang v * ang w) * M' :=
          mul_le_mul (norm_sub_le_two_ang_mul v w) hsph (abs_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (ang_pos v).le) (ang_pos w).le)
      _ = (2 * M') * ang v * ang w := by ring
  have hlim_Ψ := vel_double_avg_conv hp hW fn G hfn_meas hG_meas hfn_nn hfn_bd hG_bd havg
    hΨ_cont (by positivity) hΨ_bd
  -- Helper: for any `h ≥ 0` with `weightedSupENNVel p h ≤ ofReal W`, `∫ Qplus h h * φ = ∫∫ h v * h w * Ψ (v, w)`
  have hQ_eq_double : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫ v : Vec3, Qplus h h v * φ v) = ∫ v : Vec3, ∫ w : Vec3, h v * h w * Ψ (v, w) := by
    intro h hh_m hh_nn hh_bd
    have h1_le_ang2 : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := fun v => by
      have ha := one_le_ang v
      rw [abs_one, one_mul]; nlinarith
    have hφ_le_ang2 : ∀ v : Vec3, |φ v| ≤ M' * ang v ^ 2 := fun v => by
      have ha2 : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
      calc |φ v| ≤ M' := hφ_le v
        _ ≤ M' * ang v ^ 2 := by nlinarith [hM'_nn, ha2]
    have hquad_fin : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure) < ⊤ := by
      have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
        lintegral_ang_rpow_neg_lt_top (by linarith)
      obtain ⟨hloss, _⟩ := collision_quad_lintegral_le hp hW hW zero_le_one
        hh_m hh_m measurable_const hh_nn hh_nn hh_bd hh_bd h1_le_ang2
      have hle' : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure) ≤
          ENNReal.ofReal (2 * 1 * W * W) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
        simpa only [abs_one, mul_one] using hloss
      exact lt_of_le_of_lt hle'
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp)
    have hint_pre : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))) collMeasure := by
      have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
          unfold vPost; fun_prop
        exact h1.mul (((hh_m.comp measurable_fst.fst).mul (hh_m.comp measurable_fst.snd)).mul
          (hφ_cont.measurable.comp h2))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hle : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ‖‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))‖ₑ ∂collMeasure) ≤
          ENNReal.ofReal M' * ∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun q => ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs,
          ← ENNReal.ofReal_mul hM'_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul,
          abs_of_nonneg (mul_nonneg (hh_nn _) (hh_nn _))]
        have := mul_le_mul_of_nonneg_left (hφ_le (vPost q.1.1 q.1.2 q.2.1))
          (mul_nonneg (norm_nonneg (q.1.1 - q.1.2)) (mul_nonneg (hh_nn q.1.1) (hh_nn q.1.2)))
        linarith
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hquad_fin)
    have hint_post : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1)) collMeasure := by
      have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1)) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
          unfold vPost; fun_prop
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by
          unfold wPost; fun_prop
        exact h1.mul (((hh_m.comp h2).mul (hh_m.comp h3)).mul (hφ_cont.measurable.comp measurable_fst.fst))
      obtain ⟨hdom, _, _, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
        hh_m hh_m hφ_cont.measurable hh_nn hh_nn hh_bd hh_bd hφ_le_ang2
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul,
        abs_of_nonneg (mul_nonneg (hh_nn _) (hh_nn _))]
      linarith
    have hexch := collision_exchange_integral
      (H := fun v _ v' w' => h v' * h w' * φ v)
      (((hh_m.comp measurable_snd.fst).mul (hh_m.comp measurable_snd.snd)).mul
        (hφ_cont.measurable.comp measurable_fst.fst))
      hint_post
    have hL : (∫ v : Vec3, Qplus h h v * φ v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1) ∂collMeasure := by
      rw [integral_prod _ hint_post, integral_prod _ hint_post.integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      unfold Qplus
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      calc (∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb) * φ v
          = ∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) * φ v ∂sphereProb :=
            (integral_mul_const (φ v) _).symm
        _ = ∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1) * φ v) ∂sphereProb :=
            integral_congr_ae (Eventually.of_forall fun σ => by ring)
    have hR : (∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1)) ∂collMeasure) =
        ∫ v : Vec3, ∫ w : Vec3, h v * h w * Ψ (v, w) := by
      rw [integral_prod _ hint_pre, integral_prod _ hint_pre.integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [Ψ]
      have hrew : (fun σ : Sphere2 => ‖v - w‖ * (h v * h w * φ (vPost v w σ.1))) =
          (fun σ => (h v * h w * ‖v - w‖) * φ (vPost v w σ.1)) := by ext σ; ring
      rw [hrew, integral_const_mul]; ring
    rw [hL, hexch, hR]
  -- Match the `tx`-integrands a.e. using `hQ_eq_double`
  have hfn_ae_ws : ∀ n, ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      weightedSupENNVel p (fun u => fn n tx.1 (tx.2, u)) ≤ ENNReal.ofReal W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus3 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
        (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus3) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus3) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with tx htx
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [htx] with v hv
    rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
    exact ENNReal.ofReal_le_ofReal hv
  refine hlim_Ψ.congr fun n => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hfn_ae_ws n] with tx htx
  have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
    (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
    hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
    essSup_le_of_ae_le _ (Eventually.of_forall fun v => by
      dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, v)).1]
      exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, v)).2)
  have hQ_fn := hQ_eq_double _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx
  have hQ_G := hQ_eq_double _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws
  have hφ_le_ang2 : ∀ v : Vec3, |φ v| ≤ M' * ang v ^ 2 := fun v => by
    have ha2 : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
    calc |φ v| ≤ M' := hφ_le v
      _ ≤ M' * ang v ^ 2 := by nlinarith [hM'_nn, ha2]
  have hIp_lt : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  have hint_Qfn : Integrable (fun v : Vec3 => Qplus (fun u => fn n tx.1 (tx.2, u))
      (fun u => fn n tx.1 (tx.2, u)) v * φ v) volume := by
    obtain ⟨_, _, hlint_gain, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
      hfn_m hfn_m hφ_cont.measurable (fun u => hfn_nn n tx.1 (tx.2, u))
      (fun u => hfn_nn n tx.1 (tx.2, u)) htx htx hφ_le_ang2
    have hQm : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
      measurable_Qplus_vel hfn_m hfn_m
    refine ⟨(hQm.mul hφ_cont.measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : (∫⁻ v : Vec3, ‖Qplus (fun u => fn n tx.1 (tx.2, u))
          (fun u => fn n tx.1 (tx.2, u)) v * φ v‖ₑ) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (|φ v| * Qplus (fun u => fn n tx.1 (tx.2, u))
          (fun u => fn n tx.1 (tx.2, u)) v) := by
      refine lintegral_mono fun v => ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_mul]
      have hQnn : 0 ≤ Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v := by
        unfold Qplus; exact integral_nonneg fun _ => integral_nonneg fun _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hfn_nn _ _ _) (hfn_nn _ _ _))
      rw [abs_of_nonneg hQnn, mul_comm]
    exact lt_of_le_of_lt (le_trans hle hlint_gain)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp_lt) hIp_lt)
  have hint_QG : Integrable (fun v : Vec3 => Qplus (fun u => G tx.1 (tx.2, u))
      (fun u => G tx.1 (tx.2, u)) v * φ v) volume := by
    obtain ⟨_, _, hlint_gain, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
      hG_m hG_m hφ_cont.measurable (fun u => (hG_bd tx.1 (tx.2, u)).1)
      (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws hG_ws hφ_le_ang2
    have hQm : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
      measurable_Qplus_vel hG_m hG_m
    refine ⟨(hQm.mul hφ_cont.measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : (∫⁻ v : Vec3, ‖Qplus (fun u => G tx.1 (tx.2, u))
          (fun u => G tx.1 (tx.2, u)) v * φ v‖ₑ) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (|φ v| * Qplus (fun u => G tx.1 (tx.2, u))
          (fun u => G tx.1 (tx.2, u)) v) := by
      refine lintegral_mono fun v => ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_mul]
      have hQnn : 0 ≤ Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v := by
        unfold Qplus; exact integral_nonneg fun _ => integral_nonneg fun _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hG_bd _ _).1 (hG_bd _ _).1)
      rw [abs_of_nonneg hQnn, mul_comm]
    exact lt_of_le_of_lt (le_trans hle hlint_gain)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp_lt) hIp_lt)
  have hint_prod_fn : Integrable (fun vw : Vec3 × Vec3 =>
      fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * Ψ vw) (volume.prod volume) := by
    have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
      have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
      rw [h1]; exact integrable_ang_rpow_neg (by linarith)
    refine ((hint_ang.const_mul (2 * M' * W ^ 2)).mul_prod hint_ang).mono' ?_ ?_
    · exact (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).mul
        hΨ_cont.measurable).aestronglyMeasurable
    · have hfn_ae_v : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
        filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
          (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |fn n tx.1 (tx.2, u)|))] with v hv
        have h2 := le_trans hv htx
        rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
          ang vw.1 ^ p * fn n tx.1 (tx.2, vw.1) ≤ W ∧ ang vw.2 ^ p * fn n tx.1 (tx.2, vw.2) ≤ W :=
        (Measure.quasiMeasurePreserving_fst.ae hfn_ae_v).and (Measure.quasiMeasurePreserving_snd.ae hfn_ae_v)
      filter_upwards [hprod_ae] with vw ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hfn_nn n tx.1 (tx.2, vw.1)) (hfn_nn n tx.1 (tx.2, vw.2)))]
      have hfn_v : fn n tx.1 (tx.2, vw.1) ≤ W * ang vw.1 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.1) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, vw.1)) (ang vw.1 ^ p)]
      have hfn_w : fn n tx.1 (tx.2, vw.2) ≤ W * ang vw.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.2).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.2) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, vw.2)) (ang vw.2 ^ p)]
      have hpow : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
        rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (ang_pos v)]; congr 1; ring
      have hnn1 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.1).le (-p))
      have hnn2 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.2).le (-p))
      calc fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * |Ψ vw|
          ≤ (W * ang vw.1 ^ (-p)) * (W * ang vw.2 ^ (-p)) * ((2 * M') * ang vw.1 * ang vw.2) :=
            mul_le_mul (mul_le_mul hfn_v hfn_w (hfn_nn n tx.1 (tx.2, vw.2)) hnn1)
              (hΨ_bd vw.1 vw.2) (abs_nonneg _) (mul_nonneg hnn1 hnn2)
        _ = (2 * M' * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
        _ = (2 * M' * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow, hpow]
  have hint_prod_G : Integrable (fun vw : Vec3 × Vec3 =>
      G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * Ψ vw) (volume.prod volume) := by
    have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
      have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
      rw [h1]; exact integrable_ang_rpow_neg (by linarith)
    refine ((hint_ang.const_mul (2 * M' * W ^ 2)).mul_prod hint_ang).mono' ?_ ?_
    · exact (((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd)).mul
        hΨ_cont.measurable).aestronglyMeasurable
    · filter_upwards with vw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hG_bd tx.1 (tx.2, vw.1)).1 (hG_bd tx.1 (tx.2, vw.2)).1)]
      have hG_v : G tx.1 (tx.2, vw.1) ≤ W * ang vw.1 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.1) p)]
        linarith [mul_comm (G tx.1 (tx.2, vw.1)) (ang vw.1 ^ p), (hG_bd tx.1 (tx.2, vw.1)).2]
      have hG_w : G tx.1 (tx.2, vw.2) ≤ W * ang vw.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.2).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.2) p)]
        linarith [mul_comm (G tx.1 (tx.2, vw.2)) (ang vw.2 ^ p), (hG_bd tx.1 (tx.2, vw.2)).2]
      have hpow : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
        rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (ang_pos v)]; congr 1; ring
      have hnn1 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.1).le (-p))
      have hnn2 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.2).le (-p))
      calc G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * |Ψ vw|
          ≤ (W * ang vw.1 ^ (-p)) * (W * ang vw.2 ^ (-p)) * ((2 * M') * ang vw.1 * ang vw.2) :=
            mul_le_mul (mul_le_mul hG_v hG_w (hG_bd tx.1 (tx.2, vw.2)).1 hnn1)
              (hΨ_bd vw.1 vw.2) (abs_nonneg _) (mul_nonneg hnn1 hnn2)
        _ = (2 * M' * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
        _ = (2 * M' * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow, hpow]
  have heq : (∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) =
      (∫ v : Vec3,
        (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
         Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v) := by
    have hL : (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) =
        (∫ v : Vec3, ∫ w : Vec3, fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) * Ψ (v, w)) -
        (∫ v : Vec3, ∫ w : Vec3, G tx.1 (tx.2, v) * G tx.1 (tx.2, w) * Ψ (v, w)) := by
      have hsub_eq : (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) =
          (fun vw => fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * Ψ vw -
            G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * Ψ vw) := by ext vw; ring
      have hint_diff : Integrable (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) (volume.prod volume) := by
        rw [hsub_eq]; exact hint_prod_fn.sub hint_prod_G
      rw [← integral_prod _ hint_diff, ← integral_prod _ hint_prod_fn, ← integral_prod _ hint_prod_G,
        hsub_eq, integral_sub hint_prod_fn hint_prod_G]
    have hR : (∫ v : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v) =
        (∫ v : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v * φ v) -
        (∫ v : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v * φ v) := by
      rw [← integral_sub hint_Qfn hint_QG]; congr 1; ext v; ring
    rw [hL, hR, hQ_fn, hQ_G]
  rw [heq]

/-- **Helper D1 (`Qplus_tail_bound_of_Z4`):**
Pointwise decay `0 ≤ Qplus h h v ≤ C_Q ⟨v⟩^{1 - p}` from `ZhuGainLossZ4` whenever `h ≥ 0` has
`weightedSupENNVel p h ≤ ofReal W`. -/
lemma Qplus_tail_bound_of_Z4
    (hZ4 : ZhuGainLossZ4) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧
      ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
        weightedSupENNVel p h ≤ ENNReal.ofReal W →
        ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ * ang v ^ (1 - p) := by
  obtain ⟨η, Cp, hη0, hη1, hCp, hZ4_est⟩ := hZ4 p hp
  have hint_ang : Integrable (fun w : Vec3 => ang w ^ (1 - p)) volume := by
    have h1 : (fun w : Vec3 => ang w ^ (1 - p)) = (fun w : Vec3 => ang w ^ (-(p - 1))) := by
      ext w; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let I1 : ℝ := ∫ w : Vec3, ang w ^ (1 - p)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let CQ : ℝ := 2 * W ^ 2 * (1 + Cp) * I1
  refine ⟨CQ, by positivity, fun h hh_m hh_nn hh_bd v => ?_⟩
  have hQ_nn : 0 ≤ Qplus h h v := by
    unfold Qplus
    exact integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hh_nn _) (hh_nn _))
  refine ⟨hQ_nn, ?_⟩
  have hws_lt : weightedSupENNVel p h < ⊤ := lt_of_le_of_lt hh_bd ENNReal.ofReal_lt_top
  have hnorm_le : weightedNormVel p h ≤ W := by
    unfold weightedNormVel
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_bd
    rwa [ENNReal.toReal_ofReal hW] at this
  have hnorm_nn : 0 ≤ weightedNormVel p h := ENNReal.toReal_nonneg
  have hZ4_v := hZ4_est h hh_m hh_nn hws_lt v
  have hh_ae : ∀ᵐ w : Vec3 ∂volume, h w ≤ W * ang w ^ (-p) := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|))] with w hw
    have h2 := le_trans hw hh_bd
    rw [abs_of_nonneg (hh_nn w)] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
    linarith [mul_comm (h w) (ang w ^ p)]
  have hpow : ∀ w : Vec3, ang w ^ (-p) * ang w = ang w ^ (1 - p) := fun w => by
    rw [show ang w ^ (-p) * ang w = ang w ^ (-p) * ang w ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (ang_pos w)]; congr 1; ring
  have hnu_bd : nu h v ≤ 2 * W * I1 * ang v := by
    unfold nu
    calc ∫ w : Vec3, ‖v - w‖ * h w
        ≤ ∫ w : Vec3, (2 * W * ang v) * ang w ^ (1 - p) := by
          refine integral_mono_ae ?_ (hint_ang.const_mul (2 * W * ang v)) ?_
          · refine (hint_ang.const_mul (2 * W * ang v)).mono'
              (((continuous_const.sub continuous_id).norm.measurable).mul hh_m).aestronglyMeasurable ?_
            filter_upwards [hh_ae] with w hw
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh_nn w))]
            calc ‖v - w‖ * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                  mul_le_mul (norm_sub_le_two_ang_mul v w) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
              _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
              _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
          · filter_upwards [hh_ae] with w hw
            calc ‖v - w‖ * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                  mul_le_mul (norm_sub_le_two_ang_mul v w) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
              _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
              _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
      _ = 2 * W * I1 * ang v := by rw [integral_const_mul]; dsimp only [I1]; ring
  have hsec_bd : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w) ≤ 2 * W * I1 * ang v := by
    have hint_full : Integrable (fun w : Vec3 => |w 0 - v 0| * h w) volume := by
      refine (hint_ang.const_mul (2 * W * ang v)).mono' ?_ ?_
      · exact ((continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub continuous_const)).measurable.mul hh_m).aestronglyMeasurable
      · filter_upwards [hh_ae] with w hw
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hh_nn w))]
        have h0 : |w 0 - v 0| ≤ ‖v - w‖ := by
          rw [abs_sub_comm]
          have hcomp : |v 0 - w 0| = ‖(v - w) 0‖ := by simp [Real.norm_eq_abs]
          rw [hcomp]; exact PiLp.norm_apply_le (v - w) 0
        calc |w 0 - v 0| * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
              mul_le_mul (le_trans h0 (norm_sub_le_two_ang_mul v w)) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
          _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
          _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
    calc ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w
        ≤ ∫ w : Vec3, |w 0 - v 0| * h w :=
          setIntegral_le_integral hint_full (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hh_nn w))
      _ ≤ ∫ w : Vec3, (2 * W * ang v) * ang w ^ (1 - p) := by
          refine integral_mono_ae hint_full (hint_ang.const_mul (2 * W * ang v)) ?_
          filter_upwards [hh_ae] with w hw
          have h0 : |w 0 - v 0| ≤ ‖v - w‖ := by
            rw [abs_sub_comm]
            have hcomp : |v 0 - w 0| = ‖(v - w) 0‖ := by simp [Real.norm_eq_abs]
            rw [hcomp]; exact PiLp.norm_apply_le (v - w) 0
          calc |w 0 - v 0| * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                mul_le_mul (le_trans h0 (norm_sub_le_two_ang_mul v w)) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
            _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
            _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
      _ = 2 * W * I1 * ang v := by rw [integral_const_mul]; dsimp only [I1]; ring
  have h1 : ang v ^ p * Qplus h h v ≤ CQ * ang v := by
    have hnu_nn : 0 ≤ nu h v := by unfold nu; exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hh_nn w)
    have hsec_nn : 0 ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w :=
      integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hh_nn w)
    have hbr : (1 - η) * nu h v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w ≤
        (1 + Cp) * (2 * W * I1 * ang v) := by
      have h1m : 1 - η ≤ 1 := by linarith
      have h1mp : 0 ≤ 1 - η := by linarith
      nlinarith
    calc ang v ^ p * Qplus h h v
        ≤ weightedNormVel p h * ((1 - η) * nu h v +
            Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w) := hZ4_v
      _ ≤ W * ((1 + Cp) * (2 * W * I1 * ang v)) :=
          mul_le_mul hnorm_le hbr (add_nonneg (mul_nonneg (by linarith) hnu_nn) (mul_nonneg hCp.le hsec_nn)) hW
      _ = CQ * ang v := by dsimp only [CQ]; ring
  have hang_pos : 0 < ang v := ang_pos v
  have hpow_div : ang v * ang v ^ (-p) = ang v ^ (1 - p) := by
    rw [show ang v * ang v ^ (-p) = ang v ^ (1 : ℝ) * ang v ^ (-p) by rw [Real.rpow_one],
      ← Real.rpow_add hang_pos, ← sub_eq_add_neg]
  have h2 : Qplus h h v ≤ CQ * ang v * ang v ^ (-p) := by
    rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
    linarith [mul_comm (Qplus h h v) (ang v ^ p)]
  calc Qplus h h v ≤ CQ * ang v * ang v ^ (-p) := h2
    _ = CQ * (ang v * ang v ^ (-p)) := by ring
    _ = CQ * ang v ^ (1 - p) := by rw [hpow_div]

/-- Standalone mollification error bound for `Q⁺(h, h)` on `B(0, R)` via `BDGainCompactness`
and `|a| ≤ δ/2 + a² / (2δ)` (extracted from `Qplus_L1_conv_of_BD` for fast elaboration). -/
private lemma Qplus_mollify_err_le
    {p W CQ CBD KW R δ : ℝ} (hp : 6 < p) (hCQ_nn : 0 ≤ CQ) (hCBD_pos : 0 < CBD)
    (hKW_nn : 0 ≤ KW) (_hR : 0 < R) (hδ : 0 < δ)
    (hBD_est : ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) < ⊤ →
      ∀ u : Vec3,
        (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + u) - Qplus g g v) ^ 2)) ≤
          ENNReal.ofReal (CBD * ‖u‖ ^ 2) *
            (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) ^ 2)
    (hCQ_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ * ang v ^ (1 - p))
    (hL2_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ≤ ENNReal.ofReal KW)
    (h : Vec3 → ℝ) (hh_m : Measurable h) (hh_nn : ∀ v, 0 ≤ h v)
    (hh_bd : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    let b : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, half_pos hδ, by linarith⟩
    let ρ : Vec3 → ℝ := b.normed volume
    (∫⁻ v in Metric.closedBall (0 : Vec3) R,
      ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v|) ≤
      ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
  intro b ρ
  have hρ_meas : Measurable ρ := b.continuous_normed.measurable
  have hρ_nn : ∀ u : Vec3, 0 ≤ ρ u := fun u =>
    div_nonneg b.nonneg (integral_nonneg fun _ => b.nonneg)
  have hρ_int1 : ∫ u : Vec3, ρ u = 1 := b.integral_normed
  have hρ_supp : ∀ u : Vec3, δ ≤ ‖u‖ → ρ u = 0 := fun u hu => by
    by_contra hne
    have hmem : u ∈ Function.support ρ := hne
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    linarith
  have hQ_meas : Measurable (Qplus h h) := measurable_Qplus_vel hh_m hh_m
  have hQ_le_CQ : ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ := fun v => by
    have ⟨h1, h2⟩ := hCQ_bd h hh_m hh_nn hh_bd v
    have hle1 : ang v ^ (1 - p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
    exact ⟨h1, le_trans h2 (by nlinarith)⟩
  have hρ_int : Integrable ρ volume :=
    b.continuous_normed.integrable_of_hasCompactSupport
      (by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) δ) ?_
        rw [b.support_normed_eq]; exact Metric.ball_subset_closedBall)
  have hshift_eq : ∀ v : Vec3,
      (∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v =
      ∫ u : Vec3, ρ u * (Qplus h h (v - u) - Qplus h h v) := by
    intro v
    have h1 : (∫ w : Vec3, Qplus h h w * ρ (v - w)) = ∫ u : Vec3, ρ u * Qplus h h (v - u) := by
      have hchg := integral_sub_left_eq_self (fun u : Vec3 => Qplus h h (v - u) * ρ u) volume v
      have hcomm : (∫ u : Vec3, Qplus h h (v - u) * ρ u) = ∫ u : Vec3, ρ u * Qplus h h (v - u) :=
        integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
      have hcancel : (∫ w : Vec3, Qplus h h (v - (v - w)) * ρ (v - w)) =
          ∫ w : Vec3, Qplus h h w * ρ (v - w) :=
        integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [sub_sub_cancel])
      exact hcancel.symm.trans (hchg.trans hcomm)
    have hint1 : Integrable (fun u : Vec3 => ρ u * Qplus h h (v - u)) volume :=
      (hρ_int.const_mul CQ).mono'
        (hρ_meas.mul (hQ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn u) (hQ_le_CQ _).1)]
          nlinarith [hρ_nn u, (hQ_le_CQ (v - u)).2])
    have hint2 : Integrable (fun u : Vec3 => ρ u * Qplus h h v) volume := hρ_int.mul_const _
    rw [h1]
    have h2 : Qplus h h v = ∫ u : Vec3, ρ u * Qplus h h v := by
      rw [integral_mul_const, hρ_int1, one_mul]
    conv_lhs => rw [h2]
    rw [← integral_sub hint1 hint2]
    congr 1; ext u; ring
  have hstep1 : ∀ v : Vec3,
      ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v| ≤
      ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) := by
    intro v
    rw [hshift_eq v]
    have hint_abs : Integrable (fun u : Vec3 => ρ u * |Qplus h h (v - u) - Qplus h h v|) volume :=
      (hρ_int.const_mul (2 * CQ)).mono'
        (hρ_meas.mul (continuous_abs.measurable.comp
          ((hQ_meas.comp (measurable_const.sub measurable_id)).sub measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn u) (abs_nonneg _))]
          have hdiff : |Qplus h h (v - u) - Qplus h h v| ≤ 2 * CQ := by
            rw [abs_le]
            exact ⟨by linarith [(hQ_le_CQ (v - u)).1, (hQ_le_CQ v).2],
                   by linarith [(hQ_le_CQ (v - u)).2, (hQ_le_CQ v).1]⟩
          nlinarith [hρ_nn u])
    calc ENNReal.ofReal |∫ u : Vec3, ρ u * (Qplus h h (v - u) - Qplus h h v)|
        ≤ ENNReal.ofReal (∫ u : Vec3, |ρ u * (Qplus h h (v - u) - Qplus h h v)|) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ENNReal.ofReal (∫ u : Vec3, ρ u * |Qplus h h (v - u) - Qplus h h v|) := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hρ_nn u)]
      _ = ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) :=
          ofReal_integral_eq_lintegral_ofReal hint_abs
            (Eventually.of_forall fun u => mul_nonneg (hρ_nn u) (abs_nonneg _))
  have htonelli : (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|)) =
      ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
        ∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| := by
    have hm2 : Measurable (fun vu : Vec3 × Vec3 =>
        ENNReal.ofReal (ρ vu.2 * |Qplus h h (vu.1 - vu.2) - Qplus h h vu.1|)) :=
      ENNReal.measurable_ofReal.comp ((hρ_meas.comp measurable_snd).mul
        (continuous_abs.measurable.comp ((hQ_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hQ_meas.comp measurable_fst))))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ENNReal.ofReal_mul (hρ_nn u)
  have hslice_u : ∀ u : Vec3,
      ENNReal.ofReal (ρ u) *
        (∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v|) ≤
      ENNReal.ofReal (ρ u) *
        ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
    intro u
    by_cases hu : ‖u‖ < δ
    · refine mul_le_mul_right ?_ _
      have hpt : ∀ v : Vec3,
          ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| ≤
          ENNReal.ofReal (δ / 2) +
            ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2) := by
        intro v
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show v + (-u) = v - u by abel]
        have hsq : 0 ≤ (δ - |Qplus h h (v - u) - Qplus h h v|) ^ 2 := sq_nonneg _
        have h2 : |Qplus h h (v - u) - Qplus h h v| ^ 2 = (Qplus h h (v - u) - Qplus h h v) ^ 2 :=
          sq_abs _
        have h3 : 2 * δ * |Qplus h h (v - u) - Qplus h h v| ≤
            δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2 := by nlinarith
        have h4 : |Qplus h h (v - u) - Qplus h h v| ≤
            (δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2) / (2 * δ) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h5 : (δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2) / (2 * δ) =
            δ / 2 + 1 / (2 * δ) * (Qplus h h (v - u) - Qplus h h v) ^ 2 := by field_simp
        linarith
      have hBD_u := hBD_est h hh_m hh_nn
        (lt_of_le_of_lt (hL2_bd h hh_m hh_nn hh_bd) ENNReal.ofReal_lt_top) (-u)
      have hBD_le : (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) ≤
          ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
        refine le_trans hBD_u ?_
        have h1 : ENNReal.ofReal (CBD * ‖-u‖ ^ 2) ≤ ENNReal.ofReal (CBD * δ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) 2) hCBD_pos.le
        have h2 : (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ^ 2 ≤
            ENNReal.ofReal KW ^ 2 := by gcongr; exact hL2_bd h hh_m hh_nn hh_bd
        calc ENNReal.ofReal (CBD * ‖-u‖ ^ 2) * (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ^ 2
            ≤ ENNReal.ofReal (CBD * δ ^ 2) * ENNReal.ofReal KW ^ 2 := mul_le_mul' h1 h2
          _ = ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
              rw [sq (ENNReal.ofReal KW), ← ENNReal.ofReal_mul hKW_nn,
                ← ENNReal.ofReal_mul (by positivity), ← sq KW]
      calc (∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v|)
          ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
              (ENNReal.ofReal (δ / 2) +
                ENNReal.ofReal (1 / (2 * δ)) *
                  ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (δ / 2) * volume (Metric.closedBall (0 : Vec3) R) +
            ENNReal.ofReal (1 / (2 * δ)) *
              ∫⁻ v in Metric.closedBall (0 : Vec3) R,
                ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2) := by
            rw [lintegral_add_left measurable_const, lintegral_const,
              Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (δ / 2) * ENNReal.ofReal (volume (Metric.closedBall (0 : Vec3) R)).toReal +
            ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)]
            · have hBD_univ : (∫⁻ v in (Set.univ : Set Vec3),
                  ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) ≤
                  ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
                rwa [setLIntegral_univ]
              exact mul_le_mul_right (le_trans (lintegral_mono_set (Set.subset_univ _)) hBD_univ) _
        _ = ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp
    · push Not at hu
      rw [hρ_supp u hu, ENNReal.ofReal_zero, zero_mul, zero_mul]
  calc (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v|)
      ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) :=
        lintegral_mono hstep1
    _ = ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
          ∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| :=
        htonelli
    _ ≤ ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
          ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) :=
        lintegral_mono hslice_u
    _ = (∫⁻ u : Vec3, ENNReal.ofReal (ρ u)) *
          ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp b.continuous_normed.measurable)
    _ = ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn), hρ_int1,
          ENNReal.ofReal_one, one_mul]

/-- Measurability of the mollified difference of `Q⁺` as a function of `((t, x), v)`. -/
private lemma measurable_Qplus_diff_moll
    {f g : ℝ → Torus3 × Vec3 → ℝ} {ρ : Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hρ : Measurable ρ) :
    Measurable (fun q : (ℝ × Torus3) × Vec3 =>
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => f q.1.1 (q.1.2, u)) (fun u => f q.1.1 (q.1.2, u)) w -
         Qplus (fun u => g q.1.1 (q.1.2, u)) (fun u => g q.1.1 (q.1.2, u)) w) *
          ρ (q.2 - w)|) := by
  have hm_Q : ∀ {h : ℝ → Torus3 × Vec3 → ℝ}, Measurable (Function.uncurry h) →
      Measurable (fun q : ((ℝ × Torus3) × Vec3) × Vec3 =>
        Qplus (fun u => h q.1.1.1 (q.1.1.2, u)) (fun u => h q.1.1.1 (q.1.1.2, u)) q.2) := by
    intro h hh
    have hm_post : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
        ‖p.1.1.2 - p.1.2‖ *
          (h p.1.1.1.1.1 (p.1.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
           h p.1.1.1.1.1 (p.1.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) := by
      have h1 : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          ‖p.1.1.2 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          vPost p.1.1.2 p.1.2 p.2.1) := by unfold vPost; fun_prop
      have h3 : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          wPost p.1.1.2 p.1.2 p.2.1) := by unfold wPost; fun_prop
      have ht : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          p.1.1.1.1.1) := measurable_fst.fst.fst.fst.fst
      have hx : Measurable (fun p : ((((ℝ × Torus3) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          p.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
      exact h1.mul ((hh.comp (ht.prodMk (hx.prodMk h2))).mul (hh.comp (ht.prodMk (hx.prodMk h3))))
    exact (hm_post.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hQm1 : Measurable (fun q : ((ℝ × Torus3) × Vec3) × Vec3 =>
      (Qplus (fun u => f q.1.1.1 (q.1.1.2, u)) (fun u => f q.1.1.1 (q.1.1.2, u)) q.2 -
       Qplus (fun u => g q.1.1.1 (q.1.1.2, u)) (fun u => g q.1.1.1 (q.1.1.2, u)) q.2) *
        ρ (q.1.2 - q.2)) :=
    ((hm_Q hf).sub (hm_Q hg)).mul (hρ.comp (measurable_fst.snd.sub measurable_snd))
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    hQm1.stronglyMeasurable.integral_prod_right'.measurable)

/-- **Helper D2 (`Qplus_L1_conv_of_BD`):**
Using `BDGainCompactness`, `ZhuGainLossZ4` (tail decay), and `Qplus_test_conv` (mollified
convergence), `Q⁺(f_n, f_n) → Q⁺(G, G)` strongly in `L¹((0, 1) × 𝕋 × ℝ³)`. -/
lemma Qplus_L1_conv_of_BD
    (hZ4 : ZhuGainLossZ4) (hBD : BDGainCompactness)
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus3 × Vec3 → ℝ) (G : ℝ → Torus3 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN3D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (hQ_test : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus3,
          ENNReal.ofReal |∫ v : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v| ∂txMeasure)
        atTop (nhds 0)) :
    Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus3 × Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0) := by
  obtain ⟨CQ, hCQ_nn, hCQ_bd⟩ := Qplus_tail_bound_of_Z4 hZ4 hp hW
  obtain ⟨CBD, hCBD_pos, hBD_est⟩ := hBD
  -- Uniform bound `KW` on `∫ (1 + ‖v‖)^4 h(v)^2 dv` whenever `weightedSupENNVel p h ≤ ofReal W`
  have hint_bd2 : Integrable (fun v : Vec3 => ang v ^ (4 - 2 * p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (4 - 2 * p)) = (fun v : Vec3 => ang v ^ (-(2 * p - 4))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let KW : ℝ := 16 * W ^ 2 * ∫ v : Vec3, ang v ^ (4 - 2 * p)
  have hKW_nn : 0 ≤ KW := mul_nonneg (by positivity)
    (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  have hL2_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ≤ ENNReal.ofReal KW := by
    intro h hh_m hh_nn hh_bd
    have hh_ae : ∀ᵐ v : Vec3 ∂volume, h v ≤ W * ang v ^ (-p) := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|))] with v hv
      have h2 := le_trans hv hh_bd
      rw [abs_of_nonneg (hh_nn v)] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff hW).mp h2
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
      linarith [mul_comm (h v) (ang v ^ p)]
    have h1p_le : ∀ v : Vec3, (1 + ‖v‖) ^ 4 ≤ 16 * ang v ^ (4 : ℝ) := fun v => by
      have h1 : 1 + ‖v‖ ≤ 2 * ang v := by
        have ha1 : 1 ≤ ang v := one_le_ang v
        have ha2 : ‖v‖ ≤ ang v := by
          unfold ang angR
          have : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
          calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
            _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt this
        linarith
      have h4 : (1 + ‖v‖) ^ 4 ≤ (2 * ang v) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have hr : (2 * ang v) ^ 4 = 16 * ang v ^ (4 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hr] at h4; exact h4
    calc (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2))
        ≤ ∫⁻ v : Vec3, ENNReal.ofReal (16 * W ^ 2 * ang v ^ (4 - 2 * p)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hh_ae] with v hv
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : h v ^ 2 ≤ W ^ 2 * ang v ^ (-(2 * p)) := by
            have h1 : h v ^ 2 ≤ (W * ang v ^ (-p)) ^ 2 := pow_le_pow_left₀ (hh_nn v) hv 2
            have h2 : (ang v ^ (-p)) ^ 2 = ang v ^ (-(2 * p)) := by
              rw [← Real.rpow_natCast (ang v ^ (-p)) 2, ← Real.rpow_mul (ang_pos v).le]
              congr 1; ring
            rw [mul_pow, h2] at h1; exact h1
          have hpow : ang v ^ (4 : ℝ) * ang v ^ (-(2 * p)) = ang v ^ (4 - 2 * p) := by
            rw [← Real.rpow_add (ang_pos v), ← sub_eq_add_neg]
          calc (1 + ‖v‖) ^ 4 * h v ^ 2
              ≤ (16 * ang v ^ (4 : ℝ)) * (W ^ 2 * ang v ^ (-(2 * p))) :=
                mul_le_mul (h1p_le v) hsq (sq_nonneg _)
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg (ang_pos v).le _))
            _ = 16 * W ^ 2 * (ang v ^ (4 : ℝ) * ang v ^ (-(2 * p))) := by ring
            _ = 16 * W ^ 2 * ang v ^ (4 - 2 * p) := by rw [hpow]
      _ = ENNReal.ofReal (∫ v : Vec3, 16 * W ^ 2 * ang v ^ (4 - 2 * p)) :=
          ofReal_integral_eq_lintegral_ofReal (hint_bd2.const_mul (16 * W ^ 2))
            (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)) |>.symm
      _ = ENNReal.ofReal KW := by rw [integral_const_mul]
  -- Helper: a.e. weighted sup bound on `(t, x)` slices of `fn n`
  have hfn_ae_ws : ∀ n, ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      weightedSupENNVel p (fun u => fn n tx.1 (tx.2, u)) ≤ ENNReal.ofReal W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus3 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus3 × Vec3)))
        (f := fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus3) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus3) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus3 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with tx htx
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [htx] with v hv
    rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
    exact ENNReal.ofReal_le_ofReal hv
  -- Now prove `L¹(stMeasure)` convergence by splitting into velocity tail `‖v‖ > R`, mollification error, and `Qplus_test_conv` + DCT!
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  -- Pick `R ≥ 1` so velocity tail `{‖v‖ ≥ R}` contributes `≤ r / 3`
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (6 * (CQ + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 2 * CQ * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 3 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : 2 * (CQ + 1) * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 3 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 2 * (CQ + 1))
      have hsimp : 2 * (CQ + 1) * (r / (6 * (CQ + 1))) = r / 3 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  -- Pick `δ > 0` so twice the mollification error on `B(0, R)` is `≤ r / 3`
  let VR : ℝ := (volume (Metric.closedBall (0 : Vec3) R)).toReal
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  let δ : ℝ := r / (3 * (VR + CBD * KW ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_err : δ * (VR + CBD * KW ^ 2) ≤ r / 3 := by
    have h1 : δ * (VR + CBD * KW ^ 2 + 1) = r / 3 := by dsimp only [δ]; field_simp
    nlinarith
  let b : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, half_pos hδ_pos, by linarith⟩
  let ρ : Vec3 → ℝ := b.normed volume
  have hρ_meas : Measurable ρ := b.continuous_normed.measurable
  have hρ_nn : ∀ u : Vec3, 0 ≤ ρ u := fun u =>
    div_nonneg b.nonneg (integral_nonneg fun _ => b.nonneg)
  have hρ_int1 : ∫ u : Vec3, ρ u = 1 := b.integral_normed
  -- For each `v ∈ B(0, R)`, `I_n(v) → 0` by `hQ_test` applied to `w ↦ ρ (v - w)`
  let In : ℕ → Vec3 → ℝ := fun n v =>
    (∫⁻ tx : ℝ × Torus3,
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
         Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure).toReal
  have hIn_tend : ∀ v : Vec3, Tendsto (fun n => In n v) atTop (nhds 0) := by
    intro v
    let φv : Vec3 → ℝ := fun w => ρ (v - w)
    have hφv_cont : Continuous φv := b.continuous_normed.comp (continuous_const.sub continuous_id)
    have hφv_supp : HasCompactSupport φv := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) ?_
      intro w hw
      have hmem : v - w ∈ Function.support ρ := hw
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact le_of_lt hmem
    have hlim := hQ_test φv hφv_cont hφv_supp
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa [Function.comp_def, In, φv] using h1
  have hIn_le : ∀ (n : ℕ) (v : Vec3),
      (∫⁻ tx : ℝ × Torus3,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure) ≤
      ENNReal.ofReal (2 * CQ) := by
    intro n v
    have hρ_int : Integrable (fun w : Vec3 => ρ (v - w)) volume :=
      (b.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) fun w hw => by
          have hmem : v - w ∈ Function.support ρ := hw
          rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact le_of_lt hmem)
    have hρ_int_eq : ∫ w : Vec3, ρ (v - w) = 1 := by
      have := integral_sub_left_eq_self ρ volume v
      simpa [hρ_int1] using this
    calc (∫⁻ tx : ℝ × Torus3, ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure)
        ≤ ∫⁻ _tx : ℝ × Torus3, ENNReal.ofReal (2 * CQ) ∂txMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfn_ae_ws n] with tx htx
          refine ENNReal.ofReal_le_ofReal ?_
          have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
            (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
            hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
            essSup_le_of_ae_le _ (Eventually.of_forall fun w => by
              dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, w)).1]
              exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, w)).2)
          calc |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|
              ≤ ∫ w : Vec3, |(Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ w : Vec3, (2 * CQ) * ρ (v - w) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (hρ_int.const_mul (2 * CQ)) (Eventually.of_forall fun w => ?_)
                dsimp only
                rw [abs_mul, abs_of_nonneg (hρ_nn _)]
                have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx w
                have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws w
                have hle1 : ang w ^ (1 - p) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
                have hdiff : |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                    Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w| ≤ 2 * CQ := by
                  rw [abs_le]
                  exact ⟨by nlinarith [h1.1, h2.2], by nlinarith [h1.2, h2.1]⟩
                exact mul_le_mul_of_nonneg_right hdiff (hρ_nn _)
            _ = 2 * CQ := by rw [integral_const_mul, hρ_int_eq, mul_one]
      _ = ENNReal.ofReal (2 * CQ) := by rw [lintegral_const, txMeasure_univ, mul_one]
  -- By DCT on `B(0, R)`, `∫_{B(0, R)} In n v dv → 0`
  have hIn_meas : ∀ n : ℕ, Measurable (In n) := fun n =>
    ENNReal.measurable_toReal.comp
      (measurable_Qplus_diff_moll (hfn_meas n) hG_meas hρ_meas).lintegral_prod_left'
  have hmoll_diff_tend : Tendsto (fun n : ℕ => ∫ v in Metric.closedBall (0 : Vec3) R, In n v)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : Vec3) R))
      (fun _ : Vec3 => 2 * CQ)
      (F := In)
      (f := fun _ => (0 : ℝ))
      (fun n => (hIn_meas n).aestronglyMeasurable)
      (integrableOn_const (μ := (volume : Measure Vec3)) (s := Metric.closedBall (0 : Vec3) R)
        measure_closedBall_lt_top.ne)
      (fun n => Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIn_le n v)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1)
      (Eventually.of_forall hIn_tend)
    simpa using hdom
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmoll_diff_tend) (r / 3) (by positivity)
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hIn_small : ∫ v in Metric.closedBall (0 : Vec3) R, In n v ≤ r / 3 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)] at h1
    exact le_of_lt h1
  -- Combine tail + mollification error + mollified difference on `stMeasure = txMeasure × volume`
  have hsplit_st : (∫⁻ txv : ℝ × Torus3 × Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) =
      ∫⁻ tx : ℝ × Torus3, ∫⁻ v : Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
          Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ∂volume ∂txMeasure := by
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus3) (volume : Measure Vec3)
    have hm_Q : Measurable (fun txv : ℝ × Torus3 × Vec3 =>
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_gain_space (hfn_meas n) (hfn_meas n)).sub (measurable_gain_space hG_meas hG_meas)))
    unfold stMeasure txMeasure
    rw [Measure.volume_eq_prod (α := Torus3) (β := Vec3)]
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.prodAssoc).measurableEmbedding]
    exact MeasureTheory.lintegral_prod _ (hm_Q.comp (MeasurableEquiv.prodAssoc).measurable).aemeasurable
  rw [hsplit_st]
  -- Split inner `v`-integral into `B(0, R)` and `{R ≤ ‖v‖}`
  have hsplit_v : ∀ᵐ tx : ℝ × Torus3 ∂txMeasure,
      (∫⁻ v : Vec3, ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
          Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
      (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
      ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := by
    filter_upwards [hfn_ae_ws n] with tx htx
    have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
      (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
      hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
      essSup_le_of_ae_le _ (Eventually.of_forall fun w => by
        dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, w)).1]
        exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, w)).2)
    have hBR_cover : (∫⁻ v : Vec3, ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) +
        (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) := by
      rw [← setLIntegral_univ]
      have hsub : (Set.univ : Set Vec3) ⊆ Metric.closedBall (0 : Vec3) R ∪ {v : Vec3 | R ≤ ‖v‖} := by
        intro v _
        rcases le_or_gt ‖v‖ R with h | h
        · exact Or.inl (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
        · exact Or.inr (le_of_lt h)
      exact le_trans (lintegral_mono_set hsub) (lintegral_union_le _ _ _)
    have htail_tx : (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        ENNReal.ofReal (r / 3) := by
      have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
        have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
        rw [h1]; exact integrable_ang_rpow_neg (by linarith)
      calc (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
              ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|)
          ≤ ∫⁻ v in {v : Vec3 | R ≤ ‖v‖}, ENNReal.ofReal (2 * CQ * ang v ^ (1 - p)) := by
            refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
            have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx v
            have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws v
            rw [abs_le]
            exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        _ = ENNReal.ofReal (∫ v in {v : Vec3 | R ≤ ‖v‖}, 2 * CQ * ang v ^ (1 - p)) :=
            ofReal_integral_eq_lintegral_ofReal (hint_ang.const_mul (2 * CQ)).integrableOn
              (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)) |>.symm
        _ = ENNReal.ofReal (2 * CQ * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) := by
            rw [integral_const_mul]
        _ ≤ ENNReal.ofReal (r / 3) := ENNReal.ofReal_le_ofReal htail_R
    have hball_tx : (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
        ENNReal.ofReal (r / 3) := by
      have hm1 := Qplus_mollify_err_le hp hCQ_nn hCBD_pos hKW_nn hR_pos hδ_pos
        hBD_est hCQ_bd hL2_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx
      have hm2 := Qplus_mollify_err_le hp hCQ_nn hCBD_pos hKW_nn hR_pos hδ_pos
        hBD_est hCQ_bd hL2_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws
      have htri_v : ∀ v : Vec3,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ≤
          ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| +
          ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v| +
          ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| := by
        intro v
        have hρ_int : Integrable (fun w : Vec3 => ρ (v - w)) volume :=
          (b.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) fun w hw => by
              have hmem : v - w ∈ Function.support ρ := hw
              rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
              rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact le_of_lt hmem)
        have hQfn_m : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
          measurable_Qplus_vel hfn_m hfn_m
        have hQG_m : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
          measurable_Qplus_vel hG_m hG_m
        have hint_a : Integrable (fun w : Vec3 =>
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) volume :=
          (hρ_int.const_mul CQ).mono'
            (hQfn_m.mul (b.continuous_normed.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx w
              have hle1 : ang w ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
              rw [Real.norm_of_nonneg (mul_nonneg h1.1 (hρ_nn _))]
              have hQle : Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w ≤ CQ :=
                le_trans h1.2 (by nlinarith [hCQ_nn])
              nlinarith [hρ_nn (v - w), hQle])
        have hint_b : Integrable (fun w : Vec3 =>
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) volume :=
          (hρ_int.const_mul CQ).mono'
            (hQG_m.mul (b.continuous_normed.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws w
              have hle1 : ang w ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
              rw [Real.norm_of_nonneg (mul_nonneg h2.1 (hρ_nn _))]
              have hQle : Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w ≤ CQ :=
                le_trans h2.2 (by nlinarith [hCQ_nn])
              nlinarith [hρ_nn (v - w), hQle])
        have hsub_int : (∫ w : Vec3,
              (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
               Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)) =
            (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            (∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) := by
          rw [← integral_sub hint_a hint_b]; congr 1; ext w; ring
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsub_int]
        have h1 := abs_sub_le
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v)
          (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w))
          (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v)
        have h2 := abs_sub_le
          (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w))
          (∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w))
          (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v)
        have hcomm : |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            ∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)| =
          |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v| :=
          abs_sub_comm _ _
        linarith
      have hQfn_m : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
        measurable_Qplus_vel hfn_m hfn_m
      have hQG_m : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
        measurable_Qplus_vel hG_m hG_m
      have hm_err1 : Measurable (fun v : Vec3 => ENNReal.ofReal
          |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((((hQfn_m.comp measurable_snd).mul
            (b.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable).sub hQfn_m))
      have hm_err2 : Measurable (fun v : Vec3 => ENNReal.ofReal
          |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((((hQG_m.comp measurable_snd).mul
            (b.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable).sub hQG_m))
      calc (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|)
          ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ((ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| +
               ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
                 Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) +
               ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) :=
            lintegral_mono htri_v
        _ = (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
                Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) +
            (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) := by
            rw [lintegral_add_right _ hm_err2, lintegral_add_right _ hm_err1]
        _ ≤ (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal ((δ / 2) * (VR + CBD * KW ^ 2)) +
            ENNReal.ofReal ((δ / 2) * (VR + CBD * KW ^ 2)) := by
            exact add_le_add (add_le_add le_rfl hm1) hm2
        _ ≤ (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal (r / 3) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
            linarith
    exact le_trans hBR_cover (add_le_add hball_tx htail_tx)
  -- Integrate `hsplit_v` over `txMeasure` and swap `(tx, v)` on `B(0, R)` via Tonelli
  have hm_moll_txv : Measurable (fun q : (ℝ × Torus3) × Vec3 =>
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => fn n q.1.1 (q.1.2, u)) (fun u => fn n q.1.1 (q.1.2, u)) w -
         Qplus (fun u => G q.1.1 (q.1.2, u)) (fun u => G q.1.1 (q.1.2, u)) w) * ρ (q.2 - w)|) :=
    measurable_Qplus_diff_moll (hfn_meas n) hG_meas hρ_meas
  have hswap_In : (∫⁻ tx : ℝ × Torus3, (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) ∂txMeasure) =
      ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, In n v) := by
    rw [lintegral_lintegral_swap hm_moll_txv.aemeasurable]
    have hIn_int : IntegrableOn (In n) (Metric.closedBall (0 : Vec3) R) volume :=
      (integrableOn_const measure_closedBall_lt_top.ne (C := 2 * CQ)).mono'
        (hIn_meas n).aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIn_le n v)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1)
    rw [ofReal_integral_eq_lintegral_ofReal hIn_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    refine lintegral_congr fun v => ?_
    dsimp only [In]
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (hIn_le n v) ENNReal.ofReal_lt_top).ne]
  calc (∫⁻ tx : ℝ × Torus3, ∫⁻ v : Vec3,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ∂volume ∂txMeasure)
      ≤ ∫⁻ tx : ℝ × Torus3,
          ((∫⁻ v in Metric.closedBall (0 : Vec3) R,
            ENNReal.ofReal |∫ w : Vec3,
              (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
               Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) ∂txMeasure :=
        lintegral_mono_ae hsplit_v
    _ = ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, In n v) +
        ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
          lintegral_const, txMeasure_univ, mul_one, hswap_In]
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hIn_small) le_rfl) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring


end BoltzmannRelaxation.PartII
