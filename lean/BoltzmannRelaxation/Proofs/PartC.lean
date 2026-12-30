-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Defs
public import BoltzmannRelaxation.Witness
public import BoltzmannRelaxation.Proofs.Elementary
public import BoltzmannRelaxation.Proofs.SphereGeometry
public import BoltzmannRelaxation.Proofs.PartA_Main
public import BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.PartB_Near
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set
open scoped ENNReal Topology

structure IsMild3DSolOn (p T : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable
      (fun s => Q (fun u => h s ((shift3D s xv).1, u)) xv.2) volume 0 t ∧
    h t (shift3D t xv) =
      h 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2

private abbrev CPhase := Torus3 × Vec3

private lemma c_norm_nonneg (p : ℝ) (g : CPhase → ℝ) :
    0 ≤ weightedNorm3D p g :=
  ENNReal.toReal_nonneg

private lemma c_norm_le {p A : ℝ} {g : CPhase → ℝ}
    (hA : 0 ≤ A) (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    weightedNorm3D p g ≤ A := by
  unfold weightedNorm3D
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans
    (le_of_eq (ENNReal.toReal_ofReal hA))

private lemma c_sup_le {p A : ℝ} {g : CPhase → ℝ}
    (hf : weightedSupENN3D p g ≠ ⊤) (hg : weightedNorm3D p g ≤ A) :
    weightedSupENN3D p g ≤ ENNReal.ofReal A := by
  calc
    weightedSupENN3D p g = ENNReal.ofReal (weightedNorm3D p g) :=
      (ENNReal.ofReal_toReal hf).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hg

private lemma c_finite {p T : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    weightedSupENN3D p (h t) ≠ ⊤ := by
  obtain ⟨M, _, hM⟩ := hh.bounded
  exact ne_of_lt (lt_of_le_of_lt (hM t ht) ENNReal.ofReal_lt_top)

private lemma c_ae_sup {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (μ : Measure α) :
    ∀ᵐ x ∂μ, f x ≤ essSup f μ :=
  ae_le_essSup (f := f) (μ := μ)

private lemma c_ae_bound {p A : ℝ} {g : CPhase → ℝ}
    (hA : 0 ≤ A) (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    ∀ᵐ z : CPhase ∂volume, ang z.2 ^ p * |g z| ≤ A := by
  have h := c_ae_sup
    (fun z : CPhase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume
  filter_upwards [h] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans hg)

private lemma c_bound_of_ae {p A : ℝ} {g : CPhase → ℝ}
    (hg : ∀ᵐ z : CPhase ∂volume, ang z.2 ^ p * |g z| ≤ A) :
    weightedSupENN3D p g ≤ ENNReal.ofReal A := by
  unfold weightedSupENN3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hg] with z hz
  exact ENNReal.ofReal_le_ofReal hz

private lemma c_sub_bound {p A B : ℝ} {g k : CPhase → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A)
    (hk : weightedSupENN3D p k ≤ ENNReal.ofReal B) :
    weightedSupENN3D p (fun z => g z - k z) ≤ ENNReal.ofReal (A + B) := by
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA hg, c_ae_bound hB hk] with z hz hz'
  have ha := Real.rpow_nonneg (ang_pos z.2).le p
  calc
    ang z.2 ^ p * |g z - k z| ≤ ang z.2 ^ p * (|g z| + |k z|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) ha
    _ ≤ A + B := by rw [mul_add]; exact add_le_add hz hz'

private lemma c_triangle {p A B : ℝ} {g k l : CPhase → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : weightedSupENN3D p (fun z => g z - k z) ≤ ENNReal.ofReal A)
    (hk : weightedSupENN3D p (fun z => k z - l z) ≤ ENNReal.ofReal B) :
    weightedSupENN3D p (fun z => g z - l z) ≤ ENNReal.ofReal (A + B) := by
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA hg, c_ae_bound hB hk] with z hz hz'
  have ha := Real.rpow_nonneg (ang_pos z.2).le p
  calc
    ang z.2 ^ p * |g z - l z| ≤
        ang z.2 ^ p * (|g z - k z| + |k z - l z|) := by
          apply mul_le_mul_of_nonneg_left _ ha
          simpa only [sub_add_sub_cancel] using abs_add_le (g z - k z) (k z - l z)
    _ ≤ A + B := by rw [mul_add]; exact add_le_add hz hz'

private lemma c_add_back {p A B : ℝ} {g k : CPhase → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : weightedSupENN3D p (fun z => g z - k z) ≤ ENNReal.ofReal A)
    (hk : weightedSupENN3D p k ≤ ENNReal.ofReal B) :
    weightedSupENN3D p g ≤ ENNReal.ofReal (A + B) := by
  simpa only [sub_zero] using
    (c_triangle (g := g) (k := k) (l := fun _ => 0) hA hB hg
      (by simpa only [sub_zero] using hk))

private lemma c_lower_weight {p q A : ℝ} {g : CPhase → ℝ}
    (hqp : q ≤ p) (hA : 0 ≤ A)
    (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    weightedSupENN3D q g ≤ ENNReal.ofReal A := by
  apply c_bound_of_ae
  filter_upwards [c_ae_bound hA hg] with z hz
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_ang z.2) hqp)
    (abs_nonneg _)).trans hz

private lemma c_interpolate {p q B ε : ℝ}
    (hq : 0 < q) (hqp : q < p) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : CPhase → ℝ,
      weightedSupENN3D p g ≤ ENNReal.ofReal B →
      essSup (fun z : CPhase => ENNReal.ofReal |g z|) volume ≤ ENNReal.ofReal δ →
      weightedSupENN3D q g ≤ ENNReal.ofReal ε := by
  let R := B / ε + 1
  have hR : 0 < R := by unfold R; positivity
  let K := R ^ (q / (p - q))
  have hK : 0 < K := Real.rpow_pos_of_pos hR _
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro g hg hu
  apply c_bound_of_ae
  have hu' := c_ae_sup (fun z : CPhase => ENNReal.ofReal |g z|) volume
  filter_upwards [c_ae_bound hB hg, hu'] with z hz hzu
  have hu'' : |g z| ≤ ε / K :=
    (ENNReal.ofReal_le_ofReal_iff (div_pos hε hK).le).mp (hzu.trans hu)
  have ha := ang_pos z.2
  have hd : 0 < p - q := sub_pos.mpr hqp
  by_cases h : ang z.2 ^ (p - q) ≤ R
  · have hk : ang z.2 ^ q ≤ K := by
      calc
        ang z.2 ^ q = (ang z.2 ^ (p - q)) ^ (q / (p - q)) := by
          rw [← Real.rpow_mul ha.le]
          congr 1
          field_simp
        _ ≤ K := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) h
          (div_pos hq hd).le
    calc
      ang z.2 ^ q * |g z| ≤ K * (ε / K) :=
        mul_le_mul hk hu'' (abs_nonneg _) hK.le
      _ = ε := by field_simp
  · have hv : B / ε ≤ ang z.2 ^ (p - q) := by
      have : R < ang z.2 ^ (p - q) := lt_of_not_ge h
      unfold R at this
      linarith
    have hb := (div_le_iff₀ hε).mp hv
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ha (p - q))).mp
    calc
      ang z.2 ^ (p - q) * (ang z.2 ^ q * |g z|) =
          ang z.2 ^ p * |g z| := by
            rw [← mul_assoc, ← Real.rpow_add ha, sub_add_cancel]
      _ ≤ B := hz
      _ ≤ ang z.2 ^ (p - q) * ε := hb

private lemma c_slice_meas {h : ℝ → CPhase → ℝ}
    (hh : Measurable (Function.uncurry h)) (t : ℝ) :
    Measurable (h t) := by
  exact hh.comp (measurable_const.prodMk measurable_id)

private lemma c_restrict {p T S : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) (hST : S ≤ T) :
    IsMild3DSolOn p S h := by
  have hi : Icc (0 : ℝ) S ⊆ Icc 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans hST⟩
  refine ⟨hh.meas, fun t ht => hh.nonneg t (hi ht), ?_, ?_⟩
  · obtain ⟨M, hM, hb⟩ := hh.bounded
    exact ⟨M, hM, fun t ht => hb t (hi ht)⟩
  · filter_upwards [hh.mild_eq] with z hz
    exact fun t ht => hz t (hi ht)

private lemma c_global_on {p T : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : IsMild3DSol p h) (hT : 0 ≤ T) :
    IsMild3DSolOn p T h := by
  refine ⟨hh.meas, fun t ht => hh.nonneg t ht.1, hh.bounded_on_Icc T hT, ?_⟩
  filter_upwards [hh.mild_eq] with z hz
  exact fun t ht => hz t ht.1

private lemma c_lower_sol {p q T : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) (hqp : q ≤ p) :
    IsMild3DSolOn q T h := by
  obtain ⟨M, hM, hb⟩ := hh.bounded
  exact ⟨hh.meas, hh.nonneg,
    ⟨M, hM, fun t ht => c_lower_weight hqp hM (hb t ht)⟩, hh.mild_eq⟩

private lemma c_kernel_aux {p : ℝ} (hp : 5 < p) :
    Integrable (fun v : Vec3 => ang v ^ ((2 : ℝ) - p)) volume ∧
    Integrable (fun z : CPhase => ang z.2 ^ ((2 : ℝ) - p)) volume := by
  have hd : (Module.finrank ℝ Vec3 : ℝ) < p - 2 := by
    simp only [Vec3, finrank_euclideanSpace_fin, Nat.cast_ofNat]
    linarith
  have hi : Integrable
      (fun v : Vec3 => (1 + ‖v‖ ^ 2) ^ (-(p - 2) / 2)) volume := by
    first
    | exact integrable_rpow_neg_one_add_norm_sq hd
    | exact integrable_rpow_neg_one_add_norm_sq (μ := volume) hd
    | exact Real.integrable_rpow_neg_one_add_norm_sq hd
  have he : (fun v : Vec3 => ang v ^ ((2 : ℝ) - p)) =
      (fun v : Vec3 => (1 + ‖v‖ ^ 2) ^ (-(p - 2) / 2)) := by
    funext v
    unfold ang angR
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
    congr 1
    ring
  have hv : Integrable (fun v : Vec3 => ang v ^ ((2 : ℝ) - p)) volume := by
    rw [he]
    exact hi
  refine ⟨hv, ?_⟩
  have hm : Measurable (fun z : CPhase => ang z.2 ^ ((2 : ℝ) - p)) := by
    unfold ang angR
    fun_prop
  change Integrable (fun z : CPhase => ang z.2 ^ ((2 : ℝ) - p))
    ((volume : Measure Torus3).prod (volume : Measure Vec3))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun _ => hv, ?_⟩
  change Integrable (fun _ : Torus3 =>
    ∫ v : Vec3, ‖ang v ^ ((2 : ℝ) - p)‖) volume
  exact integrable_const (∫ v : Vec3, ‖ang v ^ ((2 : ℝ) - p)‖)

private lemma c_kernel {p : ℝ} (hp : 6 < p) :
    Integrable (fun v : Vec3 => ang v ^ ((2 : ℝ) - p)) volume ∧
    Integrable (fun z : CPhase => ang z.2 ^ ((2 : ℝ) - p)) volume :=
  c_kernel_aux (by linarith)

private lemma c_kernel_three {p : ℝ} (hp : 6 < p) :
    Integrable (fun v : Vec3 => ang v ^ ((3 : ℝ) - p)) volume := by
  have hi := (c_kernel_aux (p := p - 1) (by linarith)).1
  rw [show (2 : ℝ) - (p - 1) = 3 - p by ring] at hi
  exact hi

private lemma c_weight_dom {p A : ℝ} {g : CPhase → ℝ}
    (hA : 0 ≤ A) (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    ∀ᵐ z : CPhase ∂volume,
      ang z.2 ^ 2 * |g z| ≤ A * ang z.2 ^ ((2 : ℝ) - p) := by
  filter_upwards [c_ae_bound hA hg] with z hz
  have ha := ang_pos z.2
  calc
    ang z.2 ^ 2 * |g z| =
        ang z.2 ^ ((2 : ℝ) - p) * (ang z.2 ^ p * |g z|) := by
          rw [← mul_assoc, ← Real.rpow_add ha, sub_add_cancel, Real.rpow_two]
    _ ≤ ang z.2 ^ ((2 : ℝ) - p) * A :=
      mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg ha.le _)
    _ = _ := mul_comm _ _

private lemma c_weight_integrable {p A : ℝ} {g : CPhase → ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hm : Measurable g)
    (hg : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    Integrable (fun z : CPhase => ang z.2 ^ 2 * |g z|) volume := by
  have ha : Measurable (fun z : CPhase => ang z.2) := by
    unfold ang angR
    fun_prop
  apply ((c_kernel hp).2.const_mul A).mono'
  · have habs : Measurable (fun z => |g z|) := by
      simpa only [Real.norm_eq_abs] using hm.norm
    exact ((ha.pow_const 2).mul habs).aestronglyMeasurable
  · filter_upwards [c_weight_dom hA hg] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact hz

private lemma c_flux_constant {p : ℝ} (hp : 6 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ), 0 ≤ A → ∀ g : CPhase → ℝ,
      weightedSupENN3D p g ≤ ENNReal.ofReal A →
      fluxNorm3D g ≤ ENNReal.ofReal (K * A) := by
  let J := ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)
  have hJ : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  refine ⟨J + 1, by linarith, ?_⟩
  intro A hA g hg
  have hdom := c_weight_dom hA hg
  change ∀ᵐ z : CPhase ∂((volume : Measure Torus3).prod (volume : Measure Vec3)),
    ang z.2 ^ 2 * |g z| ≤ A * ang z.2 ^ ((2 : ℝ) - p) at hdom
  unfold fluxNorm3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hdom] with x hx
  have hi := (c_kernel hp).1.const_mul A
  calc
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g (x, v)|)) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (A * ang v ^ ((2 : ℝ) - p)) := by
          apply lintegral_mono_ae
          filter_upwards [hx] with v hv
          apply ENNReal.ofReal_le_ofReal
          have hv' : ang v ≤ ang v ^ 2 := by
            nlinarith [one_le_ang v]
          exact (mul_le_mul_of_nonneg_right hv' (abs_nonneg _)).trans hv
    _ = ENNReal.ofReal (∫ v : Vec3, A * ang v ^ ((2 : ℝ) - p)) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal hi
            (ae_of_all _ fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _))
    _ ≤ ENNReal.ofReal ((J + 1) * A) := by
          rw [integral_const_mul]
          apply ENNReal.ofReal_le_ofReal
          change A * J ≤ (J + 1) * A
          nlinarith

private lemma c_local_unique (hZ4 : ZhuGainLossZ4)
    {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {h k : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) (hk : IsMild3DSolOn p T k)
    (he : h 0 = k 0) :
    ∀ t ∈ Icc (0 : ℝ) T, h t =ᵐ[volume] k t := by
  obtain ⟨A, hA, ha⟩ := hh.bounded
  obtain ⟨B, hB, hb⟩ := hk.bounded
  obtain ⟨C, _, hC⟩ := lem_L1stab hZ4 p hp
  have hP : 0 ≤ A + B := add_nonneg hA hB
  have hs := hC T (A + B) hT hP h k hh.meas hk.meas
    (fun t ht z => ⟨hh.nonneg t ht z, hk.nonneg t ht z⟩)
    (fun t ht => ⟨(ha t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hb t ht).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩)
    (by
      filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
      exact fun t ht => ⟨(hz t ht).2, (hz' t ht).2⟩)
  intro t ht
  have hs' := hs t ht
  rw [he] at hs'
  simp only [sub_self, abs_zero, mul_zero, integral_zero] at hs'
  have hi := c_weight_integrable hp hP
    ((c_slice_meas hh.meas t).sub (c_slice_meas hk.meas t))
    (c_sub_bound hA hB (ha t ht) (hb t ht))
  have hn : ∀ᵐ z : CPhase ∂volume, 0 ≤ ang z.2 ^ 2 * |h t z - k t z| :=
    ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hs' (integral_nonneg_of_ae hn))
  filter_upwards [hz] with z hz'
  have hv : 0 < ang z.2 ^ 2 := pow_pos (ang_pos _) _
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp hz').resolve_left hv.ne'))

private lemma c_global_unique (hZ4 : ZhuGainLossZ4)
    {p : ℝ} (hp : 6 < p) {h k : ℝ → CPhase → ℝ}
    (hh : IsMild3DSol p h) (hk : IsMild3DSol p k)
    (he : h 0 = k 0) :
    ∀ t ≥ 0, h t =ᵐ[volume] k t := by
  intro t ht
  exact c_local_unique hZ4 hp ht (c_global_on hh ht)
    (c_global_on hk ht) he t ⟨ht, le_rfl⟩

private lemma c_tail_coord {η : ℝ} (hη : 0 < η)
    (v w : Vec3) (hw : η * ang v ≤ ang w) :
    |w 0 - v 0| ≤ (1 + η⁻¹) * ang w := by
  have hv : ang v ≤ η⁻¹ * ang w := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using hw)
  have h0 : |w 0 - v 0| ≤ ‖w - v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (w - v) (0 : Fin 3))
  calc
    |w 0 - v 0| ≤ ‖w - v‖ := h0
    _ ≤ ‖w‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ ang w + η⁻¹ * ang w := add_le_add (norm_le_ang w) ((norm_le_ang v).trans hv)
    _ = _ := by ring

private def CGain (p η C : ℝ) : Prop :=
  ∀ F : Vec3 → ℝ, Measurable F → (∀ v, 0 ≤ F v) →
    weightedSupENNVel p F < ⊤ →
    Integrable (fun w => ang w * F w) volume →
    ∀ v : Vec3, ang v ^ p * Qplus F F v ≤
      weightedNormVel p F *
        ((1 - η) * nu F v + C * ∫ w : Vec3, ang w * F w)

private lemma c_gain (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ CGain p η C := by
  obtain ⟨η, Cp, hη, hη', hCp, hz⟩ := hZ4 p hp
  refine ⟨η, Cp * (1 + η⁻¹), hη, hη', by positivity, ?_⟩
  intro F hm hn hf hi v
  let S := {w : Vec3 | η * ang v ≤ ang w}
  have hS : MeasurableSet S := by
    unfold S ang angR
    exact measurableSet_le measurable_const (by fun_prop)
  have hI : (∫ w in S, |w 0 - v 0| * F w) ≤
      (1 + η⁻¹) * ∫ w : Vec3, ang w * F w := by
    have hi' := hi.const_mul (1 + η⁻¹)
    have hn' : ∀ᵐ w : Vec3 ∂volume, 0 ≤ (1 + η⁻¹) * (ang w * F w) :=
      ae_of_all _ fun w => mul_nonneg (by positivity)
        (mul_nonneg (ang_pos w).le (hn w))
    calc
      (∫ w in S, |w 0 - v 0| * F w) ≤
          ∫ w in S, (1 + η⁻¹) * (ang w * F w) := by
            apply integral_mono_of_nonneg
              (ae_of_all _ fun w => mul_nonneg (abs_nonneg _) (hn w))
              hi'.integrableOn
            filter_upwards [ae_restrict_mem hS] with w hw
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (c_tail_coord hη v w hw) (hn w)
      _ ≤ ∫ w : Vec3, (1 + η⁻¹) * (ang w * F w) :=
        setIntegral_le_integral hi' hn'
      _ = _ := integral_const_mul _ _
  refine (hz F hm hn hf v).trans ?_
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ weightedNormVel p F from
    ENNReal.toReal_nonneg)
  apply add_le_add le_rfl
  rw [mul_assoc Cp]
  exact mul_le_mul_of_nonneg_left hI hCp.le

private lemma c_primitive_comparison
    {a b L E : ℝ} {y : ℝ → ℝ}
    (hab : a ≤ b) (hy : Continuous y) (hE : 0 ≤ E)
    (hstep : ∀ c ∈ Icc a b, (∀ s ∈ Icc c b, L ≤ y s) → y b - y c ≤ E) :
    y b ≤ max (y a) L + E := by
  by_cases hlow : y b ≤ L
  · linarith [le_max_right (y a) L]
  by_cases hall : ∀ s ∈ Icc a b, L ≤ y s
  · have hs := hstep a ⟨le_rfl, hab⟩ hall
    linarith [le_max_left (y a) L]
  push_neg at hall
  obtain ⟨s, hs, hys⟩ := hall
  let S := Icc a b ∩ {x : ℝ | y x ≤ L}
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le hy continuous_const)
  obtain ⟨c, hcS, hmax⟩ := hc.exists_isMaxOn
    (show S.Nonempty from ⟨s, hs, hys.le⟩) continuous_id.continuousOn
  have hcb : c < b := lt_of_le_of_ne hcS.1.2 (by
    intro h
    exact hlow (h ▸ hcS.2))
  have hstrict : ∀ x ∈ Ioc c b, L < y x := by
    intro x hx
    by_contra! hx'
    have hxS : x ∈ S := ⟨⟨hcS.1.1.trans hx.1.le, hx.2⟩, hx'⟩
    exact (not_le_of_gt hx.1) (hmax hxS)
  have hcy : L ≤ y c := by
    by_contra! h
    have hev : ∀ᶠ x in 𝓝[>] c, y x < L :=
      (hy.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    have hev' : ∀ᶠ x in 𝓝[>] c, x < b :=
      (gt_mem_nhds hcb : ∀ᶠ x in 𝓝 c, x < b).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hx', hx''⟩ :=
      (hev.and (hev'.and self_mem_nhdsWithin)).exists
    exact (not_lt_of_ge (hstrict x ⟨hx'', hx'.le⟩).le) hx
  have hs' := hstep c hcS.1 (by
    intro x hx
    rcases hx.1.eq_or_lt with he | hl
    · exact he ▸ hcy
    · exact (hstrict x ⟨hl, hx.2⟩).le)
  have hcL : y c ≤ L := hcS.2
  linarith [le_max_right (y a) L]

private lemma c_shift_cont :
    Continuous (fun z : ℝ × CPhase => shift3D z.1 z.2) := by
  unfold shift3D
  fun_prop

private lemma c_shift_add (a b : ℝ) (z : CPhase) :
    shift3D b (shift3D a z) = shift3D (a + b) z := by
  apply Prod.ext
  · funext i
    simp [shift3D, add_mul, add_assoc]
  · rfl

private lemma c_shift_zero (z : CPhase) : shift3D 0 z = z := by
  apply Prod.ext
  · funext i
    simp [shift3D]
  · rfl

private lemma c_shift_sub (a t : ℝ) (z : CPhase) :
    shift3D (t - a) (shift3D a z) = shift3D t z := by
  rw [c_shift_add, show a + (t - a) = t by ring]

private lemma c_shift_mp (a : ℝ) :
    MeasurePreserving (shift3D a) (volume : Measure CPhase) volume := by
  have hm : Measurable (shift3D a) :=
    c_shift_cont.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change ((volume : Measure Torus3).prod (volume : Measure Vec3))
      (shift3D a ⁻¹' S) =
    ((volume : Measure Torus3).prod (volume : Measure Vec3)) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  let w : Torus3 := fun i => ((a * v i : ℝ) : Torus1)
  let U : Set Torus3 := (fun x : Torus3 => (x, v)) ⁻¹' S
  have hU : MeasurableSet U :=
    (measurable_id.prodMk measurable_const) hS
  have hmp : MeasurePreserving (fun x : Torus3 => x + w) volume volume :=
    measurePreserving_add_right volume w
  change volume ((fun x : Torus3 => x + w) ⁻¹' U) = volume U
  rw [← Measure.map_apply hmp.measurable hU, hmp.map_eq]

private lemma c_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {S : Set (α × β)} (hS : MeasurableSet S)
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∈ S) :
    ∀ᵐ z ∂μ.prod ν, z ∈ S := by
  rw [ae_iff]
  change (μ.prod ν) Sᶜ = 0
  rw [Measure.prod_apply_symm hS.compl]
  calc
    _ = ∫⁻ _y, (0 : ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [h] with y hy
      rw [ae_iff] at hy
      exact hy
    _ = 0 := by simp

private lemma c_ess_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t => essSup (fun x => g (t, x)) ν) := by
  apply measurable_of_Ioi
  intro r
  let S := {z : α × β | r < g z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hg
  have he : (fun t => essSup (fun x => g (t, x)) ν) ⁻¹' Ioi r =
      (fun t => ν (Prod.mk t ⁻¹' S)) ⁻¹' Ioi 0 := by
    ext t
    change r < essSup (fun x => g (t, x)) ν ↔ 0 < ν (Prod.mk t ⁻¹' S)
    have hle : essSup (fun x => g (t, x)) ν ≤ r ↔
        ∀ᵐ x ∂ν, g (t, x) ≤ r := by
      constructor
      · intro h
        filter_upwards [c_ae_sup (fun x => g (t, x)) ν] with x hx
        exact hx.trans h
      · intro h
        exact essSup_le_of_ae_le r h
    rw [← not_le, hle, ae_iff, pos_iff_ne_zero]
    simp only [not_le]
    rfl
  rw [he]
  have hi : Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have hm : Measurable (fun t => ∫⁻ x, S.indicator
      (fun _ => (1 : ℝ≥0∞)) (t, x) ∂ν) :=
    hi.lintegral_prod_right'
  have he' : (fun t => ∫⁻ x, S.indicator
      (fun _ => (1 : ℝ≥0∞)) (t, x) ∂ν) =
      (fun t => ν (Prod.mk t ⁻¹' S)) := by
    funext t
    have hs : MeasurableSet (Prod.mk t ⁻¹' S) :=
      (measurable_const.prodMk measurable_id) hS
    have hfun : (fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) =
        (Prod.mk t ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : (t, x) ∈ S <;> simp [Set.indicator, hx]
    rw [hfun, lintegral_indicator hs, lintegral_const]
    simp
  rw [he'] at hm
  exact hm measurableSet_Ioi

private noncomputable def cMoment (h : ℝ → CPhase → ℝ) (s : ℝ)
    (x : Torus3) : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ENNReal.ofReal (ang v * |h s (x, v)|)

private lemma c_moment_meas {h : ℝ → CPhase → ℝ}
    (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (cMoment h)) := by
  let F := fun z : (ℝ × Torus3) × Vec3 =>
    ENNReal.ofReal (ang z.2 * |h z.1.1 (z.1.2, z.2)|)
  have hm : Measurable F := by
    have hg : Measurable (fun z : (ℝ × Torus3) × Vec3 =>
        h z.1.1 (z.1.2, z.2)) :=
      hh.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))
    have ha : Measurable (fun z : (ℝ × Torus3) × Vec3 => ang z.2) := by
      unfold ang angR
      fun_prop
    unfold F
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using (ha.mul hg.norm).ennreal_ofReal
  first
  | exact hm.lintegral_prod_right'
  | exact hm.lintegral_prod_right

private lemma c_flux_meas {h : ℝ → CPhase → ℝ}
    (hh : Measurable (Function.uncurry h)) :
    Measurable (fun s => fluxNorm3D (h s)) := by
  exact c_ess_meas (volume : Measure Torus3) (c_moment_meas hh)

private lemma c_vel_meas {h : ℝ → CPhase → ℝ}
    (hh : Measurable (Function.uncurry h)) (p : ℝ) :
    Measurable (fun z : ℝ × Torus3 =>
      weightedSupENNVel p (fun v => h z.1 (z.2, v))) := by
  let F := fun z : (ℝ × Torus3) × Vec3 =>
    ENNReal.ofReal (ang z.2 ^ p * |h z.1.1 (z.1.2, z.2)|)
  have hm : Measurable F := by
    have hg : Measurable (fun z : (ℝ × Torus3) × Vec3 =>
        h z.1.1 (z.1.2, z.2)) :=
      hh.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))
    have ha : Measurable (fun z : (ℝ × Torus3) × Vec3 => ang z.2 ^ p) := by
      unfold ang angR
      fun_prop
    unfold F
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using (ha.mul hg.norm).ennreal_ofReal
  exact c_ess_meas (volume : Measure Vec3) hm

private lemma c_good_lines {p a b M : ℝ} {h : ℝ → CPhase → ℝ}
    (hm : Measurable (Function.uncurry h))
    (hb : ∀ s ∈ Icc a b, weightedSupENN3D p (h s) ≤ ENNReal.ofReal M) :
    ∀ᵐ z : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc a b),
      weightedSupENNVel p (fun v => h s ((shift3D s z).1, v)) ≤ ENNReal.ofReal M ∧
      cMoment h s (shift3D s z).1 ≤ fluxNorm3D (h s) := by
  let G := {z : ℝ × Torus3 |
    weightedSupENNVel p (fun v => h z.1 (z.2, v)) ≤ ENNReal.ofReal M ∧
    cMoment h z.1 z.2 ≤ fluxNorm3D (h z.1)}
  have hG : MeasurableSet G :=
    (measurableSet_le (c_vel_meas hm p) measurable_const).inter
      (measurableSet_le (c_moment_meas hm) ((c_flux_meas hm).comp measurable_fst))
  have hgood : ∀ s ∈ Icc a b, ∀ᵐ x : Torus3 ∂volume, (s, x) ∈ G := by
    intro s hs
    have hd := c_ae_sup
      (fun z : CPhase => ENNReal.ofReal (ang z.2 ^ p * |h s z|))
      ((volume : Measure Torus3).prod (volume : Measure Vec3))
    filter_upwards [Measure.ae_ae_of_ae_prod hd,
      c_ae_sup (cMoment h s) volume] with x hx hx'
    refine ⟨?_, hx'⟩
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hx] with v hv
    exact hv.trans (hb s hs)
  let S := {z : CPhase × ℝ | (z.2, (shift3D z.2 z.1).1) ∈ G}
  have hS : MeasurableSet S := by
    have hf : Measurable (fun z : CPhase × ℝ => (z.2, (shift3D z.2 z.1).1)) :=
      measurable_snd.prodMk
        ((c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)).fst)
    exact hf hG
  have hall : ∀ᵐ z ∂(volume : Measure CPhase).prod (volume.restrict (Icc a b)),
      z ∈ S := by
    apply c_sections hS
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hx : ∀ᵐ z : CPhase ∂volume, (s, z.1) ∈ G := by
      let U := {z : CPhase | (s, z.1) ∈ G}
      have hU : MeasurableSet U :=
        (measurable_const.prodMk measurable_fst) hG
      have hu : ∀ᵐ z ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
          z ∈ U :=
        c_sections hU (ae_of_all _ fun _ => hgood s hs)
      exact hu
    exact (c_shift_mp s).quasiMeasurePreserving.ae hx
  exact Measure.ae_ae_of_ae_prod hall

private lemma c_velocity_integrable {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {F : Vec3 → ℝ} (hm : Measurable F)
    (hb : weightedSupENNVel p F ≤ ENNReal.ofReal M) :
    Integrable (fun v => ang v * F v) volume := by
  have ha : Measurable ang := by
    unfold ang angR
    fun_prop
  apply ((c_kernel hp).1.const_mul M).mono' (ha.mul hm).aestronglyMeasurable
  have he := c_ae_sup (fun v => ENNReal.ofReal (ang v ^ p * |F v|)) volume
  filter_upwards [he] with v hv
  have hv' := (ENNReal.ofReal_le_ofReal_iff hM).mp (hv.trans hb)
  have hav : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (ang_pos v)]
  calc
    ang v * |F v| ≤ ang v ^ 2 * |F v| :=
      mul_le_mul_of_nonneg_right hav (abs_nonneg _)
    _ = ang v ^ ((2 : ℝ) - p) * (ang v ^ p * |F v|) := by
      rw [← mul_assoc, ← Real.rpow_add (ang_pos v), sub_add_cancel, Real.rpow_two]
    _ ≤ ang v ^ ((2 : ℝ) - p) * M :=
      mul_le_mul_of_nonneg_left hv' (Real.rpow_nonneg (ang_pos v).le _)
    _ = _ := mul_comm _ _

private lemma c_gain_on_line {p η C M : ℝ}
    (hp : 6 < p) (hη : η < 1 / 2) (hC : 0 < C)
    (hg : CGain p η C) (hM : 0 ≤ M)
    {h : ℝ → CPhase → ℝ} {s : ℝ} {x : Torus3} {v : Vec3}
    (hm : Measurable (h s)) (hn : ∀ z, 0 ≤ h s z)
    (hb : weightedSupENNVel p (fun w => h s (x, w)) ≤ ENNReal.ofReal M)
    (hf : cMoment h s x ≤ fluxNorm3D (h s))
    (hfin : fluxNorm3D (h s) ≠ ⊤)
    (hhigh : (1 - η) * M ≤ ang v ^ p * h s (x, v)) :
    ang v ^ p * Q (fun w => h s (x, w)) v ≤
      C * M * (fluxNorm3D (h s)).toReal := by
  let F := fun w : Vec3 => h s (x, w)
  have hmF : Measurable F := hm.comp (measurable_const.prodMk measurable_id)
  have hnF : ∀ w, 0 ≤ F w := fun w => hn (x, w)
  have hi := c_velocity_integrable hp hM hmF hb
  have hfF : weightedSupENNVel p F < ⊤ :=
    lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hnorm : weightedNormVel p F ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
      (le_of_eq (ENNReal.toReal_ofReal hM))
  have hnu : 0 ≤ nu F v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hnF w)
  have hI : 0 ≤ ∫ w : Vec3, ang w * F w :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (hnF w)
  have hIM : (∫ w : Vec3, ang w * F w) ≤ (fluxNorm3D (h s)).toReal := by
    have he : ENNReal.ofReal (∫ w : Vec3, ang w * F w) = cMoment h s x := by
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun w => mul_nonneg (ang_pos w).le (hnF w))]
      unfold cMoment
      apply lintegral_congr
      intro w
      rw [abs_of_nonneg (hn (x, w))]
    have hle := ENNReal.toReal_mono hfin (he.le.trans hf)
    rwa [ENNReal.toReal_ofReal hI] at hle
  have hgain := hg F hmF hnF hfF hi v
  have hfac : 0 ≤ (1 - η) * nu F v + C * ∫ w : Vec3, ang w * F w :=
    add_nonneg (mul_nonneg (by linarith) hnu) (mul_nonneg hC.le hI)
  have h1 := hgain.trans (mul_le_mul_of_nonneg_right hnorm hfac)
  have h2 := mul_le_mul_of_nonneg_right hhigh hnu
  have h3 := mul_le_mul_of_nonneg_left hIM (mul_nonneg hC.le hM)
  change ang v ^ p * (Qplus F F v - F v * nu F v) ≤ _
  change (1 - η) * M * nu F v ≤ ang v ^ p * F v * nu F v at h2
  nlinarith only [h1, h2, h3]

private noncomputable def cFluxInt (h : ℝ → CPhase → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) t, (fluxNorm3D (h s)).toReal

private lemma c_flux_interval {h : ℝ → CPhase → ℝ} {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hi : IntegrableOn (fun s => (fluxNorm3D (h s)).toReal) (Icc 0 T) volume) :
    cFluxInt h b - cFluxInt h a =
      ∫ s in Icc a b, (fluxNorm3D (h s)).toReal := by
  let f := fun s => (fluxNorm3D (h s)).toReal
  have hi₁ : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl (hab.trans hb)))
  have hi₂ : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hi.mono_set (Icc_subset_Icc ha hb))
  have he := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (ha.trans hab)] at he
  unfold cFluxInt
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he.symm)

private lemma c_characteristic_step
    {p η C T : ℝ} (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h : ℝ → CPhase → ℝ} (hT : 0 ≤ T) (hh : IsMild3DSolOn p T h) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ δ →
        let X := C * (cFluxInt h b - cFluxInt h a)
        0 ≤ X ∧ X ≤ η / 2 ∧
        ∀ M : ℝ, 0 ≤ M →
          (∀ s ∈ Icc a b, weightedNorm3D p (h s) ≤ M) →
          ∀ t ∈ Icc a b,
            ∀ᵐ z : CPhase ∂volume,
              ∃ y : ℝ → ℝ, Continuous y ∧
                y a ≤ weightedNorm3D p (h a) ∧
                y t = ang z.2 ^ p * |h t z| ∧
                ∀ c ∈ Icc a t, (∀ s ∈ Icc c t, (1 - η) * M ≤ y s) →
                  y t - y c ≤ X * M := by
  obtain ⟨A, hA, hAb⟩ := hh.bounded
  obtain ⟨K, hK, hKf⟩ := c_flux_constant hp
  let L := K * A + 1
  have hL : 0 < L := by unfold L; positivity
  let f := fun s => (fluxNorm3D (h s)).toReal
  have hf : ∀ s ∈ Icc (0 : ℝ) T, fluxNorm3D (h s) ≤ ENNReal.ofReal L := by
    intro s hs
    exact (hKf A hA _ (hAb s hs)).trans
      (ENNReal.ofReal_le_ofReal (by unfold L; linarith))
  have hf' : ∀ s ∈ Icc (0 : ℝ) T, f s ≤ L := by
    intro s hs
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf s hs)).trans
      (le_of_eq (ENNReal.toReal_ofReal hL.le))
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  have hi : IntegrableOn f (Icc (0 : ℝ) T) volume := by
    have hc : IntegrableOn (fun _ : ℝ => L) (Icc (0 : ℝ) T) volume :=
      integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := T)).ne
    apply hc.mono' (c_flux_meas hh.meas).ennreal_toReal.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn s)]
    exact hf' s hs
  refine ⟨η / 2 / (C * L), by positivity, ?_⟩
  intro a b ha hab hb hd
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha hb
  have hdiff := c_flux_interval (h := h) ha hab hb hi
  have hdn : 0 ≤ cFluxInt h b - cFluxInt h a := by
    rw [hdiff]
    exact integral_nonneg hfn
  have hdu : cFluxInt h b - cFluxInt h a ≤ L * (b - a) := by
    rw [hdiff]
    calc
      (∫ s in Icc a b, f s) ≤ ∫ _s in Icc a b, L := by
        apply integral_mono_ae (hi.mono_set hsub)
          (integrableOn_const (measure_Icc_lt_top (a := a) (b := b)).ne)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact hf' s (hsub hs)
      _ = L * (b - a) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
  refine ⟨mul_nonneg hC.le hdn, ?_, ?_⟩
  · have hd' := (le_div_iff₀ (mul_pos hC hL)).mp hd
    nlinarith only [mul_le_mul_of_nonneg_left hdu hC.le, hd']
  intro M hM hMb t ht
  have hMb' : ∀ s ∈ Icc a b, weightedSupENN3D p (h s) ≤ ENNReal.ofReal M :=
    fun s hs => c_sup_le (c_finite hh (hsub hs)) (hMb s hs)
  have haT : a ∈ Icc (0 : ℝ) T := ⟨ha, hab.trans hb⟩
  have htT := hsub ht
  have hstart := c_ae_bound (c_norm_nonneg p (h a))
    (c_sup_le (c_finite hh haT) le_rfl)
  have hgood := hh.mild_eq.and
    (((c_shift_mp a).quasiMeasurePreserving.ae hstart).and
      (c_good_lines hh.meas hMb'))
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hgood] with z hz
  let w := shift3D (-t) z
  let W := ang w.2 ^ p
  let F := fun s => Q (fun u => h s ((shift3D s w).1, u)) w.2
  have hw : ∀ r ∈ Icc (0 : ℝ) T,
      IntervalIntegrable F volume 0 r ∧
      h r (shift3D r w) = h 0 w + ∫ s in (0 : ℝ)..r, F s := hz.1
  have hwT := (hw T ⟨hT, le_rfl⟩).1
  let d := fun r : ℝ => max 0 (min r T)
  have hdmem : ∀ r, d r ∈ Icc (0 : ℝ) T :=
    fun r => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hdc : Continuous d := by unfold d; fun_prop
  have hprim : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, F s) (Icc 0 T) := by
    have hiF : IntegrableOn F (uIcc (0 : ℝ) T) volume := by
      rw [uIcc_of_le hT]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hwT
    rw [← uIcc_of_le hT]
    first
    | exact continuousOn_primitive_interval hiF
    | exact intervalIntegral.continuousOn_primitive_interval hiF
  let y := fun r => W * (h 0 w + ∫ s in (0 : ℝ)..d r, F s)
  have hy : Continuous y :=
    continuous_const.mul (continuous_const.add (hprim.comp_continuous hdc hdmem))
  have hye : ∀ r ∈ Icc (0 : ℝ) T, y r = W * h r (shift3D r w) := by
    intro r hr
    have hdr : d r = r := by
      unfold d
      rw [min_eq_left hr.2, max_eq_right hr.1]
    unfold y
    rw [hdr, (hw r hr).2]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · rw [hye a haT]
    have hstart' : W * |h a (shift3D a w)| ≤ weightedNorm3D p (h a) := hz.2.1
    rwa [abs_of_nonneg (hh.nonneg a haT _)] at hstart'
  · have he : shift3D t w = z := by
      unfold w
      rw [c_shift_add, neg_add_cancel, c_shift_zero]
    rw [hye t htT, he, abs_of_nonneg (hh.nonneg t htT z)]
    rfl
  intro c hc hhigh
  have hcT : c ∈ Icc (0 : ℝ) T := ⟨ha.trans hc.1, hc.2.trans htT.2⟩
  have hct : Icc c t ⊆ Icc a b := Icc_subset_Icc hc.1 ht.2
  have hi₁ := (hw c hcT).1
  have hi₂ := (hw t htT).1
  have hi₃ := hi₁.symm.trans hi₂
  have hi₄ : IntegrableOn F (Icc c t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mp hi₃
  have he : y t - y c = ∫ s in Icc c t, W * F s := by
    rw [hye t htT, hye c hcT, (hw t htT).2, (hw c hcT).2,
      integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc.2,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₃]
    ring
  have hline : ∀ᵐ s ∂volume.restrict (Icc a b),
      weightedSupENNVel p (fun v => h s ((shift3D s w).1, v)) ≤ ENNReal.ofReal M ∧
      cMoment h s (shift3D s w).1 ≤ fluxNorm3D (h s) := hz.2.2
  have hline' := hline.filter_mono
    (ae_mono (Measure.restrict_mono hct le_rfl))
  have hif : IntegrableOn f (Icc c t) volume := hi.mono_set (hct.trans hsub)
  rw [he]
  calc
    (∫ s in Icc c t, W * F s) ≤ ∫ s in Icc c t, C * M * f s := by
      apply integral_mono_ae (hi₄.const_mul W) (hif.const_mul (C * M))
      filter_upwards [hline', ae_restrict_mem measurableSet_Icc] with s hs hs'
      have hsT := hsub (hct hs')
      have hhi := hhigh s hs'
      rw [hye s hsT] at hhi
      exact c_gain_on_line hp hη' hC hgain hM (c_slice_meas hh.meas s)
        (hh.nonneg s hsT) hs.1 hs.2
        (ne_of_lt (lt_of_le_of_lt (hf s hsT) ENNReal.ofReal_lt_top)) hhi
    _ ≤ ∫ s in Icc a b, C * M * f s := by
      exact setIntegral_mono_set ((hi.mono_set hsub).const_mul (C * M))
        (ae_of_all _ fun s => mul_nonneg (mul_nonneg hC.le hM) (hfn s))
        (ae_of_all _ fun _ hx => hct hx)
    _ = C * (cFluxInt h b - cFluxInt h a) * M := by
      rw [integral_const_mul, hdiff]
      unfold f
      ring

private lemma c_short_algebra {η X M N : ℝ}
    (hη : 0 < η) (hη' : η < 1 / 2)
    (hX : 0 ≤ X) (hX' : X ≤ η / 2)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hs : M ≤ max N ((1 - η) * M) + X * M) :
    M ≤ N * Real.exp (η⁻¹ * X) := by
  have hn : M ≤ N + X * M := by
    rcases le_total ((1 - η) * M) N with h | h
    · rwa [max_eq_left h] at hs
    · rw [max_eq_right h] at hs
      have hm : M = 0 := by
        by_contra hne
        have hm' := lt_of_le_of_ne hM (Ne.symm hne)
        have hxη : X < η := by linarith
        nlinarith [mul_lt_mul_of_pos_right hxη hm']
      rw [hm]
      simp [hN]
  have hx : X ≤ 1 / 2 := by linarith
  have hm2 : M ≤ 2 * N := by
    nlinarith [mul_le_mul_of_nonneg_right hx hM]
  have hi : 2 ≤ η⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hη).mpr (by linarith)
  have he : 1 + 2 * X ≤ Real.exp (η⁻¹ * X) := by
    have h := mul_le_mul_of_nonneg_right hi hX
    linarith [Real.add_one_le_exp (η⁻¹ * X)]
  calc
    M ≤ N * (1 + 2 * X) := by
      nlinarith [mul_le_mul_of_nonneg_left hm2 hX]
    _ ≤ N * Real.exp (η⁻¹ * X) := mul_le_mul_of_nonneg_left he hN

private lemma c_growth
    {p η C T : ℝ} (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h : ℝ → CPhase → ℝ} (hT : 0 ≤ T) (hh : IsMild3DSolOn p T h) :
    ∀ t ∈ Icc (0 : ℝ) T,
      weightedNorm3D p (h t) ≤
        η⁻¹ * weightedNorm3D p (h 0) *
          Real.exp (η⁻¹ * C * cFluxInt h t) := by
  obtain ⟨δ, hδ, hstep⟩ := c_characteristic_step hp hη hη' hC hgain hT hh
  obtain ⟨P, hP, hb⟩ := hh.bounded
  let m := fun t => weightedNorm3D p (h t)
  have hm : ∀ t, 0 ≤ m t := fun t => c_norm_nonneg _ _
  have hshort : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ δ →
      m b ≤ m a * Real.exp (η⁻¹ * (C * (cFluxInt h b - cFluxInt h a))) := by
    intro a b ha hab hbT hd
    let S := m '' Icc a b
    let M := sSup S
    have hne : S.Nonempty := ⟨m a, a, ⟨le_rfl, hab⟩, rfl⟩
    have hbd : BddAbove S := by
      refine ⟨P, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact c_norm_le hP (hb t ⟨ha.trans ht.1, ht.2.trans hbT⟩)
    have hle : ∀ s ∈ Icc a b, m s ≤ M := by
      intro s hs
      exact le_csSup hbd (show m s ∈ S from ⟨s, hs, rfl⟩)
    have hM := (hm a).trans (hle a ⟨le_rfl, hab⟩)
    let X := C * (cFluxInt h b - cFluxInt h a)
    obtain ⟨hX, hX', hy⟩ := hstep a b ha hab hbT hd
    have hsup : M ≤ max (m a) ((1 - η) * M) + X * M := by
      apply csSup_le hne
      rintro _ ⟨t, ht, rfl⟩
      have hR : 0 ≤ max (m a) ((1 - η) * M) + X * M :=
        add_nonneg ((hm a).trans (le_max_left _ _)) (mul_nonneg hX hM)
      apply c_norm_le hR
      apply c_bound_of_ae
      filter_upwards [hy M hM hle t ht] with z hz
      obtain ⟨y, hcont, hya, hyt, hseg⟩ := hz
      rw [← hyt]
      exact (c_primitive_comparison ht.1 hcont (mul_nonneg hX hM) hseg).trans
        (add_le_add_left (max_le_max hya le_rfl) _)
    exact (hle b ⟨hab, le_rfl⟩).trans
      (c_short_algebra hη hη' hX hX' hM (hm a) hsup)
  have hzero : cFluxInt h 0 = 0 := by
    simp [cFluxInt]
  have hind : ∀ n : ℕ, ∀ b ∈ Icc (0 : ℝ) T, b ≤ (n : ℝ) * δ →
      m b ≤ m 0 * Real.exp (η⁻¹ * C * cFluxInt h b) := by
    intro n
    induction n with
    | zero =>
      intro b hb' hbδ
      simp only [Nat.cast_zero, zero_mul] at hbδ
      have he := le_antisymm hbδ hb'.1
      subst b
      simp [hzero]
    | succ n ih =>
      intro b hb' hbδ
      rw [Nat.cast_succ, add_mul, one_mul] at hbδ
      let a := max 0 (b - δ)
      have ha : 0 ≤ a := le_max_left _ _
      have hab : a ≤ b := max_le hb'.1 (by linarith)
      have had : a ≤ (n : ℝ) * δ := by
        apply max_le (by positivity)
        linarith
      have hd : b - a ≤ δ := by
        have := le_max_right (0 : ℝ) (b - δ)
        change b - max 0 (b - δ) ≤ δ
        linarith
      have ih' := ih a ⟨ha, hab.trans hb'.2⟩ had
      calc
        m b ≤ m a * Real.exp (η⁻¹ * (C * (cFluxInt h b - cFluxInt h a))) :=
          hshort a b ha hab hb'.2 hd
        _ ≤ (m 0 * Real.exp (η⁻¹ * C * cFluxInt h a)) *
            Real.exp (η⁻¹ * (C * (cFluxInt h b - cFluxInt h a))) :=
          mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
        _ = m 0 * Real.exp (η⁻¹ * C * cFluxInt h b) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  have htn := (div_lt_iff₀ hδ).mp hn
  have hi : 1 ≤ η⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hη).mpr (by linarith)
  refine (hind n t ht htn.le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (hm 0) hi) (Real.exp_pos _).le

private lemma c_gap_decay {T U : ℝ} (hT : 0 < T) (hU : 0 ≤ U)
    (E A : ℕ → ℝ → ℝ)
    (hi : ∀ n, IntegrableOn (E n) (Icc (0 : ℝ) T) volume)
    (hn : ∀ n t, t ∈ Icc (0 : ℝ) T → 0 ≤ A n t)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, E 0 t + A 0 t ≤ U)
    (hs : ∀ n t, t ∈ Icc (0 : ℝ) T →
      E (n + 1) t + A (n + 1) t ≤
        A n t + (∫ s in Icc (0 : ℝ) T, E n s) / (2 * T)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ d : ℝ, (∀ n, d ≤ E n t) → d ≤ 0 := by
  let S := fun (n : ℕ) (t : ℝ) => ∑ i ∈ Finset.range n, E i t
  have hzero : ∀ t, S 0 t = 0 := by simp [S]
  have hsucc : ∀ n t, S (n + 1) t = S n t + E n t := by
    intro n t
    exact Finset.sum_range_succ _ _
  have hsi : ∀ n, IntegrableOn (S n) (Icc (0 : ℝ) T) volume := by
    intro n
    induction n with
    | zero =>
      simp only [funext hzero]
      exact integrable_zero _ _ _
    | succ n ih =>
      rw [funext (hsucc n)]
      exact ih.add (hi n)
  have htel : ∀ n t, t ∈ Icc (0 : ℝ) T →
      S (n + 1) t + A n t ≤
        U + (∫ s in Icc (0 : ℝ) T, S n s) / (2 * T) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [hsucc, hzero]
      simp only [funext hzero, integral_zero, zero_div, add_zero, zero_add]
      exact hb t ht
    | succ n ih =>
      intro t ht
      have he : (∫ s in Icc (0 : ℝ) T, S (n + 1) s) =
          (∫ s in Icc (0 : ℝ) T, S n s) +
            ∫ s in Icc (0 : ℝ) T, E n s := by
        simp only [hsucc n]
        exact integral_add (hsi n) (hi n)
      rw [hsucc (n + 1), he, add_div]
      linarith only [ih t ht, hs n t ht]
  have hbound : ∀ n t, t ∈ Icc (0 : ℝ) T → S n t ≤ 2 * U := by
    intro n
    induction n with
    | zero =>
      intro t _
      rw [hzero]
      positivity
    | succ n ih =>
      intro t ht
      have hI : (∫ s in Icc (0 : ℝ) T, S n s) ≤ 2 * U * T := by
        calc
          _ ≤ ∫ _s in Icc (0 : ℝ) T, 2 * U := by
            apply integral_mono_ae (hsi n)
              (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := T)).ne)
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
            exact ih s hs'
          _ = 2 * U * T := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
      have hI' : (∫ s in Icc (0 : ℝ) T, S n s) / (2 * T) ≤ U :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hI])
      linarith only [htel n t ht, hn n t ht, hI']
  intro t ht d hd
  by_contra! hpos
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * U / d)
  have hlow : ∀ m : ℕ, (m : ℝ) * d ≤ S m t := by
    intro m
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hsucc]
      exact add_le_add ih (hd m)
  exact (not_le_of_gt ((div_lt_iff₀ hpos).mp hn'))
    ((hlow n).trans (hbound n t ht))

private abbrev CFamily := ℝ → CPhase → ℝ

private def CBox (p T B : ℝ) (f : CFamily) : Prop :=
  Measurable (Function.uncurry f) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ f t z ∧ ang z.2 ^ p * f t z ≤ B

private def CBelow (T : ℝ) (f g : CFamily) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t z ≤ g t z

private noncomputable def cGap (f g : CFamily) (t : ℝ) : ℝ :=
  ∫ z : CPhase, ang z.2 ^ 2 * |f t z - g t z|

private lemma c_box_sup {p T B : ℝ} {f : CFamily}
    (hf : CBox p T B f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    weightedSupENN3D p (f t) ≤ ENNReal.ofReal B := by
  apply c_bound_of_ae
  filter_upwards with z
  rw [abs_of_nonneg (hf.2 t ht z).1]
  exact (hf.2 t ht z).2

private lemma c_gap_integrable {p T B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Integrable (fun z : CPhase => ang z.2 ^ 2 * |f t z - g t z|) volume :=
  c_weight_integrable hp (add_nonneg hB hB)
    ((c_slice_meas hf.1 t).sub (c_slice_meas hg.1 t))
    (c_sub_bound hB hB (c_box_sup hf ht) (c_box_sup hg ht))

private lemma c_gap_mono {p T B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {l u f g : CFamily} (hl : CBox p T B l) (hu : CBox p T B u)
    (hlf : CBelow T l f) (hfu : CBelow T f u)
    (hlg : CBelow T l g) (hgu : CBelow T g u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    cGap f g t ≤ cGap l u t := by
  apply integral_mono_of_nonneg
    (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (c_gap_integrable hp hB hl hu ht)
  filter_upwards with z
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h₁ := hlf t ht z
  have h₂ := hfu t ht z
  have h₃ := hlg t ht z
  have h₄ := hgu t ht z
  rw [abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma c_gap_zero {p T B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (he : cGap f g t ≤ 0) :
    f t =ᵐ[volume] g t := by
  have hn : ∀ᵐ z : CPhase ∂volume, 0 ≤ ang z.2 ^ 2 * |f t z - g t z| :=
    ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    (c_gap_integrable hp hB hf hg ht)).mp
    (le_antisymm he (integral_nonneg_of_ae hn))
  filter_upwards [hz] with z hz'
  have hv : 0 < ang z.2 ^ 2 := pow_pos (ang_pos _) _
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp hz').resolve_left hv.ne'))

private lemma c_box_sandwich {p T B : ℝ}
    (l u : ℕ → CFamily)
    (hl : ∀ n, CBox p T B (l n))
    (hu : ∀ n, CBox p T B (u n))
    (hlu : ∀ n m, CBelow T (l n) (u m)) :
    ∃ f : CFamily, CBox p T B f ∧
      ∀ n, CBelow T (l n) f ∧ CBelow T f (u n) := by
  let F := fun z : ℝ × CPhase => ⨆ n : ℕ, ENNReal.ofReal (l n z.1 z.2)
  let f := fun t z => (F (t, z)).toReal
  have hm : Measurable F := by
    apply Measurable.iSup
    intro n
    exact (hl n).1.ennreal_ofReal
  have hupper : ∀ n, CBelow T f (u n) := by
    intro n t ht z
    have h : F (t, z) ≤ ENNReal.ofReal (u n t z) :=
      iSup_le fun m => ENNReal.ofReal_le_ofReal (hlu m n t ht z)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (le_of_eq (ENNReal.toReal_ofReal ((hu n).2 t ht z).1))
  have hlower : ∀ n, CBelow T (l n) f := by
    intro n t ht z
    have h : F (t, z) ≤ ENNReal.ofReal (u 0 t z) :=
      iSup_le fun m => ENNReal.ofReal_le_ofReal (hlu m 0 t ht z)
    have hfin : F (t, z) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top)
    have hle : ENNReal.ofReal (l n t z) ≤ F (t, z) :=
      le_iSup (fun m => ENNReal.ofReal (l m t z)) n
    have hreal := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_ofReal ((hl n).2 t ht z).1] at hreal
    exact hreal
  refine ⟨f, ⟨hm.ennreal_toReal, ?_⟩, fun n => ⟨hlower n, hupper n⟩⟩
  intro t ht z
  exact ⟨ENNReal.toReal_nonneg,
    (mul_le_mul_of_nonneg_left (hupper 0 t ht z)
      (Real.rpow_nonneg (ang_pos z.2).le p)).trans ((hu 0).2 t ht z).2⟩

private lemma c_lines_equal {T : ℝ} (hT : 0 < T) {f g : CFamily}
    (hf : ∀ᵐ z : CPhase ∂volume,
      ContinuousOn (fun t => f t (shift3D t z)) (Icc 0 T))
    (hg : ∀ᵐ z : CPhase ∂volume,
      ContinuousOn (fun t => g t (shift3D t z)) (Icc 0 T))
    (he : ∀ t ∈ Icc (0 : ℝ) T, f t =ᵐ[volume] g t) :
    ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      f t (shift3D t z) = g t (shift3D t z) := by
  let I := Icc (0 : ℝ) T
  letI : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  let s := TopologicalSpace.denseSeq I
  have hs : DenseRange s := TopologicalSpace.denseRange_denseSeq I
  have hall : ∀ᵐ z : CPhase ∂volume, ∀ n : ℕ,
      f (s n).1 (shift3D (s n).1 z) = g (s n).1 (shift3D (s n).1 z) :=
    ae_all_iff.mpr fun n =>
      (c_shift_mp (s n).1).quasiMeasurePreserving.ae (he _ (s n).2)
  filter_upwards [hf, hg, hall] with z hz hz' ha
  let S := {r : I | f r.1 (shift3D r.1 z) = g r.1 (shift3D r.1 z)}
  have hc : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp hz)
      (continuousOn_iff_continuous_restrict.mp hz')
  have hsub : range s ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact ha n
  intro t ht
  exact closure_minimal hsub hc (hs ⟨t, ht⟩)

private structure CDampedStep (p T B : ℝ) (h0 : CPhase → ℝ)
    (op : CFamily → CFamily → CFamily) (A : CFamily → CFamily → ℝ → ℝ) : Prop where
  maps : ∀ f g, CBox p T B f → CBox p T B g → CBox p T B (op f g)
  mono : ∀ f g f' g', CBox p T B f → CBox p T B g →
    CBox p T B f' → CBox p T B g' →
    CBelow T f f' → CBelow T g' g → CBelow T (op f g) (op f' g')
  initial : ∀ f, CBox p T B f → op f f 0 = h0
  cont : ∀ f, CBox p T B f → ∀ᵐ z : CPhase ∂volume,
    ContinuousOn (fun t => op f f t (shift3D t z)) (Icc 0 T)
  solve : ∀ f, CBox p T B f →
    (∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      op f f t (shift3D t z) = f t (shift3D t z)) → IsMild3DSolOn p T f
  bounded : ∃ U : ℝ, 0 ≤ U ∧ ∀ f g, CBox p T B f → CBox p T B g →
    CBelow T f g → ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ A f g t ∧ cGap f g t + A f g t ≤ U
  estimate : ∀ f g, CBox p T B f → CBox p T B g → CBelow T f g →
    IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      cGap (op f g) (op g f) t + A (op f g) (op g f) t ≤
        A f g t + (∫ s in Icc (0 : ℝ) T, cGap f g s) / (2 * T)

set_option maxHeartbeats 1600000 in
private lemma c_damped_fixed_point {p T B : ℝ} (hp : 6 < p)
    (hT : 0 < T) (hB : 0 ≤ B) {h0 : CPhase → ℝ}
    {op : CFamily → CFamily → CFamily} {A : CFamily → CFamily → ℝ → ℝ}
    (ho : CDampedStep p T B h0 op A) :
    ∃ h : CFamily, IsMild3DSolOn p T h ∧ h 0 = h0 ∧
      ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ B := by
  let bottom : CFamily := fun _ _ => 0
  let top : CFamily := fun _ z => B / ang z.2 ^ p
  have hb : CBox p T B bottom := by
    refine ⟨measurable_const, ?_⟩
    intro t ht z
    simp [bottom, hB]
  have ht : CBox p T B top := by
    refine ⟨?_, ?_⟩
    · unfold Function.uncurry top ang angR
      fun_prop
    · intro t ht z
      have ha := Real.rpow_pos_of_pos (ang_pos z.2) p
      refine ⟨div_nonneg hB ha.le, ?_⟩
      change ang z.2 ^ p * (B / ang z.2 ^ p) ≤ B
      rw [mul_div_cancel₀ _ ha.ne']
  have hbot : ∀ f, CBox p T B f → CBelow T bottom f :=
    fun f hf t h z => (hf.2 t h z).1
  have htop : ∀ f, CBox p T B f → CBelow T f top := by
    intro f hf t h z
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p)).mpr
    rw [mul_comm]
    exact (hf.2 t h z).2
  let pair : ℕ → CFamily × CFamily :=
    Nat.rec (motive := fun _ => CFamily × CFamily) (bottom, top)
      (fun _ v => (op v.1 v.2, op v.2 v.1))
  let l := fun n => (pair n).1
  let u := fun n => (pair n).2
  have hl : ∀ n, l (n + 1) = op (l n) (u n) := fun _ => rfl
  have hu : ∀ n, u (n + 1) = op (u n) (l n) := fun _ => rfl
  have hbox : ∀ n, CBox p T B (l n) ∧ CBox p T B (u n) := by
    intro n
    induction n with
    | zero => exact ⟨hb, ht⟩
    | succ n ih =>
      rw [hl, hu]
      exact ⟨ho.maps _ _ ih.1 ih.2, ho.maps _ _ ih.2 ih.1⟩
  have hcross : ∀ n m, CBelow T (l n) (u m) ∧ CBelow T (l m) (u n) := by
    intro n
    induction n with
    | zero =>
      intro m
      exact ⟨hbot _ (hbox m).2, htop _ (hbox m).1⟩
    | succ n ih =>
      intro m
      cases m with
      | zero =>
        exact ⟨htop _ (hbox (n + 1)).1, hbot _ (hbox (n + 1)).2⟩
      | succ m =>
        rw [hl n, hu m, hl m, hu n]
        exact ⟨ho.mono _ _ _ _ (hbox n).1 (hbox n).2 (hbox m).2 (hbox m).1
          (ih m).1 (ih m).2,
          ho.mono _ _ _ _ (hbox m).1 (hbox m).2 (hbox n).2 (hbox n).1
            (ih m).2 (ih m).1⟩
  obtain ⟨f, hf, hbetween⟩ := c_box_sandwich l u
    (fun n => (hbox n).1) (fun n => (hbox n).2) (fun n m => (hcross n m).1)
  have hmap : ∀ g, CBox p T B g →
      (∀ n, CBelow T (l n) g ∧ CBelow T g (u n)) →
      ∀ n, CBelow T (l n) (op g g) ∧ CBelow T (op g g) (u n) := by
    intro g hg hbound n
    cases n with
    | zero =>
      exact ⟨hbot _ (ho.maps _ _ hg hg), htop _ (ho.maps _ _ hg hg)⟩
    | succ n =>
      rw [hl, hu]
      exact ⟨ho.mono _ _ _ _ (hbox n).1 (hbox n).2 hg hg
        (hbound n).1 (hbound n).2,
        ho.mono _ _ _ _ hg hg (hbox n).2 (hbox n).1
          (hbound n).2 (hbound n).1⟩
  let g := op f f
  have hg : CBox p T B g := ho.maps _ _ hf hf
  have hgg : CBox p T B (op g g) := ho.maps _ _ hg hg
  have hgb := hmap f hf hbetween
  have hggb := hmap g hg hgb
  obtain ⟨U, hU, hub⟩ := ho.bounded
  let E := fun n => cGap (l n) (u n)
  let D := fun n => A (l n) (u n)
  have hest := fun n => ho.estimate _ _ (hbox n).1 (hbox n).2 (hcross n n).1
  have hbd := fun n => hub _ _ (hbox n).1 (hbox n).2 (hcross n n).1
  have hdec := c_gap_decay hT hU E D (fun n => (hest n).1)
    (fun n t h => (hbd n t h).1) (fun t h => (hbd 0 t h).2)
    (fun n t h => (hest n).2 t h)
  have he : ∀ t ∈ Icc (0 : ℝ) T, op g g t =ᵐ[volume] g t := by
    intro t h
    apply c_gap_zero hp hB hgg hg h
    apply hdec t h
    intro n
    exact c_gap_mono hp hB (hbox n).1 (hbox n).2
      (hggb n).1 (hggb n).2 (hgb n).1 (hgb n).2 h
  have hsol := ho.solve g hg (c_lines_equal hT (ho.cont g hg) (ho.cont f hf) he)
  exact ⟨g, hsol, ho.initial f hf, fun t h => c_norm_le hB (c_box_sup hg h)⟩

private lemma c_reset_initial {p T B : ℝ} {h : CFamily} {h0 : CPhase → ℝ}
    (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    (hh : IsMild3DSolOn p T h) (he : h 0 =ᵐ[volume] h0)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ B) :
    ∃ g : CFamily, IsMild3DSolOn p T g ∧ g 0 = h0 ∧
      ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (g t) ≤ B := by
  let g : CFamily := fun t => if t = 0 then h0 else h t
  have hg0 : g 0 = h0 := by simp [g]
  have hge : ∀ t, g t =ᵐ[volume] h t := by
    intro t
    by_cases ht : t = 0
    · subst t
      rw [hg0]
      exact he.symm
    · simp [g, ht]
  have hsup : ∀ t, weightedSupENN3D p (g t) = weightedSupENN3D p (h t) := by
    intro t
    unfold weightedSupENN3D
    apply essSup_congr_ae
    filter_upwards [hge t] with z hz
    rw [hz]
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, hg0, ?_⟩
  · have hg : Function.uncurry g =
        (fun z : ℝ × CPhase => if z.1 = 0 then h0 z.2 else h z.1 z.2) := by
      funext z
      by_cases hz : z.1 = 0 <;> simp [Function.uncurry, g, hz]
    rw [hg]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (hm.comp measurable_snd) hh.meas
  · intro t ht z
    by_cases htz : t = 0
    · subst t
      rw [hg0]
      exact hn z
    · simpa only [g, if_neg htz] using hh.nonneg t ht z
  · obtain ⟨M, hM, hMb⟩ := hh.bounded
    refine ⟨M, hM, ?_⟩
    intro t ht
    rw [hsup]
    exact hMb t ht
  · filter_upwards [hh.mild_eq, he] with z hz hez
    intro t ht
    let F := fun s => Q (fun w => h s ((shift3D s z).1, w)) z.2
    let G := fun s => Q (fun w => g s ((shift3D s z).1, w)) z.2
    have heq : F =ᵐ[volume.restrict (Ioc 0 t)] G := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs.1
      simp only [F, G, g, if_neg hs0]
    have hi : IntegrableOn F (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hz t ht).1
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (Integrable.congr hi heq), ?_⟩
    by_cases htz : t = 0
    · subst t
      simp [c_shift_zero]
    · have hgt : g t = h t := by simp [g, htz]
      rw [hgt, hg0, ← hez, (hz t ht).2,
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact congrArg (fun r => h 0 z + r) (integral_congr_ae heq)
  · intro t ht
    unfold weightedNorm3D
    rw [hsup]
    exact hb t ht

private def CDProfile (p B : ℝ) (F : Vec3 → ℝ) : Prop :=
  Measurable F ∧ ∀ v, 0 ≤ F v ∧ ang v ^ p * F v ≤ B

private noncomputable def cdE (p B : ℝ) (v : Vec3) : ℝ :=
  B * ang v ^ ((3 : ℝ) - p)

private noncomputable def cdJ (p B : ℝ) : ℝ :=
  ∫ v : Vec3, cdE p B v

private noncomputable def cdRate (p B : ℝ) (v : Vec3) : ℝ :=
  2 * ang v * cdJ p B

private noncomputable def cdCap (p B : ℝ) (v : Vec3) : ℝ :=
  B / ang v ^ p

private noncomputable def cdSource (p B : ℝ) (F G : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus F F v + (cdRate p B v - nu G v) * F v

private lemma cd_integral_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {g : X × Y → ℝ} (hg : Measurable g) :
    Measurable (fun x => ∫ y, g (x, y) ∂μ) := by
  first
  | exact hg.integral_prod_right'
  | exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma cd_profile {p B T : ℝ} {f : CFamily} (hf : CBox p T B f)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x : Torus3) :
    CDProfile p B (fun w => f s (x, w)) :=
  ⟨(c_slice_meas hf.1 s).comp (measurable_const.prodMk measurable_id),
    fun w => hf.2 s hs (x, w)⟩

private lemma cd_sup {p B : ℝ} {F : Vec3 → ℝ} (hf : CDProfile p B F) :
    weightedSupENNVel p F ≤ ENNReal.ofReal B := by
  unfold weightedSupENNVel
  refine essSup_le_of_ae_le _ ?_
  filter_upwards with v
  rw [abs_of_nonneg (hf.2 v).1]
  exact ENNReal.ofReal_le_ofReal (hf.2 v).2

private lemma cd_E_int {p : ℝ} (hp : 6 < p) (B : ℝ) :
    Integrable (cdE p B) volume :=
  (c_kernel_three hp).const_mul B

private lemma cd_E_phase {p : ℝ} (hp : 6 < p) (B : ℝ) :
    Integrable (fun z : CPhase => cdE p B z.2) volume := by
  have h := (c_kernel_aux (p := p - 1) (by linarith)).2
  rw [show (2 : ℝ) - (p - 1) = 3 - p by ring] at h
  exact h.const_mul B

private lemma cd_En {B : ℝ} (hB : 0 ≤ B) (p : ℝ) (v : Vec3) :
    0 ≤ cdE p B v :=
  mul_nonneg hB (Real.rpow_nonneg (ang_pos v).le _)

private lemma cd_Jn {B : ℝ} (hB : 0 ≤ B) (p : ℝ) :
    0 ≤ cdJ p B :=
  integral_nonneg (cd_En hB p)

private lemma cd_rn {B : ℝ} (hB : 0 ≤ B) (p : ℝ) (v : Vec3) :
    0 ≤ cdRate p B v :=
  mul_nonneg (mul_nonneg (by norm_num) (ang_pos v).le) (cd_Jn hB p)

private lemma cd_cap_eq (p B : ℝ) (v : Vec3) :
    ang v ^ p * cdCap p B v = B := by
  unfold cdCap
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (ang_pos v) p).ne']

private lemma cd_cap_le {p B a : ℝ} {v : Vec3} (ha : ang v ^ p * a ≤ B) :
    a ≤ cdCap p B v := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)).mpr
  rwa [mul_comm]

private lemma cd_three {p B a : ℝ} {v : Vec3} (ha : ang v ^ p * a ≤ B) :
    ang v ^ 3 * a ≤ cdE p B v := by
  calc
    ang v ^ 3 * a = ang v ^ ((3 : ℝ) - p) * (ang v ^ p * a) := by
      rw [← mul_assoc, ← Real.rpow_add (ang_pos v), sub_add_cancel]
      norm_cast
    _ ≤ ang v ^ ((3 : ℝ) - p) * B :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (ang_pos v).le _)
    _ = _ := mul_comm _ _

private lemma cd_powers (v : Vec3) :
    ang v ≤ ang v ^ 2 ∧ ang v ^ 2 ≤ ang v ^ 3 := by
  have h := one_le_ang v
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (ang v))]

private lemma cd_one {p B : ℝ} {F : Vec3 → ℝ} (hf : CDProfile p B F)
    (v : Vec3) : ang v * F v ≤ cdE p B v :=
  (mul_le_mul_of_nonneg_right ((cd_powers v).1.trans (cd_powers v).2)
    (hf.2 v).1).trans (cd_three (hf.2 v).2)

private lemma cd_dist (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  have h₁ := le_mul_of_one_le_right (ang_pos v).le (one_le_ang w)
  have h₂ := le_mul_of_one_le_left (ang_pos w).le (one_le_ang v)
  have h₃ := (norm_sub_le v w).trans (add_le_add (norm_le_ang v) (norm_le_ang w))
  nlinarith

private lemma cd_nu_data {p B : ℝ} (hp : 6 < p)
    {F : Vec3 → ℝ} (hf : CDProfile p B F) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * F w) volume ∧
      0 ≤ nu F v ∧ nu F v ≤ cdRate p B v := by
  have hn : ∀ w, 0 ≤ ‖v - w‖ * F w :=
    fun w => mul_nonneg (norm_nonneg _) (hf.2 w).1
  have hb : ∀ w, ‖v - w‖ * F w ≤ 2 * ang v * cdE p B w := by
    intro w
    calc
      _ ≤ 2 * ang v * ang w * F w :=
        mul_le_mul_of_nonneg_right (cd_dist v w) (hf.2 w).1
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (cd_one hf w)
          (mul_nonneg (by norm_num) (ang_pos v).le)
  have hi := (cd_E_int hp B).const_mul (2 * ang v)
  refine ⟨?_, integral_nonneg hn, ?_⟩
  · apply hi.mono'
    · exact (((measurable_const.sub measurable_id).norm).mul hf.1).aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (hn w)]
      exact hb w
  · unfold cdRate cdJ
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hn) hi (ae_of_all _ hb)

private lemma cd_plus_n {p B : ℝ} {F : Vec3 → ℝ} (hf : CDProfile p B F)
    (v : Vec3) : 0 ≤ Qplus F F v :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hf.2 _).1 (hf.2 _).1)

private lemma cd_cap_profile {p B : ℝ} (hB : 0 ≤ B) :
    CDProfile p B (cdCap p B) := by
  refine ⟨?_, fun v => ⟨div_nonneg hB (Real.rpow_nonneg (ang_pos v).le _),
    (cd_cap_eq p B v).le⟩⟩
  unfold cdCap ang angR
  fun_prop

private lemma cd_post_weight (v w : Vec3) (σ : Sphere2) :
    ang w ≤ ang (vPost v w σ.1) * ang (wPost v w σ.1) := by
  let x := vPost v w σ.1
  let y := wPost v w σ.1
  have he : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 :=
    norm_sq_vPost_add_wPost v w σ
  have hs : ang w ^ 2 ≤ (ang x * ang y) ^ 2 := by
    rw [mul_pow, ang_sq, ang_sq, ang_sq]
    nlinarith only [he, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  exact (sq_le_sq₀ (ang_pos w).le
    (mul_nonneg (ang_pos x).le (ang_pos y).le)).mp hs

set_option maxHeartbeats 600000 in
private lemma cd_plus_fin {p B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {F : Vec3 → ℝ} (hf : CDProfile p B F) (v : Vec3) :
    QplusENN F F v < ⊤ := by
  have hcap := cd_cap_profile (p := p) hB
  have hi := ((cd_nu_data hp hcap v).1).const_mul B
  have hn : ∀ w, 0 ≤ B * (‖v - w‖ * cdCap p B w) :=
    fun w => mul_nonneg hB (mul_nonneg (norm_nonneg _) (hcap.2 w).1)
  have hfin : (∫⁻ w : Vec3, ENNReal.ofReal (B * (‖v - w‖ * cdCap p B w))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ hfin
  unfold QplusENN
  apply lintegral_mono
  intro w
  calc
    _ ≤ ∫⁻ _σ : Sphere2, ENNReal.ofReal (B * (‖v - w‖ * cdCap p B w)) ∂sphereProb := by
      apply lintegral_mono
      intro σ
      let x := vPost v w σ.1
      let y := wPost v w σ.1
      have hw : ang w ^ p ≤ ang x ^ p * ang y ^ p := by
        rw [← Real.mul_rpow (ang_pos x).le (ang_pos y).le]
        exact Real.rpow_le_rpow (ang_pos w).le (cd_post_weight v w σ) (by linarith)
      have hxy : ang w ^ p * (F x * F y) ≤ B * B := by
        calc
          _ ≤ (ang x ^ p * ang y ^ p) * (F x * F y) :=
            mul_le_mul_of_nonneg_right hw (mul_nonneg (hf.2 x).1 (hf.2 y).1)
          _ = (ang x ^ p * F x) * (ang y ^ p * F y) := by ring
          _ ≤ _ := mul_le_mul (hf.2 x).2 (hf.2 y).2
            (mul_nonneg (Real.rpow_nonneg (ang_pos y).le _) (hf.2 y).1) hB
      have hxy' : F x * F y ≤ B * cdCap p B w := by
        unfold cdCap
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)).mpr
        rwa [mul_comm]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm B]
      exact mul_le_mul_of_nonneg_left hxy' (norm_nonneg _)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private lemma cd_plus_mono {p B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {F G : Vec3 → ℝ} (hf : CDProfile p B F) (hg : CDProfile p B G)
    (hle : ∀ v, F v ≤ G v) (v : Vec3) :
    Qplus F F v ≤ Qplus G G v := by
  have hfin := cd_plus_fin hp hB hg v
  rw [Qplus_eq_toReal_QplusENN hf.1 hf.1 (fun w => (hf.2 w).1)
      (fun w => (hf.2 w).1) (cd_plus_fin hp hB hf v),
    Qplus_eq_toReal_QplusENN hg.1 hg.1 (fun w => (hg.2 w).1)
      (fun w => (hg.2 w).1) hfin]
  apply ENNReal.toReal_mono hfin.ne
  unfold QplusENN
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro σ
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul (hle _) (hle _) (hf.2 _).1 (hg.2 _).1) (norm_nonneg _))

private lemma cd_nu_mono {p B : ℝ} (hp : 6 < p)
    {F G : Vec3 → ℝ} (hf : CDProfile p B F) (hg : CDProfile p B G)
    (hle : ∀ v, F v ≤ G v) (v : Vec3) :
    nu F v ≤ nu G v :=
  integral_mono (cd_nu_data hp hf v).1 (cd_nu_data hp hg v).1
    (fun w => mul_le_mul_of_nonneg_left (hle w) (norm_nonneg _))

private lemma cd_source_mono {p B : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {F G F' G' : Vec3 → ℝ}
    (hf : CDProfile p B F) (hg : CDProfile p B G)
    (hf' : CDProfile p B F') (hg' : CDProfile p B G')
    (hff : ∀ w, F w ≤ F' w) (hgg : ∀ w, G' w ≤ G w) (v : Vec3) :
    cdSource p B F G v ≤ cdSource p B F' G' v := by
  unfold cdSource
  exact add_le_add (cd_plus_mono hp hB hf hf' hff v)
    (mul_le_mul (sub_le_sub_left (cd_nu_mono hp hg' hg hgg v) _)
      (hff v) (hf.2 v).1 (sub_nonneg.mpr (cd_nu_data hp hg' v).2.2))

private lemma cd_gain_bound {p B η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {F : Vec3 → ℝ} (hf : CDProfile p B F) (v : Vec3) :
    ang v ^ p * Qplus F F v ≤ B * ((1 - η) * nu F v + C * cdJ p B) ∧
    ang v ^ p * Qplus F F v ≤ B * ((2 + C) * cdJ p B * ang v) := by
  have hi := c_velocity_integrable hp hB hf.1 (cd_sup hf)
  have hn : ∀ w, 0 ≤ F w := fun w => (hf.2 w).1
  have hν := (cd_nu_data hp hf v).2
  have hI : 0 ≤ ∫ w, ang w * F w :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (hn w)
  have hIJ : (∫ w, ang w * F w) ≤ cdJ p B :=
    integral_mono hi (cd_E_int hp B) (cd_one hf)
  have hw : weightedNormVel p F ≤ B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cd_sup hf)).trans
      (le_of_eq (ENNReal.toReal_ofReal hB))
  have hh := hgain F hf.1 hn (lt_of_le_of_lt (cd_sup hf)
    ENNReal.ofReal_lt_top) hi v
  have hb : ang v ^ p * Qplus F F v ≤
      B * ((1 - η) * nu F v + C * cdJ p B) := by
    refine hh.trans (mul_le_mul hw (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hIJ hC.le)) ?_ hB)
    exact add_nonneg (mul_nonneg (by linarith) hν.1) (mul_nonneg hC.le hI)
  refine ⟨hb, hb.trans (mul_le_mul_of_nonneg_left ?_ hB)⟩
  have hr := hν.2
  unfold cdRate at hr
  nlinarith only [hr, mul_nonneg hη.le hν.1,
    mul_le_mul_of_nonneg_left (one_le_ang v) (mul_nonneg hC.le (cd_Jn hB p))]

private lemma cd_source_bound {p B η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {F G : Vec3 → ℝ} (hf : CDProfile p B F) (hg : CDProfile p B G) (v : Vec3) :
    0 ≤ cdSource p B F G v ∧
    cdSource p B F G v ≤ ((4 + C) * cdJ p B * ang v) * cdCap p B v := by
  have hν := (cd_nu_data hp hg v).2
  have hr := cd_rn hB p v
  have hw := Real.rpow_pos_of_pos (ang_pos v) p
  refine ⟨add_nonneg (cd_plus_n hf v)
    (mul_nonneg (sub_nonneg.mpr hν.2) (hf.2 v).1), ?_⟩
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [mul_left_comm (ang v ^ p) ((4 + C) * cdJ p B * ang v), cd_cap_eq]
  have hq := (cd_gain_bound hp hB hη hη' hC hgain hf v).2
  have h₁ := mul_le_mul_of_nonneg_left (hf.2 v).2 hr
  have h₂ := mul_nonneg (mul_nonneg hw.le hν.1) (hf.2 v).1
  unfold cdSource cdRate at *
  nlinarith only [hq, h₁, h₂]

private lemma cd_source_meas {X : Type*} [MeasurableSpace X] (p B : ℝ)
    {F G : X × Vec3 → ℝ} (hf : Measurable F) (hg : Measurable G)
    {v : X → Vec3} (hv : Measurable v) :
    Measurable (fun x =>
      cdSource p B (fun w => F (x, w)) (fun w => G (x, w)) (v x)) := by
  have hν : Measurable (fun x => nu (fun w => G (x, w)) (v x)) := by
    let H := fun z : X × Vec3 => ‖v z.1 - z.2‖ * G z
    have hH : Measurable H := by unfold H; fun_prop
    exact cd_integral_meas volume hH
  have hq : Measurable (fun x =>
      Qplus (fun w => F (x, w)) (fun w => F (x, w)) (v x)) := by
    let H := fun z : (X × Vec3) × Sphere2 =>
      ‖v z.1.1 - z.1.2‖ *
        (F (z.1.1, vPost (v z.1.1) z.1.2 z.2.1) *
          F (z.1.1, wPost (v z.1.1) z.1.2 z.2.1))
    have hH : Measurable H := by unfold H vPost wPost; fun_prop
    exact cd_integral_meas volume (cd_integral_meas sphereProb hH)
  have hr : Measurable (fun x => cdRate p B (v x)) := by
    unfold cdRate ang angR
    fun_prop
  exact hq.add ((hr.sub hν).mul (hf.comp (measurable_id.prodMk hv)))

private noncomputable def cdS (p B : ℝ) (f g : CFamily) : CFamily :=
  fun s z => cdSource p B (fun w => f s (z.1, w)) (fun w => g s (z.1, w)) z.2

private lemma cd_S_meas {p B T : ℝ} {f g : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g) :
    Measurable (Function.uncurry (cdS p B f g)) := by
  have hm : Measurable (fun z : (ℝ × CPhase) × Vec3 =>
      (z.1.1, z.1.2.1, z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  exact cd_source_meas p B (hf.1.comp hm) (hg.1.comp hm)
    (show Measurable (fun z : ℝ × CPhase => z.2.2) from measurable_snd.snd)

private lemma cd_S_mono {p B T : ℝ} (hp : 6 < p) (hB : 0 ≤ B)
    {f g f' g' : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g)
    (hf' : CBox p T B f') (hg' : CBox p T B g')
    (hff : CBelow T f f') (hgg : CBelow T g' g) :
    CBelow T (cdS p B f g) (cdS p B f' g') := by
  intro s hs z
  exact cd_source_mono hp hB (cd_profile hf hs z.1) (cd_profile hg hs z.1)
    (cd_profile hf' hs z.1) (cd_profile hg' hs z.1)
    (fun w => hff s hs (z.1, w)) (fun w => hgg s hs (z.1, w)) z.2

private noncomputable def cdPath (r a : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-r * t) * (a + ∫ s in Icc (0 : ℝ) t, Real.exp (r * s) * F s)

private lemma cd_prim_cont {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hi : IntegrableOn F (Icc (0 : ℝ) T) volume) :
    ContinuousOn (fun t => ∫ s in Icc (0 : ℝ) t, F s) (Icc 0 T) := by
  have hi' : IntegrableOn F (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le hT]
    exact hi
  have hc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, F s) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    first
    | exact continuousOn_primitive_interval hi'
    | exact intervalIntegral.continuousOn_primitive_interval hi'
  apply hc.congr
  intro t ht
  change (∫ s in Icc (0 : ℝ) t, F s) = ∫ s in (0 : ℝ)..t, F s
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]

private lemma cd_path_zero (r a : ℝ) (F : ℝ → ℝ) :
    cdPath r a F 0 = a := by
  simp [cdPath]

private lemma cd_path_cont {T r a : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hi : IntegrableOn (fun s => Real.exp (r * s) * F s) (Icc (0 : ℝ) T) volume) :
    ContinuousOn (cdPath r a F) (Icc 0 T) := by
  exact (show Continuous (fun t => Real.exp (-r * t)) by fun_prop).continuousOn.mul
    (continuousOn_const.add (cd_prim_cont hT hi))

private lemma cd_path_mono {t r a : ℝ} {F G : ℝ → ℝ}
    (hi : IntegrableOn (fun s => Real.exp (r * s) * F s) (Icc (0 : ℝ) t) volume)
    (hj : IntegrableOn (fun s => Real.exp (r * s) * G s) (Icc (0 : ℝ) t) volume)
    (hle : ∀ s ∈ Icc (0 : ℝ) t, F s ≤ G s) :
    cdPath r a F t ≤ cdPath r a G t := by
  unfold cdPath
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add le_rfl
  apply integral_mono_ae hi hj
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact mul_le_mul_of_nonneg_left (hle s hs) (Real.exp_pos _).le

private lemma cd_path_nonneg {t r a : ℝ} {F : ℝ → ℝ}
    (ha : 0 ≤ a) (hn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s) :
    0 ≤ cdPath r a F t := by
  unfold cdPath
  refine mul_nonneg (Real.exp_pos _).le (add_nonneg ha (integral_nonneg_of_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact mul_nonneg (Real.exp_pos _).le (hn s hs)

set_option maxHeartbeats 800000 in
private lemma cd_path_eq {t r a : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hi : IntegrableOn (fun s => Real.exp (r * s) * F s) (Icc (0 : ℝ) t) volume) :
    cdPath r a F t = a + ∫ s in Icc (0 : ℝ) t, (F s - r * cdPath r a F s) := by
  let y := fun s : ℝ => Real.exp (-r * s)
  let y' := fun s : ℝ => -r * Real.exp (-r * s)
  let w' := fun s : ℝ => Real.exp (r * s) * F s
  let w := fun s : ℝ => a + ∫ u in Icc (0 : ℝ) s, w' u
  have hyc : Continuous y' := by unfold y'; fun_prop
  have hyd : ∀ s, HasDerivAt y (y' s) s := by
    intro s
    have hd := ((hasDerivAt_id' s).const_mul (-r)).exp
    simpa only [y, y', mul_one, mul_comm] using hd
  have hy : ∀ s ∈ Icc (0 : ℝ) t, y s = y 0 + ∫ u in (0 : ℝ)..s, y' u := by
    intro s _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := s) (f := y) (f' := y')
      (fun u _ => hyd u) (hyc.intervalIntegrable _ _)
    rw [h]
    ring
  have hw0 : w 0 = a := by simp [w]
  have hw : ∀ s ∈ Icc (0 : ℝ) t, w s = w 0 + ∫ u in (0 : ℝ)..s, w' u := by
    intro s hs
    rw [hw0, intervalIntegral.integral_of_le hs.1]
    unfold w
    rw [integral_Icc_eq_integral_Ioc]
  have hwi : IntervalIntegrable w' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hi
  have he := ac_prod_sub_eq_integral ht (hyc.intervalIntegrable _ _) hwi hy hw
  have hy0 : y 0 = 1 := by simp [y]
  rw [hy0, hw0, one_mul, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc] at he
  have hid : ∀ s, y' s * w s + y s * w' s = F s - r * cdPath r a F s := by
    intro s
    have hex : Real.exp (-r * s) * Real.exp (r * s) = 1 := by
      rw [← Real.exp_add, show -r * s + r * s = 0 by ring, Real.exp_zero]
    change -r * Real.exp (-r * s) * w s +
      Real.exp (-r * s) * (Real.exp (r * s) * F s) =
      F s - r * (Real.exp (-r * s) * w s)
    rw [← mul_assoc (Real.exp (-r * s)) (Real.exp (r * s)), hex]
    ring
  simp_rw [hid] at he
  change y t * w t = _
  linarith only [he]

private noncomputable def cdLine (H : CFamily) (z : CPhase) (s : ℝ) : ℝ :=
  H s (shift3D s z)

private noncomputable def cdRaw (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) (z : CPhase) (t : ℝ) : ℝ :=
  cdPath (cdRate p B z.2) (h0 z) (cdLine (cdS p B f g) z) t

private noncomputable def cdOp (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) : CFamily :=
  fun t z => min (cdCap p B z.2) (cdRaw p B h0 f g (shift3D (-t) z) t)

private lemma cd_op_line (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) (z : CPhase) (t : ℝ) :
    cdOp p B h0 f g t (shift3D t z) =
      min (cdCap p B z.2) (cdRaw p B h0 f g z t) := by
  unfold cdOp
  rw [c_shift_add, add_neg_cancel, c_shift_zero]
  rfl

private lemma cd_line_meas {H : CFamily} (hm : Measurable (Function.uncurry H))
    (z : CPhase) : Measurable (cdLine H z) :=
  hm.comp (measurable_id.prodMk
    (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)))

set_option maxHeartbeats 800000 in
private lemma cd_op_meas {p B T : ℝ} {h0 : CPhase → ℝ} (hm : Measurable h0)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g) :
    Measurable (Function.uncurry (cdOp p B h0 f g)) := by
  let H := cdS p B f g
  have hH : Measurable (Function.uncurry H) := cd_S_meas hf hg
  let w := fun q : ℝ × CPhase => shift3D (-q.1) q.2
  have hw : Measurable w :=
    c_shift_cont.measurable.comp (measurable_fst.neg.prodMk measurable_snd)
  let r := fun q : ℝ × CPhase => cdRate p B (w q).2
  have hr : Measurable r := by
    unfold r cdRate ang angR
    fun_prop
  let K := fun q : (ℝ × CPhase) × ℝ =>
    Real.exp (r q.1 * q.2) * H q.2 (shift3D q.2 (w q.1))
  have hK : Measurable K := by
    have hval : Measurable (fun q : (ℝ × CPhase) × ℝ =>
        H q.2 (shift3D q.2 (w q.1))) :=
      hH.comp (measurable_snd.prodMk (c_shift_cont.measurable.comp
        (measurable_snd.prodMk (hw.comp measurable_fst))))
    exact (((hr.comp measurable_fst).mul measurable_snd).exp).mul hval
  let S := {q : (ℝ × CPhase) × ℝ | q.2 ∈ Icc (0 : ℝ) q.1.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hi : Measurable (fun q : ℝ × CPhase =>
      ∫ s in Icc (0 : ℝ) q.1, K (q, s)) := by
    have he : (fun q : ℝ × CPhase => ∫ s in Icc (0 : ℝ) q.1, K (q, s)) =
        (fun q => ∫ s : ℝ, S.indicator K (q, s)) := by
      funext q
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with s
      change (Icc (0 : ℝ) q.1).indicator (fun u => K (q, u)) s =
        S.indicator K (q, s)
      by_cases hs : s ∈ Icc (0 : ℝ) q.1
      · rw [Set.indicator_of_mem hs,
          Set.indicator_of_mem (show (q, s) ∈ S from hs)]
      · rw [Set.indicator_of_notMem hs,
          Set.indicator_of_notMem (show (q, s) ∉ S from hs)]
    rw [he]
    exact cd_integral_meas volume (hK.indicator hS)
  have hc : Measurable (fun q : ℝ × CPhase => cdCap p B q.2.2) := by
    unfold cdCap ang angR
    fun_prop
  exact hc.min (((hr.neg.mul measurable_fst).exp).mul ((hm.comp hw).add hi))

private lemma cd_time_int {t : ℝ} {F : ℝ → ℝ} {M : ℝ}
    (hm : Measurable F) (hb : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s ∧ F s ≤ M) :
    IntegrableOn F (Icc (0 : ℝ) t) volume := by
  have hi : IntegrableOn (fun _ : ℝ => M) (Icc (0 : ℝ) t) volume :=
    integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := t)).ne
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hb s hs).1]
  exact (hb s hs).2

private lemma cd_line_data {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (z : CPhase) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let F := cdLine (cdS p B f g) z
    (∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s) ∧
    IntegrableOn F (Icc (0 : ℝ) t) volume ∧
    IntegrableOn (fun s => Real.exp (cdRate p B z.2 * s) * F s)
      (Icc (0 : ℝ) t) volume := by
  let F := cdLine (cdS p B f g) z
  let M := ((4 + C) * cdJ p B * ang z.2) * cdCap p B z.2
  have hm : Measurable F := cd_line_meas (cd_S_meas hf hg) z
  have hb : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s ∧ F s ≤ M := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    exact cd_source_bound hp hB hη hη' hC hgain
      (cd_profile hf hs' (shift3D s z).1) (cd_profile hg hs' (shift3D s z).1) z.2
  refine ⟨fun s hs => (hb s hs).1, cd_time_int hm hb, ?_⟩
  apply cd_time_int (M := Real.exp (cdRate p B z.2 * t) * M)
    (((measurable_const.mul measurable_id).exp).mul hm)
  intro s hs
  exact ⟨mul_nonneg (Real.exp_pos _).le (hb s hs).1,
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2
      (cd_rn hB p z.2))) (hb s hs).2 (hb s hs).1 (Real.exp_pos _).le⟩

private lemma cd_maps {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g) :
    CBox p T B (cdOp p B h0 f g) := by
  refine ⟨cd_op_meas hm hf hg, ?_⟩
  intro t ht z
  have hd := cd_line_data hp hB hη hη' hC hgain hf hg (shift3D (-t) z) ht
  refine ⟨le_min (cd_cap_profile (p := p) hB |>.2 z.2).1
    (cd_path_nonneg (hn _) hd.1), ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (Real.rpow_nonneg (ang_pos z.2).le p)).trans (cd_cap_eq p B z.2).le

private lemma cd_mono {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (h0 : CPhase → ℝ) {f g f' g' : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g)
    (hf' : CBox p T B f') (hg' : CBox p T B g')
    (hff : CBelow T f f') (hgg : CBelow T g' g) :
    CBelow T (cdOp p B h0 f g) (cdOp p B h0 f' g') := by
  intro t ht z
  let w := shift3D (-t) z
  have hi := (cd_line_data hp hB hη hη' hC hgain hf hg w ht).2.2
  have hj := (cd_line_data hp hB hη hη' hC hgain hf' hg' w ht).2.2
  apply min_le_min le_rfl
  apply cd_path_mono hi hj
  intro s hs
  exact cd_S_mono hp hB hf hg hf' hg' hff hgg s
    ⟨hs.1, hs.2.trans ht.2⟩ (shift3D s w)

private lemma cd_initial {p B P : ℝ} (hPB : P ≤ B)
    {h0 : CPhase → ℝ} (hb : ∀ z, ang z.2 ^ p * h0 z ≤ P)
    (f : CFamily) : cdOp p B h0 f f 0 = h0 := by
  funext z
  unfold cdOp cdRaw
  rw [neg_zero, c_shift_zero, cd_path_zero, min_eq_right (cd_cap_le ((hb z).trans hPB))]

private lemma cd_cont {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 ≤ T)
    (h0 : CPhase → ℝ) {f : CFamily} (hf : CBox p T B f) (z : CPhase) :
    ContinuousOn (fun t => cdOp p B h0 f f t (shift3D t z)) (Icc 0 T) := by
  simp_rw [cd_op_line]
  have hc : ContinuousOn (cdRaw p B h0 f f z) (Icc 0 T) :=
    cd_path_cont (a := h0 z) hT
      (cd_line_data hp hB hη hη' hC hgain hf hf z ⟨hT, le_rfl⟩).2.2
  have hmin : Continuous (fun y : ℝ => min (cdCap p B z.2) y) := by
    fun_prop
  exact hmin.comp_continuousOn hc

set_option maxHeartbeats 800000 in
private lemma cd_scalar_upper {T r a L D : ℝ} {F : ℝ → ℝ}
    (hT : 0 ≤ T) (ha : a ≤ L) (hD : 0 ≤ D)
    (hi : IntegrableOn F (Icc (0 : ℝ) T) volume)
    (hj : IntegrableOn (fun s => Real.exp (r * s) * F s) (Icc (0 : ℝ) T) volume)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, L ≤ cdPath r a F s →
      F s - r * cdPath r a F s ≤ D) :
    cdPath r a F T ≤ L + D * T := by
  let y := cdPath r a F
  let q := fun s => F s - r * y s
  have hy : ContinuousOn y (Icc 0 T) := cd_path_cont hT hj
  have hiy : IntegrableOn y (Icc 0 T) volume :=
    hy.integrableOn_compact isCompact_Icc
  have hiq : IntegrableOn q (Icc 0 T) volume := hi.sub (hiy.const_mul r)
  have he : ∀ s ∈ Icc (0 : ℝ) T, y s = a + ∫ u in (0 : ℝ)..s, q u := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    exact cd_path_eq hs.1 (hj.mono_set (Icc_subset_Icc le_rfl hs.2))
  let d := fun s : ℝ => max 0 (min s T)
  have hd : Continuous d := by unfold d; fun_prop
  have hmem : ∀ s, d s ∈ Icc (0 : ℝ) T :=
    fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have heq : ∀ s ∈ Icc (0 : ℝ) T, d s = s := by
    intro s hs
    unfold d
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hc : Continuous (fun s => y (d s)) := hy.comp_continuous hd hmem
  have hstep : ∀ c ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc c T, L ≤ y (d s)) →
      y (d T) - y (d c) ≤ D * T := by
    intro c hc' hhigh
    have hsub : Icc c T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hc'.1 le_rfl
    have hi₁ : IntervalIntegrable q volume 0 c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc'.1).mpr
        (hiq.mono_set (Icc_subset_Icc le_rfl hc'.2))
    have hi₂ : IntervalIntegrable q volume c T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc'.2).mpr (hiq.mono_set hsub)
    calc
      _ = ∫ s in Icc c T, q s := by
        rw [heq T ⟨hT, le_rfl⟩, heq c hc', he T ⟨hT, le_rfl⟩, he c hc',
          ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
          intervalIntegral.integral_of_le hc'.2, integral_Icc_eq_integral_Ioc]
        ring
      _ ≤ ∫ _s in Icc c T, D := by
        apply integral_mono_ae (hiq.mono_set hsub)
          (integrableOn_const (measure_Icc_lt_top (a := c) (b := T)).ne)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h := hhigh s hs
        rw [heq s (hsub hs)] at h
        exact hb s (hsub hs) h
      _ ≤ D * T := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hc'.2), smul_eq_mul]
        nlinarith only [mul_nonneg hD hc'.1]
  have h := c_primitive_comparison hT hc (mul_nonneg hD hT) hstep
  rw [heq T ⟨hT, le_rfl⟩, heq 0 ⟨le_rfl, hT⟩] at h
  have hzero : y 0 = a := cd_path_zero _ _ _
  rwa [hzero, max_eq_right ha] at h

set_option maxHeartbeats 1000000 in
private lemma cd_solve {p B T η C P : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 ≤ T)
    (hP : P ≤ (1 - η) * B) (hsmall : C * cdJ p B * T ≤ η)
    {h0 : CPhase → ℝ} (hb : ∀ z, ang z.2 ^ p * h0 z ≤ P)
    {f : CFamily} (hf : CBox p T B f)
    (he : ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      cdOp p B h0 f f t (shift3D t z) = f t (shift3D t z)) :
    IsMild3DSolOn p T f := by
  have hPB : P ≤ B := hP.trans (by nlinarith [mul_nonneg hη.le hB])
  refine ⟨hf.1, fun t ht z => (hf.2 t ht z).1,
    ⟨B, hB, fun _ ht => c_box_sup hf ht⟩, ?_⟩
  filter_upwards [he] with z hz
  let W := ang z.2 ^ p
  let r := cdRate p B z.2
  let F := cdLine (cdS p B f f) z
  let y := cdPath r (h0 z) F
  let L := (1 - η) * B / W
  let D := B * (C * cdJ p B) / W
  have hW : 0 < W := Real.rpow_pos_of_pos (ang_pos z.2) _
  have hJ := cd_Jn hB p
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : h0 z ≤ L := by
    apply (le_div_iff₀ hW).mpr
    rw [mul_comm]
    exact (hb z).trans hP
  have hcap : L ≤ cdCap p B z.2 := by
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hη.le hB]) hW.le
  have hfix : ∀ s ∈ Icc (0 : ℝ) T,
      f s (shift3D s z) = min (cdCap p B z.2) (y s) := by
    intro s hs
    rw [← hz s hs, cd_op_line]
    rfl
  have hhigh : ∀ s ∈ Icc (0 : ℝ) T, L ≤ y s → F s - r * y s ≤ D := by
    intro s hs hys
    let G := fun w => f s ((shift3D s z).1, w)
    have hg : CDProfile p B G := cd_profile hf hs _
    have hν := (cd_nu_data hp hg z.2).2.1
    have hq := (cd_gain_bound hp hB hη hη' hC hgain hg z.2).1
    have hg₁ : L ≤ G z.2 := by
      change L ≤ f s (shift3D s z)
      rw [hfix s hs]
      exact le_min hcap hys
    have hg₂ : G z.2 ≤ y s := by
      change f s (shift3D s z) ≤ y s
      rw [hfix s hs]
      exact min_le_right _ _
    have hlow : (1 - η) * B ≤ G z.2 * W := (div_le_iff₀ hW).mp hg₁
    have hr : 0 ≤ r := cd_rn hB p z.2
    apply (le_div_iff₀ hW).mpr
    change (Qplus G G z.2 + (r - nu G z.2) * G z.2 - r * y s) * W ≤ _
    change W * Qplus G G z.2 ≤ _ at hq
    nlinarith only [hq, mul_le_mul_of_nonneg_right hlow hν,
      mul_le_mul_of_nonneg_right hg₂ (mul_nonneg hr hW.le)]
  have hraw : ∀ s ∈ Icc (0 : ℝ) T, y s = f s (shift3D s z) := by
    intro s hs
    have hd := cd_line_data hp hB hη hη' hC hgain hf hf z hs
    have hupper : y s ≤ L + D * s :=
      cd_scalar_upper hs.1 hL hD hd.2.1 hd.2.2
        (fun u hu => hhigh u ⟨hu.1, hu.2.trans hs.2⟩)
    have hle : L + D * s ≤ cdCap p B z.2 := by
      unfold L D cdCap
      rw [div_mul_eq_mul_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hW.le
      have hsm := (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hC.le hJ)).trans hsmall
      nlinarith only [mul_le_mul_of_nonneg_left hsm hB]
    rw [hfix s hs, min_eq_right (hupper.trans hle)]
  have hzero : f 0 z = h0 z := by
    have h := hz 0 ⟨le_rfl, hT⟩
    rw [c_shift_zero, cd_initial hPB hb] at h
    exact h.symm
  intro t ht
  have hd := cd_line_data hp hB hη hη' hC hgain hf hf z ht
  have hy : ContinuousOn y (Icc 0 t) := cd_path_cont ht.1 hd.2.2
  have hiy : IntegrableOn y (Icc 0 t) volume := hy.integrableOn_compact isCompact_Icc
  let q := fun s => Q (fun w => f s ((shift3D s z).1, w)) z.2
  have heq : (fun s => F s - r * y s) =ᵐ[volume.restrict (Icc 0 t)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [hraw s ⟨hs.1, hs.2.trans ht.2⟩]
    change Qplus (fun w => f s ((shift3D s z).1, w))
        (fun w => f s ((shift3D s z).1, w)) z.2 +
      (r - nu (fun w => f s ((shift3D s z).1, w)) z.2) * f s (shift3D s z) -
        r * f s (shift3D s z) =
      Qplus (fun w => f s ((shift3D s z).1, w))
        (fun w => f s ((shift3D s z).1, w)) z.2 -
      f s (shift3D s z) * nu (fun w => f s ((shift3D s z).1, w)) z.2
    ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (Integrable.congr (hd.2.1.sub (hiy.const_mul r)) heq), ?_⟩
  rw [← hraw t ht, hzero, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc]
  change y t = h0 z + ∫ s in Icc (0 : ℝ) t, q s
  rw [← integral_congr_ae heq]
  exact cd_path_eq ht.1 hd.2.2

private abbrev CDCollision := (Vec3 × Vec3) × Sphere2

private noncomputable abbrev cdMeasure : Measure CDCollision :=
  ((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb

private lemma cd_triple {g : CDCollision → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂cdMeasure) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, g ((v, w), σ) ∂sphereProb := by
  rw [lintegral_prod _ hg.aemeasurable]
  have hm : Measurable (fun z : Vec3 × Vec3 =>
      ∫⁻ σ, g (z, σ) ∂sphereProb) := hg.lintegral_prod_right'
  exact lintegral_prod _ hm.aemeasurable

private noncomputable def cdPair (K : CDCollision → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ang z.1.1 ^ 2 * (‖z.1.1 - z.1.2‖ * K z)) ∂cdMeasure

set_option maxHeartbeats 600000 in
private lemma cd_pair_sum {K : CDCollision → ℝ}
    (hK : Measurable K) (hn : ∀ z, 0 ≤ K z)
    (hsym : ∀ v w : Vec3, ∀ σ : Sphere2, K ((v, w), σ) = K ((w, v), σ)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        ENNReal.ofReal ((ang v ^ 2 + ang w ^ 2) * K ((v, w), σ)) ∂sphereProb) =
      cdPair K + cdPair K := by
  let a := fun z : CDCollision =>
    ENNReal.ofReal (ang z.1.1 ^ 2 * (‖z.1.1 - z.1.2‖ * K z))
  let b := fun z : CDCollision =>
    ENNReal.ofReal (ang z.1.2 ^ 2 * (‖z.1.1 - z.1.2‖ * K z))
  have ha : Measurable a := by unfold a ang angR; fun_prop
  have hb : Measurable b := by unfold b ang angR; fun_prop
  have hswap : (∫⁻ z, b z ∂cdMeasure) = ∫⁻ z, a z ∂cdMeasure := by
    rw [cd_triple hb, lintegral_prod _ ha.aemeasurable]
    have hm : Measurable (fun z : Vec3 × Vec3 =>
        ∫⁻ σ, a (z, σ) ∂sphereProb) := ha.lintegral_prod_right'
    rw [lintegral_prod_symm _ hm.aemeasurable]
    apply lintegral_congr
    intro v
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro σ
    change ENNReal.ofReal (ang w ^ 2 * (‖v - w‖ * K ((v, w), σ))) =
      ENNReal.ofReal (ang w ^ 2 * (‖w - v‖ * K ((w, v), σ)))
    rw [norm_sub_rev v w, hsym v w σ]
  have hab : Measurable (fun z => a z + b z) := ha.add hb
  calc
    _ = ∫⁻ z, a z + b z ∂cdMeasure := by
      rw [cd_triple hab]
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro w
      apply lintegral_congr
      intro σ
      change ENNReal.ofReal ‖v - w‖ *
          ENNReal.ofReal ((ang v ^ 2 + ang w ^ 2) * K ((v, w), σ)) =
        ENNReal.ofReal (ang v ^ 2 * (‖v - w‖ * K ((v, w), σ))) +
          ENNReal.ofReal (ang w ^ 2 * (‖v - w‖ * K ((v, w), σ)))
      have h := mul_nonneg (norm_nonneg (v - w)) (hn ((v, w), σ))
      rw [← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) h) (mul_nonneg (sq_nonneg _) h)]
      congr 1
      ring
    _ = _ := by
      rw [lintegral_add_left ha, hswap]
      rfl

private noncomputable def cdGainPair (F : Vec3 → ℝ) (z : CDCollision) : ℝ :=
  F (vPost z.1.1 z.1.2 z.2.1) * F (wPost z.1.1 z.1.2 z.2.1)

private noncomputable def cdLossPair (F : Vec3 → ℝ) (z : CDCollision) : ℝ :=
  F z.1.1 * F z.1.2

set_option maxHeartbeats 600000 in
private lemma cd_exchange {p B : ℝ} {F : Vec3 → ℝ} (hf : CDProfile p B F) :
    cdPair (cdGainPair F) = cdPair (cdLossPair F) := by
  have hm := hf.1
  have hn : ∀ v, 0 ≤ F v := fun v => (hf.2 v).1
  have hg : Measurable (cdGainPair F) := by
    unfold cdGainPair vPost wPost
    fun_prop
  have hl : Measurable (cdLossPair F) := by unfold cdLossPair; fun_prop
  have h₁ := cd_pair_sum hg (fun z => mul_nonneg (hn _) (hn _)) (by
    intro v w σ
    simp only [cdGainPair, vPost, wPost]
    rw [add_comm v w, norm_sub_rev v w])
  have h₂ := cd_pair_sum hl (fun z => mul_nonneg (hn _) (hn _)) (by
    intro v w σ
    exact mul_comm _ _)
  have hinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
        ang v ^ 2 + ang w ^ 2 := by
    intro v w σ
    simp only [ang_sq]
    linarith [norm_sq_vPost_add_wPost v w σ]
  have he := collision_exchange_lintegral
    (fun v w x y => ENNReal.ofReal ((ang v ^ 2 + ang w ^ 2) * (F x * F y)))
    (by unfold ang angR; fun_prop)
  simp only [hinv] at he
  have hd := h₁.symm.trans (he.trans h₂)
  rw [← two_mul, ← two_mul] at hd
  have hd' := congrArg (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x) hd
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    one_mul] using hd'

private lemma cd_pair_eval {K : CDCollision → ℝ} (hm : Measurable K) :
    cdPair K = ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2) *
      ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * K ((v, w), σ)) ∂sphereProb := by
  have h : Measurable (fun z : CDCollision =>
      ENNReal.ofReal (ang z.1.1 ^ 2 * (‖z.1.1 - z.1.2‖ * K z))) := by
    unfold ang angR
    fun_prop
  unfold cdPair
  rw [cd_triple h]
  apply lintegral_congr
  intro v
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro σ
  exact ENNReal.ofReal_mul (sq_nonneg _)

private lemma cd_vel_int {p B L : ℝ} (hp : 6 < p)
    {F : Vec3 → ℝ} (hm : Measurable F)
    (hb : ∀ v, 0 ≤ F v ∧ F v ≤ L * cdE p B v) :
    Integrable F volume := by
  apply ((cd_E_int hp B).const_mul L).mono' hm.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (hb v).1]
  exact (hb v).2

set_option maxHeartbeats 1000000 in
private lemma cd_cancel {p B η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {F : Vec3 → ℝ} (hf : CDProfile p B F) :
    Integrable (fun v => ang v ^ 2 * Q F v) volume ∧
      (∫ v : Vec3, ang v ^ 2 * Q F v) = 0 := by
  let G := fun v => ang v ^ 2 * Qplus F F v
  let L := fun v => ang v ^ 2 * (F v * nu F v)
  have hm := hf.1
  have hn : ∀ v, 0 ≤ F v := fun v => (hf.2 v).1
  have hJ := cd_Jn hB p
  have hG : Measurable G := by
    let K := fun z : (Vec3 × Vec3) × Sphere2 =>
      ‖z.1.1 - z.1.2‖ *
        (F (vPost z.1.1 z.1.2 z.2.1) * F (wPost z.1.1 z.1.2 z.2.1))
    have hK : Measurable K := by unfold K vPost wPost; fun_prop
    exact (measurable_ang.pow_const 2).mul
      (cd_integral_meas volume (cd_integral_meas sphereProb hK))
  have hL : Measurable L := by
    have hν : Measurable (nu F) := by
      have h : Measurable (fun z : Vec3 × Vec3 => ‖z.1 - z.2‖ * F z.2) := by
        fun_prop
      exact cd_integral_meas volume h
    exact (measurable_ang.pow_const 2).mul (hm.mul hν)
  have hnG : ∀ v, 0 ≤ G v := fun v => mul_nonneg (sq_nonneg _) (cd_plus_n hf v)
  have hnL : ∀ v, 0 ≤ L v := fun v =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hn v) (cd_nu_data hp hf v).2.1)
  have hiG : Integrable G volume := by
    apply cd_vel_int (B := B) (L := (2 + C) * cdJ p B) hp hG
    intro v
    have hq := (cd_gain_bound hp hB hη hη' hC hgain hf v).2
    have hw := Real.rpow_pos_of_pos (ang_pos v) p
    have hq' : Qplus F F v ≤ ((2 + C) * cdJ p B * ang v) * cdCap p B v := by
      apply (mul_le_mul_iff_right₀ hw).mp
      rw [mul_left_comm (ang v ^ p), cd_cap_eq, mul_comm _ B]
      exact hq
    refine ⟨hnG v, (mul_le_mul_of_nonneg_left hq' (sq_nonneg _)).trans ?_⟩
    have hd := cd_three (cd_cap_eq p B v).le
    nlinarith only [mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (2 + C) * cdJ p B by positivity)]
  have hiL : Integrable L volume := by
    apply cd_vel_int (B := B) (L := 2 * cdJ p B) hp hL
    intro v
    have hν := (cd_nu_data hp hf v).2.2
    unfold cdRate at hν
    refine ⟨hnL v, ?_⟩
    unfold L
    nlinarith only [mul_le_mul_of_nonneg_left hν
      (mul_nonneg (sq_nonneg (ang v)) (hn v)),
      mul_le_mul_of_nonneg_left (cd_three (hf.2 v).2) hJ]
  have heG : ENNReal.ofReal (∫ v, G v) = cdPair (cdGainPair F) := by
    have hmG : Measurable (cdGainPair F) := by
      unfold cdGainPair vPost wPost
      fun_prop
    rw [ofReal_integral_eq_lintegral_ofReal hiG (ae_of_all _ hnG), cd_pair_eval hmG]
    apply lintegral_congr
    intro v
    unfold G
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      Qplus_eq_toReal_QplusENN hm hm hn hn (cd_plus_fin hp hB hf v),
      ENNReal.ofReal_toReal (cd_plus_fin hp hB hf v).ne]
    rfl
  have heL : ENNReal.ofReal (∫ v, L v) = cdPair (cdLossPair F) := by
    have hmL : Measurable (cdLossPair F) := by unfold cdLossPair; fun_prop
    rw [ofReal_integral_eq_lintegral_ofReal hiL (ae_of_all _ hnL), cd_pair_eval hmL]
    apply lintegral_congr
    intro v
    unfold L
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (hn v)]
    congr 1
    unfold nu
    rw [ofReal_integral_eq_lintegral_ofReal (cd_nu_data hp hf v).1
      (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (hn w)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro w
    change _ = ∫⁻ _σ : Sphere2, ENNReal.ofReal (‖v - w‖ * (F v * F w)) ∂sphereProb
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (hn v),
      mul_left_comm]
  have he := congrArg ENNReal.toReal (heG.trans ((cd_exchange hf).trans heL.symm))
  rw [ENNReal.toReal_ofReal (integral_nonneg hnG),
    ENNReal.toReal_ofReal (integral_nonneg hnL)] at he
  have hd : (fun v => ang v ^ 2 * Q F v) = (fun v => G v - L v) := by
    funext v
    exact mul_sub _ _ _
  rw [hd]
  exact ⟨hiG.sub hiL, by rw [integral_sub hiG hiL, he, sub_self]⟩

private noncomputable def cdY (f g : CFamily) : CFamily :=
  fun s z => ang z.2 ^ 2 * |f s z - g s z|

private noncomputable def cdR (p B : ℝ) (f g : CFamily) : CFamily :=
  fun s z => cdRate p B z.2 * cdY f g s z

private noncomputable def cdH (p B : ℝ) (f g : CFamily) : CFamily :=
  fun s z => ang z.2 ^ 2 * (cdS p B g f s z - cdS p B f g s z)

private def CDBound (p B T L : ℝ) (H : CFamily) : Prop :=
  Measurable (Function.uncurry H) ∧
    ∀ s ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ H s z ∧ H s z ≤ L * cdE p B z.2

private lemma cd_Y_bound {p B T : ℝ} {f g : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g) (hle : CBelow T f g) :
    CDBound p B T 1 (cdY f g) := by
  refine ⟨?_, ?_⟩
  · have ha : Measurable (fun z : ℝ × CPhase => ang z.2.2 ^ 2) := by
      unfold ang angR
      fun_prop
    have hd : Measurable (fun z : ℝ × CPhase => f z.1 z.2 - g z.1 z.2) :=
      hf.1.sub hg.1
    have habs : Measurable (fun z : ℝ × CPhase => |f z.1 z.2 - g z.1 z.2|) := by
      simpa only [Real.norm_eq_abs] using hd.norm
    change Measurable (fun z : ℝ × CPhase =>
      ang z.2.2 ^ 2 * |f z.1 z.2 - g z.1 z.2|)
    exact ha.mul habs
  intro s hs z
  refine ⟨mul_nonneg (sq_nonneg _) (abs_nonneg _), ?_⟩
  unfold cdY
  rw [one_mul, abs_of_nonpos (sub_nonpos.mpr (hle s hs z)), neg_sub]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hf.2 s hs z).1)
    (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_right (cd_powers z.2).2
      (hg.2 s hs z).1).trans (cd_three (hg.2 s hs z).2))

private lemma cd_R_bound {p B T : ℝ} (hB : 0 ≤ B) {f g : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g) (hle : CBelow T f g) :
    CDBound p B T (2 * cdJ p B) (cdR p B f g) := by
  have hy := cd_Y_bound hf hg hle
  have hr : Measurable (fun z : ℝ × CPhase => cdRate p B z.2.2) := by
    unfold cdRate ang angR
    fun_prop
  refine ⟨hr.mul hy.1, ?_⟩
  intro s hs z
  refine ⟨mul_nonneg (cd_rn hB p _) (hy.2 s hs z).1, ?_⟩
  unfold cdR cdY
  rw [abs_of_nonpos (sub_nonpos.mpr (hle s hs z)), neg_sub]
  have hx := mul_le_mul_of_nonneg_left (sub_le_self (g s z) (hf.2 s hs z).1)
    (pow_nonneg (ang_pos z.2).le 3)
  have hd := hx.trans (cd_three (hg.2 s hs z).2)
  unfold cdRate
  nlinarith only [mul_le_mul_of_nonneg_left hd (cd_Jn hB p)]

private lemma cd_H_bound {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) :
    CDBound p B T ((4 + C) * cdJ p B) (cdH p B f g) := by
  have ha : Measurable (fun z : ℝ × CPhase => ang z.2.2 ^ 2) := by
    unfold ang angR
    fun_prop
  refine ⟨ha.mul ((cd_S_meas hg hf).sub (cd_S_meas hf hg)), ?_⟩
  intro s hs z
  have h₁ := cd_source_bound hp hB hη hη' hC hgain
    (cd_profile hf hs z.1) (cd_profile hg hs z.1) z.2
  have h₂ := cd_source_bound hp hB hη hη' hC hgain
    (cd_profile hg hs z.1) (cd_profile hf hs z.1) z.2
  have h₃ := cd_S_mono hp hB hf hg hg hf hle hle s hs z
  refine ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₃), ?_⟩
  have hd : cdS p B g f s z - cdS p B f g s z ≤
      ((4 + C) * cdJ p B * ang z.2) * cdCap p B z.2 :=
    (sub_le_self _ h₁.1).trans h₂.2
  have hJ := cd_Jn hB p
  unfold cdH
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (ang z.2)),
    mul_le_mul_of_nonneg_left (cd_three (cd_cap_eq p B z.2).le)
      (show 0 ≤ (4 + C) * cdJ p B by positivity)]

private lemma cd_slice_int {p B T L : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Integrable (H s) volume := by
  apply ((cd_E_phase hp B).const_mul L).mono'
    (c_slice_meas hh.1 s).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 s hs z).1]
  exact (hh.2 s hs z).2

private lemma cd_slice_vel {p B T L : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x : Torus3) :
    Integrable (fun v => H s (x, v)) volume :=
  cd_vel_int (B := B) (L := L) hp
    ((c_slice_meas hh.1 s).comp (measurable_const.prodMk measurable_id))
    (fun v => hh.2 s hs (x, v))

private lemma cd_mass_bound {p B T L : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    0 ≤ (∫ z, H s z) ∧
    (∫ z, H s z) ≤ L * ∫ z : CPhase, cdE p B z.2 := by
  refine ⟨integral_nonneg fun z => (hh.2 s hs z).1, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono (cd_slice_int hp hh hs) ((cd_E_phase hp B).const_mul L)
    (fun z => (hh.2 s hs z).2)

private lemma cd_mass_int {p B T L t : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H) (ht : t ≤ T) :
    IntegrableOn (fun s => ∫ z, H s z) (Icc (0 : ℝ) t) volume := by
  apply cd_time_int (M := L * ∫ z : CPhase, cdE p B z.2)
    (cd_integral_meas volume hh.1)
  intro s hs
  exact cd_mass_bound hp hh ⟨hs.1, hs.2.trans ht⟩

private lemma cd_line_int {p B T L t : ℝ}
    {H : CFamily} (hh : CDBound p B T L H) (ht : t ≤ T) (z : CPhase) :
    IntegrableOn (cdLine H z) (Icc (0 : ℝ) t) volume := by
  apply cd_time_int (M := L * cdE p B z.2) (cd_line_meas hh.1 z)
  intro s hs
  exact hh.2 s ⟨hs.1, hs.2.trans ht⟩ (shift3D s z)

private lemma cd_shift_mass (s : ℝ) {H : CPhase → ℝ} (hm : Measurable H) :
    (∫ z : CPhase, H (shift3D s z)) = ∫ z : CPhase, H z := by
  calc
    _ = ∫ z : CPhase, H z ∂(volume.map (shift3D s)) := by
      symm
      exact integral_map (c_shift_mp s).measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := by rw [(c_shift_mp s).map_eq]

private noncomputable def cdAcc (H : CFamily) (t : ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) t, ∫ z, H s z

set_option maxHeartbeats 800000 in
private lemma cd_acc_lines {p B T L t : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H) (ht : t ≤ T) :
    Integrable (fun z => ∫ s in Icc (0 : ℝ) t, cdLine H z s) volume ∧
    (∫ z, ∫ s in Icc (0 : ℝ) t, cdLine H z s) = cdAcc H t := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 t)
  haveI : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  let R := fun q : CPhase × ℝ => H q.2 (shift3D q.2 q.1)
  have hR : Measurable R :=
    hh.1.comp (measurable_snd.prodMk
      (c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)))
  have hi : Integrable R (volume.prod μ) := by
    apply (integrable_prod_iff hR.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => cd_line_int hh ht z, ?_⟩
    apply ((cd_E_phase hp B).const_mul (μ.real univ * L)).mono'
      (cd_integral_meas μ hR.norm).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ _s, L * cdE p B z.2 ∂μ := by
        apply integral_mono_ae (Integrable.norm (cd_line_int hh ht z))
          (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h := hh.2 s ⟨hs.1, hs.2.trans ht⟩ (shift3D s z)
        change ‖H s (shift3D s z)‖ ≤ L * cdE p B z.2
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2
      _ = _ := by rw [integral_const, smul_eq_mul, mul_assoc]
  refine ⟨hi.integral_norm_prod_left.mono'
    (cd_integral_meas μ hR).aestronglyMeasurable
    (ae_of_all _ fun z => norm_integral_le_integral_norm _), ?_⟩
  change (∫ z : CPhase, ∫ s, R (z, s) ∂μ) = cdAcc H t
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with s
  exact cd_shift_mass s (c_slice_meas hh.1 s)

set_option maxHeartbeats 800000 in
private lemma cd_vel_step {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x : Torus3) :
    (∫ v : Vec3, cdH p B f g s (x, v)) ≤
      (∫ v : Vec3, cdR p B f g s (x, v)) +
        4 * cdJ p B * ∫ v : Vec3, cdY f g s (x, v) := by
  let F := fun v => f s (x, v)
  let G := fun v => g s (x, v)
  let Y := fun v => cdY f g s (x, v)
  let R := fun v => cdR p B f g s (x, v)
  let H := fun v => cdH p B f g s (x, v)
  let M := ∫ v, Y v
  have hF : CDProfile p B F := cd_profile hf hs x
  have hG : CDProfile p B G := cd_profile hg hs x
  have hFG : ∀ v, F v ≤ G v := fun v => hle s hs (x, v)
  have hiY : Integrable Y volume := cd_slice_vel hp (cd_Y_bound hf hg hle) hs x
  have hiR : Integrable R volume := cd_slice_vel hp (cd_R_bound hB hf hg hle) hs x
  have hiH : Integrable H volume :=
    cd_slice_vel hp (cd_H_bound hp hB hη hη' hC hgain hf hg hle) hs x
  have hM : 0 ≤ M := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hν : ∀ v, nu G v - nu F v ≤ 2 * ang v * M := by
    intro v
    unfold nu M
    rw [← integral_sub (cd_nu_data hp hG v).1 (cd_nu_data hp hF v).1,
      ← integral_const_mul]
    apply integral_mono ((cd_nu_data hp hG v).1.sub (cd_nu_data hp hF v).1)
      (hiY.const_mul _)
    intro w
    change ‖v - w‖ * G w - ‖v - w‖ * F w ≤
      2 * ang v * (ang w ^ 2 * |F w - G w|)
    rw [← mul_sub, abs_of_nonpos (sub_nonpos.mpr (hFG w)), neg_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((cd_dist v w).trans (mul_le_mul_of_nonneg_left (cd_powers w).1
        (mul_nonneg (by norm_num) (ang_pos v).le))) (sub_nonneg.mpr (hFG w))
  obtain ⟨hiF, heF⟩ := cd_cancel hp hB hη hη' hC hgain hF
  obtain ⟨hiG, heG⟩ := cd_cancel hp hB hη hη' hC hgain hG
  have hpt : ∀ v, H v ≤
      (ang v ^ 2 * Q G v - ang v ^ 2 * Q F v) +
        (R v + (4 * M) * cdE p B v) := by
    intro v
    have h₁ := mul_le_mul_of_nonneg_left (hν v)
      (mul_nonneg (sq_nonneg (ang v)) (add_nonneg (hF.2 v).1 (hG.2 v).1))
    have h₂ := mul_le_mul_of_nonneg_right
      (add_le_add (cd_three (hF.2 v).2) (cd_three (hG.2 v).2)) hM
    change ang v ^ 2 * (cdSource p B G F v - cdSource p B F G v) ≤
      (ang v ^ 2 * Q G v - ang v ^ 2 * Q F v) +
        (cdRate p B v * (ang v ^ 2 * |F v - G v|) + 4 * M * cdE p B v)
    rw [abs_of_nonpos (sub_nonpos.mpr (hFG v)), neg_sub]
    unfold cdSource Q
    nlinarith only [h₁, h₂]
  have he := integral_mono hiH
    ((hiG.sub hiF).add (hiR.add ((cd_E_int hp B).const_mul (4 * M)))) hpt
  change (∫ v, H v) ≤ (∫ v, R v) + 4 * cdJ p B * M
  refine he.trans ?_
  change (∫ v, (ang v ^ 2 * Q G v - ang v ^ 2 * Q F v) +
    (R v + 4 * M * cdE p B v)) ≤ _
  have hidiff : Integrable
      (fun v => ang v ^ 2 * Q G v - ang v ^ 2 * Q F v) volume :=
    hiG.sub hiF
  have hisum : Integrable
      (fun v => R v + 4 * M * cdE p B v) volume :=
    hiR.add ((cd_E_int hp B).const_mul (4 * M))
  rw [integral_add hidiff hisum, integral_sub hiG hiF, heG, heF,
    integral_add hiR ((cd_E_int hp B).const_mul (4 * M)), integral_const_mul]
  unfold cdJ
  exact le_of_eq (by ring)

private lemma cd_space_step {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    (∫ z, cdH p B f g s z) ≤
      (∫ z, cdR p B f g s z) + 4 * cdJ p B * cGap f g s := by
  have hiY := cd_slice_int hp (cd_Y_bound hf hg hle) hs
  have hiR := cd_slice_int hp (cd_R_bound hB hf hg hle) hs
  have hiH := cd_slice_int hp (cd_H_bound hp hB hη hη' hC hgain hf hg hle) hs
  change Integrable (cdY f g s) ((volume : Measure Torus3).prod (volume : Measure Vec3)) at hiY
  change Integrable (cdR p B f g s) ((volume : Measure Torus3).prod (volume : Measure Vec3)) at hiR
  change Integrable (cdH p B f g s) ((volume : Measure Torus3).prod (volume : Measure Vec3)) at hiH
  change (∫ z, cdH p B f g s z ∂((volume : Measure Torus3).prod (volume : Measure Vec3))) ≤
    (∫ z, cdR p B f g s z ∂((volume : Measure Torus3).prod (volume : Measure Vec3))) +
      4 * cdJ p B * ∫ z, cdY f g s z ∂((volume : Measure Torus3).prod (volume : Measure Vec3))
  rw [integral_prod _ hiH, integral_prod _ hiR, integral_prod _ hiY,
    ← integral_const_mul, ← integral_add hiR.integral_prod_left
      (hiY.integral_prod_left.const_mul _)]
  exact integral_mono hiH.integral_prod_left
    (hiR.integral_prod_left.add (hiY.integral_prod_left.const_mul _))
    (cd_vel_step hp hB hη hη' hC hgain hf hg hle hs)

private lemma cd_path_balance {t r a : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hi : IntegrableOn F (Icc (0 : ℝ) t) volume)
    (hj : IntegrableOn (fun s => Real.exp (r * s) * F s) (Icc (0 : ℝ) t) volume) :
    IntegrableOn (fun s => r * cdPath r a F s) (Icc (0 : ℝ) t) volume ∧
    cdPath r a F t + (∫ s in Icc (0 : ℝ) t, r * cdPath r a F s) =
      a + ∫ s in Icc (0 : ℝ) t, F s := by
  have hc : ContinuousOn (cdPath r a F) (Icc 0 t) := cd_path_cont ht hj
  have hip : IntegrableOn (cdPath r a F) (Icc (0 : ℝ) t) volume :=
    hc.integrableOn_compact isCompact_Icc
  have hk : IntegrableOn (fun s => r * cdPath r a F s) (Icc (0 : ℝ) t) volume :=
    hip.const_mul r
  refine ⟨hk, ?_⟩
  have he := cd_path_eq (a := a) ht hj
  rw [integral_sub hi hk] at he
  linarith only [he]

private lemma cd_min_diff {a b c : ℝ} (hab : a ≤ b) :
    |min c a - min c b| ≤ b - a := by
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min le_rfl hab))]
  rcases le_total c a with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hab)]
    linarith
  · rw [min_eq_right h]
    linarith [min_le_right c b]

set_option maxHeartbeats 1200000 in
private lemma cd_line_step {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : CPhase) :
    let l := cdOp p B h0 f g
    let u := cdOp p B h0 g f
    cdY l u t (shift3D t z) + (∫ s in Icc (0 : ℝ) t, cdLine (cdR p B l u) z s) ≤
      ∫ s in Icc (0 : ℝ) t, cdLine (cdH p B f g) z s := by
  let l := cdOp p B h0 f g
  let u := cdOp p B h0 g f
  let F := cdLine (cdS p B f g) z
  let G := cdLine (cdS p B g f) z
  let r := cdRate p B z.2
  let a := h0 z
  let y := cdPath r a F
  let w := cdPath r a G
  let V := ang z.2 ^ 2
  have hV : 0 ≤ V := sq_nonneg _
  have hr : 0 ≤ r := cd_rn hB p _
  have hl : CBox p T B l := cd_maps hp hB hη hη' hC hgain hm hn hf hg
  have hu : CBox p T B u := cd_maps hp hB hη hη' hC hgain hm hn hg hf
  have hlu : CBelow T l u := cd_mono hp hB hη hη' hC hgain h0 hf hg hg hf hle hle
  have hR := cd_R_bound hB hl hu hlu
  have hF := cd_line_data hp hB hη hη' hC hgain hf hg z ht
  have hG := cd_line_data hp hB hη hη' hC hgain hg hf z ht
  have hyw : ∀ s ∈ Icc (0 : ℝ) t, y s ≤ w s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    apply cd_path_mono
      (cd_line_data hp hB hη hη' hC hgain hf hg z hs').2.2
      (cd_line_data hp hB hη hη' hC hgain hg hf z hs').2.2
    intro b hb
    exact cd_S_mono hp hB hf hg hg hf hle hle b
      ⟨hb.1, hb.2.trans hs'.2⟩ (shift3D b z)
  have hpt : ∀ s ∈ Icc (0 : ℝ) t,
      cdY l u s (shift3D s z) ≤ V * (w s - y s) := by
    intro s hs
    unfold cdY l u
    rw [cd_op_line, cd_op_line]
    exact mul_le_mul_of_nonneg_left (cd_min_diff (hyw s hs)) hV
  obtain ⟨hiy, hey⟩ := cd_path_balance (a := a) ht.1 hF.2.1 hF.2.2
  obtain ⟨hiw, hew⟩ := cd_path_balance (a := a) ht.1 hG.2.1 hG.2.2
  have hI : (∫ s in Icc (0 : ℝ) t, cdLine (cdR p B l u) z s) ≤
      V * ((∫ s in Icc (0 : ℝ) t, r * w s) - ∫ s in Icc (0 : ℝ) t, r * y s) := by
    rw [← integral_sub hiw hiy, ← integral_const_mul]
    apply integral_mono_ae (cd_line_int hR ht.2 z) ((hiw.sub hiy).const_mul V)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change r * cdY l u s (shift3D s z) ≤ V * (r * w s - r * y s)
    nlinarith only [mul_le_mul_of_nonneg_left (hpt s hs) hr]
  have hH : (∫ s in Icc (0 : ℝ) t, cdLine (cdH p B f g) z s) =
      V * ((∫ s in Icc (0 : ℝ) t, G s) - ∫ s in Icc (0 : ℝ) t, F s) := by
    change (∫ s in Icc (0 : ℝ) t, V * (G s - F s)) = _
    rw [integral_const_mul, integral_sub hG.2.1 hF.2.1]
  change cdY l u t (shift3D t z) + _ ≤ _
  rw [hH]
  change y t + (∫ s in Icc (0 : ℝ) t, r * y s) =
    a + ∫ s in Icc (0 : ℝ) t, F s at hey
  change w t + (∫ s in Icc (0 : ℝ) t, r * w s) =
    a + ∫ s in Icc (0 : ℝ) t, G s at hew
  nlinarith only [hpt t ⟨ht.1, le_rfl⟩, hI,
    congrArg (fun b : ℝ => V * b) hey, congrArg (fun b : ℝ => V * b) hew]

set_option maxHeartbeats 1000000 in
private lemma cd_estimate {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 < T)
    (hsmall : 4 * cdJ p B * (2 * T) ≤ 1)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) :
    IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      let l := cdOp p B h0 f g
      let u := cdOp p B h0 g f
      cGap l u t + cdAcc (cdR p B l u) t ≤
        cdAcc (cdR p B f g) t + (∫ s in Icc (0 : ℝ) T, cGap f g s) / (2 * T) := by
  have hY := cd_Y_bound hf hg hle
  have hR := cd_R_bound hB hf hg hle
  have hH := cd_H_bound hp hB hη hη' hC hgain hf hg hle
  have hiY : IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume :=
    cd_mass_int hp hY le_rfl
  refine ⟨hiY, ?_⟩
  intro t ht
  let l := cdOp p B h0 f g
  let u := cdOp p B h0 g f
  have hl : CBox p T B l := cd_maps hp hB hη hη' hC hgain hm hn hf hg
  have hu : CBox p T B u := cd_maps hp hB hη hη' hC hgain hm hn hg hf
  have hlu : CBelow T l u := cd_mono hp hB hη hη' hC hgain h0 hf hg hg hf hle hle
  have hY' := cd_Y_bound hl hu hlu
  have hR' := cd_R_bound hB hl hu hlu
  obtain ⟨hiR', heR'⟩ := cd_acc_lines hp hR' ht.2
  obtain ⟨hiH, heH⟩ := cd_acc_lines hp hH ht.2
  have hline : cGap l u t + cdAcc (cdR p B l u) t ≤ cdAcc (cdH p B f g) t := by
    have hmY := c_slice_meas hY'.1 t
    have hi : Integrable (fun z => cdY l u t (shift3D t z)) volume := by
      have hi' : Integrable (cdY l u t) (volume.map (shift3D t)) := by
        rw [(c_shift_mp t).map_eq]
        exact cd_slice_int hp hY' ht
      exact (integrable_map_measure hmY.aestronglyMeasurable
        (c_shift_mp t).measurable.aemeasurable).mp hi'
    change (∫ z, cdY l u t z) + _ ≤ _
    rw [← cd_shift_mass t hmY, ← heR', ← heH, ← integral_add hi hiR']
    exact integral_mono (hi.add hiR') hiH
      (fun z => cd_line_step hp hB hη hη' hC hgain hm hn hf hg hle ht z)
  refine hline.trans ?_
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hiR := cd_mass_int hp hR ht.2
  have hiY' := hiY.mono_set hsub
  have hnY : ∀ s, 0 ≤ cGap f g s :=
    fun s => integral_nonneg fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hJ := cd_Jn hB p
  calc
    cdAcc (cdH p B f g) t ≤
        ∫ s in Icc (0 : ℝ) t, (∫ z, cdR p B f g s z) + 4 * cdJ p B * cGap f g s := by
      apply integral_mono_ae (cd_mass_int hp hH ht.2)
        (hiR.add (hiY'.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact cd_space_step hp hB hη hη' hC hgain hf hg hle (hsub hs)
    _ = cdAcc (cdR p B f g) t + 4 * cdJ p B * ∫ s in Icc (0 : ℝ) t, cGap f g s := by
      rw [integral_add hiR (hiY'.const_mul _), integral_const_mul]
      rfl
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hmono : (∫ s in Icc (0 : ℝ) t, cGap f g s) ≤
          ∫ s in Icc (0 : ℝ) T, cGap f g s :=
        setIntegral_mono_set hiY (ae_of_all _ hnY)
          (ae_of_all _ fun _ hs => hsub hs)
      apply (le_div_iff₀ (by positivity : 0 < 2 * T)).mpr
      have hnI : 0 ≤ ∫ s in Icc (0 : ℝ) t, cGap f g s := integral_nonneg hnY
      nlinarith only [hmono, mul_le_mul_of_nonneg_right hsmall hnI]

private lemma cd_bounded {p B T : ℝ} (hp : 6 < p) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ f g, CBox p T B f → CBox p T B g →
      CBelow T f g → ∀ t ∈ Icc (0 : ℝ) T,
        0 ≤ cdAcc (cdR p B f g) t ∧
        cGap f g t + cdAcc (cdR p B f g) t ≤ U := by
  let M := ∫ z : CPhase, cdE p B z.2
  have hM : 0 ≤ M := integral_nonneg fun z => cd_En hB p z.2
  have hJ := cd_Jn hB p
  refine ⟨1 * M + T * (2 * cdJ p B * M), by positivity, ?_⟩
  intro f g hf hg hle t ht
  have hY := cd_Y_bound hf hg hle
  have hR := cd_R_bound hB hf hg hle
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hnn : 0 ≤ cdAcc (cdR p B f g) t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (cd_mass_bound hp hR (hsub hs)).1
  refine ⟨hnn, add_le_add (cd_mass_bound hp hY ht).2 ?_⟩
  calc
    cdAcc (cdR p B f g) t ≤ ∫ _s in Icc (0 : ℝ) t, 2 * cdJ p B * M := by
      apply integral_mono_ae (cd_mass_int hp hR ht.2)
        (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := t)).ne)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (cd_mass_bound hp hR (hsub hs)).2
    _ ≤ _ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht.2 (by positivity)

private lemma c_damped_operator
    (hZ4 : ZhuGainLossZ4) {p η C : ℝ}
    (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ T : ℝ, 0 < T ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        (∀ z, ang z.2 ^ p * h0 z ≤ P) →
        ∃ (op : CFamily → CFamily → CFamily) (A : CFamily → CFamily → ℝ → ℝ),
          CDampedStep p T (2 * P / η) h0 op A := by
  let B := 2 * P / η
  have hP0 : 0 < P := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hBe : B * η = 2 * P := by unfold B; field_simp
  have hPB : P ≤ (1 - η) * B := by
    have h := mul_le_mul_of_nonneg_left hη'.le hB
    nlinarith only [h, hBe, hP0]
  have hPB' : P ≤ B := hPB.trans (by nlinarith [mul_nonneg hη.le hB])
  let J := cdJ p B
  have hJ : 0 ≤ J := cd_Jn hB p
  let T := min (η / (C * J + 1)) (1 / (8 * J + 1))
  have hT : 0 < T := lt_min (by positivity) (by positivity)
  have hsmall : C * cdJ p B * T ≤ η := by
    have h := (le_div_iff₀ (by positivity : 0 < C * J + 1)).mp
      (show T ≤ η / (C * J + 1) from min_le_left _ _)
    change C * J * T ≤ η
    nlinarith only [h, hT]
  have hsmall' : 4 * cdJ p B * (2 * T) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * J + 1)).mp
      (show T ≤ 1 / (8 * J + 1) from min_le_right _ _)
    change 4 * J * (2 * T) ≤ 1
    nlinarith only [h, hT]
  refine ⟨T, hT, ?_⟩
  intro h0 hm hn hb
  refine ⟨cdOp p B h0, fun f g => cdAcc (cdR p B f g), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, cd_bounded hp hB hT.le, ?_⟩
  · intro f g hf hg
    exact cd_maps hp hB hη hη' hC hgain hm hn hf hg
  · intro f g f' g' hf hg hf' hg' hff hgg
    exact cd_mono hp hB hη hη' hC hgain h0 hf hg hf' hg' hff hgg
  · intro f _
    exact cd_initial hPB' hb f
  · intro f hf
    exact ae_of_all _ (cd_cont hp hB hη hη' hC hgain hT.le h0 hf)
  · intro f hf he
    exact cd_solve hp hB hη hη' hC hgain hT.le hPB hsmall hb hf he
  · intro f g hf hg hle
    exact cd_estimate hp hB hη hη' hC hgain hT hsmall' hm hn hf hg hle

private lemma c_delayed_limit
    (hZ4 : ZhuGainLossZ4) {p η C : ℝ}
    (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal P →
        ∃ h : ℝ → CPhase → ℝ, IsMild3DSolOn p τ h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) τ, weightedNorm3D p (h t) ≤ 2 * P / η := by
  obtain ⟨T, hT, hop⟩ := c_damped_operator hZ4 hp hη hη' hC hgain P hP
  have hP0 : 0 ≤ P := by linarith
  refine ⟨T, hT, ?_⟩
  intro h0 hm hn hb
  let g := fun z : CPhase => min (h0 z) (P / ang z.2 ^ p)
  have hgm : Measurable g := by
    unfold g ang angR
    fun_prop
  have hgn : ∀ z, 0 ≤ g z := fun z =>
    le_min (hn z) (div_nonneg hP0 (Real.rpow_nonneg (ang_pos z.2).le _))
  have hgb : ∀ z, ang z.2 ^ p * g z ≤ P := by
    intro z
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p)).mp
      (min_le_right _ _)
  have he : g =ᵐ[volume] h0 := by
    filter_upwards [c_ae_bound hP0 hb] with z hz
    rw [abs_of_nonneg (hn z), mul_comm] at hz
    exact min_eq_left ((le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p)).mpr hz)
  obtain ⟨op, A, ho⟩ := hop g hgm hgn hgb
  obtain ⟨h, hh, he0, hbound⟩ :=
    c_damped_fixed_point hp hT (by positivity) ho
  apply c_reset_initial hm hn hh _ hbound
  rw [he0]
  exact he

theorem lem_Cloc
    (hZ4 : ZhuGainLossZ4) (p : ℝ) (hp : 6 < p) :
    ∃ (η Cp : ℝ), 0 < η ∧ η < 1 / 2 ∧ 0 < Cp ∧
      (∀ P : ℝ, 1 ≤ P → ∃ τ : ℝ, 0 < τ ∧
        ∀ (h0 : Torus3 × Vec3 → ℝ), Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
          weightedSupENN3D p h0 ≤ ENNReal.ofReal P →
          ∃ h : ℝ → Torus3 × Vec3 → ℝ,
            IsMild3DSolOn p τ h ∧ h 0 = h0 ∧
            (∀ t ∈ Icc (0 : ℝ) τ, weightedNorm3D p (h t) ≤ 2 * P / η) ∧
            (∀ h' : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSolOn p τ h' → h' 0 = h0 →
              ∀ t ∈ Icc (0 : ℝ) τ, h' t =ᵐ[volume] h t)) ∧
      (∀ (t1 : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ), 0 ≤ t1 → IsMild3DSolOn p t1 h →
        ∀ t ∈ Icc (0 : ℝ) t1,
          weightedNorm3D p (h t) ≤
            η⁻¹ * weightedNorm3D p (h 0) *
              Real.exp (η⁻¹ * Cp * ∫ s in Icc (0 : ℝ) t, (fluxNorm3D (h s)).toReal)) := by
  obtain ⟨η, C, hη, hη', hC, hg⟩ := c_gain hZ4 hp
  refine ⟨η, C, hη, hη', hC, ?_, ?_⟩
  · intro P hP
    obtain ⟨τ, hτ, hex⟩ := c_delayed_limit hZ4 hp hη hη' hC hg P hP
    refine ⟨τ, hτ, ?_⟩
    intro h0 hm hn hb
    obtain ⟨h, hh, he, hbound⟩ := hex h0 hm hn hb
    refine ⟨h, hh, he, hbound, ?_⟩
    intro k hk he'
    exact c_local_unique hZ4 hp hτ.le hk hh (he'.trans he.symm)
  · intro T h hT hh
    exact c_growth hp hη hη' hC hg hT hh

private lemma c_projection :
    MeasurePreserving (fun z : CPhase => (z.1 0, z.2))
      (volume : Measure CPhase) (volume : Measure (Torus1 × Vec3)) := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) := by
    constructor
    simp [Torus1]
  have he : MeasurePreserving (fun x : Torus3 => x 0)
      (volume : Measure Torus3) (volume : Measure Torus1) :=
    measurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure Torus1)) 0
  have hi : MeasurePreserving (id : Vec3 → Vec3) volume volume :=
    MeasurePreserving.id volume
  exact he.prod hi

private lemma c_lift_bound {p A : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hg : weightedSupENN1D p g ≤ ENNReal.ofReal A) :
    weightedSupENN3D p (liftPlanar g) ≤ ENNReal.ofReal A := by
  unfold weightedSupENN3D
  refine essSup_le_of_ae_le _ ?_
  have h := c_ae_sup
    (fun z : Torus1 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume
  have h' := c_projection.quasiMeasurePreserving.ae h
  filter_upwards [h'] with z hz
  exact hz.trans hg

private lemma c_planar_sup {p : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : IsMildPlanarSol p f) {t A : ℝ} (ht : 0 ≤ t)
    (hb : weightedNorm1D p (f t) ≤ A) :
    weightedSupENN1D p (f t) ≤ ENNReal.ofReal A := by
  obtain ⟨M, _, hM⟩ := hf.bounded_on_Icc t ht
  have hfin : weightedSupENN1D p (f t) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hM t ⟨ht, le_rfl⟩) ENNReal.ofReal_lt_top)
  calc
    weightedSupENN1D p (f t) = ENNReal.ofReal (weightedNorm1D p (f t)) :=
      (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hb

private lemma c_lift_sol {p T : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hf : IsMildPlanarSol p f) (hT : 0 ≤ T) :
    IsMild3DSolOn p T (fun t => liftPlanar (f t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.meas.comp
      (measurable_fst.prodMk (c_projection.measurable.comp measurable_snd))
  · intro t ht z
    exact hf.nonneg t ht.1 (z.1 0, z.2)
  · obtain ⟨M, hM, hb⟩ := hf.bounded_on_Icc T hT
    exact ⟨M, hM, fun t ht => c_lift_bound (hb t ht)⟩
  · filter_upwards [c_projection.quasiMeasurePreserving.ae hf.mild_eq] with z hz
    intro t ht
    exact hz t ht.1

private noncomputable def cError (g k : CPhase → ℝ) : ℝ :=
  ∫ z : CPhase, ang z.2 ^ 2 * |g z - k z|

private lemma c_error_initial {p r : ℝ} (hp : 6 < p) (hr : 0 < r)
    {g k : CPhase → ℝ}
    (hb : weightedSupENN3D p (fun z => g z - k z) < ENNReal.ofReal r) :
    cError g k ≤ r * ∫ z : CPhase, ang z.2 ^ ((2 : ℝ) - p) := by
  unfold cError
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    ((c_kernel hp).2.const_mul r) (c_weight_dom hr.le hb.le)

private lemma c_error_uniform (hZ4 : ZhuGainLossZ4)
    {p P t2 : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (T r : ℝ), 0 < T → T ≤ t2 → 0 < r →
        ∀ h k : ℝ → CPhase → ℝ,
          IsMild3DSolOn p T h → IsMild3DSolOn p T k →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D p (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
          weightedSupENN3D p (fun z => h 0 z - k 0 z) < ENNReal.ofReal r →
          ∀ t ∈ Icc (0 : ℝ) T, cError (h t) (k t) ≤ K * r := by
  obtain ⟨C, hC, hs⟩ := lem_L1stab hZ4 p hp
  let J := ∫ z : CPhase, ang z.2 ^ ((2 : ℝ) - p)
  have hJ : 0 ≤ J :=
    integral_nonneg fun z => Real.rpow_nonneg (ang_pos z.2).le _
  refine ⟨Real.exp (C * P * t2) * (J + 1), by positivity, ?_⟩
  intro T r hT hT' hr h k hh hk hb he t ht
  have hstab := hs T P hT.le hP h k hh.meas hk.meas
    (fun s hs' z => ⟨hh.nonneg s hs' z, hk.nonneg s hs' z⟩) hb
    (by
      filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
      exact fun s hs' => ⟨(hz s hs').2, (hz' s hs').2⟩) t ht
  have hinit : cError (h 0) (k 0) ≤ r * J := c_error_initial hp hr he
  have htime : Real.exp (C * P * t) ≤ Real.exp (C * P * t2) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hT') (mul_nonneg hC.le hP))
  calc
    cError (h t) (k t) ≤ Real.exp (C * P * t) * cError (h 0) (k 0) := hstab
    _ ≤ Real.exp (C * P * t) * (r * J) :=
      mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le
    _ ≤ Real.exp (C * P * t2) * (r * J) :=
      mul_le_mul_of_nonneg_right htime (mul_nonneg hr.le hJ)
    _ ≤ Real.exp (C * P * t2) * (J + 1) * r := by
      have := mul_nonneg (Real.exp_pos (C * P * t2)).le hr.le
      nlinarith

private def CCloseBound (g k : CPhase → ℝ) (b : ℝ) : Prop :=
  fluxNorm3D (fun z => g z - k z) ≤ ENNReal.ofReal b ∧
    essSup (fun z : CPhase => ENNReal.ofReal |g z - k z|) volume ≤ ENNReal.ofReal b

private lemma c_close_mono {g k : CPhase → ℝ} {a b : ℝ}
    (ha : CCloseBound g k a) (hab : a ≤ b) :
    CCloseBound g k b :=
  ⟨ha.1.trans (ENNReal.ofReal_le_ofReal hab),
    ha.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

private noncomputable def cRise (d F : ℝ → ℝ) : ℝ → ℝ :=
  {s | 0 ≤ d s}.indicator (fun s => max (F s) 0)

private lemma c_rise_nonneg (d F : ℝ → ℝ) (s : ℝ) :
    0 ≤ cRise d F s := by
  by_cases hs : 0 ≤ d s
  · rw [cRise, Set.indicator_of_mem (show s ∈ {s | 0 ≤ d s} from hs)]
    exact le_max_right _ _
  · rw [cRise, Set.indicator_of_notMem (show s ∉ {s | 0 ≤ d s} from hs)]

private lemma c_primitive_rise {t : ℝ} (ht : 0 ≤ t)
    {d F : ℝ → ℝ} (hd : Measurable d)
    (he : ∀ r ∈ Icc (0 : ℝ) t, IntervalIntegrable F volume 0 r ∧
      d r = d 0 + ∫ s in (0 : ℝ)..r, F s) :
    d t ≤ |d 0| + ∫ s in Icc (0 : ℝ) t, cRise d F s := by
  have hit := (he t ⟨ht, le_rfl⟩).1
  have hi : IntegrableOn F (Icc (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hit
  have hR : IntegrableOn (cRise d F) (Icc (0 : ℝ) t) volume := by
    have hi' : Integrable F (volume.restrict (Icc (0 : ℝ) t)) := hi
    exact hi'.pos_part.indicator (measurableSet_le measurable_const hd)
  let a := fun r : ℝ => max 0 (min r t)
  have ha : ∀ r, a r ∈ Icc (0 : ℝ) t :=
    fun r => ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hae : ∀ r ∈ Icc (0 : ℝ) t, a r = r := by
    intro r hr
    unfold a
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hac : Continuous a := by unfold a; fun_prop
  have hprim : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, F s) (Icc 0 t) := by
    have hi' : IntegrableOn F (uIcc (0 : ℝ) t) volume := by
      rw [uIcc_of_le ht]
      exact hi
    rw [← uIcc_of_le ht]
    first
    | exact continuousOn_primitive_interval hi'
    | exact intervalIntegral.continuousOn_primitive_interval hi'
  let y := fun r => d 0 + ∫ s in (0 : ℝ)..a r, F s
  have hy : Continuous y :=
    continuous_const.add (hprim.comp_continuous hac ha)
  have hye : ∀ r ∈ Icc (0 : ℝ) t, y r = d r := by
    intro r hr
    unfold y
    rw [hae r hr]
    exact (he r hr).2.symm
  let E := ∫ s in Icc (0 : ℝ) t, cRise d F s
  have hE : 0 ≤ E := integral_nonneg (c_rise_nonneg d F)
  have hstep : ∀ c ∈ Icc (0 : ℝ) t, (∀ s ∈ Icc c t, 0 ≤ y s) →
      y t - y c ≤ E := by
    intro c hc hhigh
    have hi₁ := (he c hc).1
    have hi₂ := hi₁.symm.trans hit
    have hi₃ : IntegrableOn F (Icc c t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mp hi₂
    have hsub : Icc c t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc hc.1 le_rfl
    calc
      y t - y c = ∫ s in Icc c t, F s := by
        unfold y
        rw [hae t ⟨ht, le_rfl⟩, hae c hc,
          ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
          intervalIntegral.integral_of_le hc.2, integral_Icc_eq_integral_Ioc]
        ring
      _ ≤ ∫ s in Icc c t, cRise d F s := by
        apply integral_mono_ae hi₃ (hR.mono_set hsub)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hs' := hhigh s hs
        rw [hye s (hsub hs)] at hs'
        rw [cRise, Set.indicator_of_mem (show s ∈ {s | 0 ≤ d s} from hs')]
        exact le_max_left _ _
      _ ≤ E :=
        setIntegral_mono_set hR (ae_of_all _ (c_rise_nonneg d F))
          (ae_of_all _ fun _ hs => hsub hs)
  have h := c_primitive_comparison (L := 0) ht hy hE hstep
  rw [hye t ⟨ht, le_rfl⟩, hye 0 ⟨le_rfl, ht⟩] at h
  exact h.trans (add_le_add (max_le (le_abs_self _) (abs_nonneg _)) le_rfl)

private noncomputable def cPathDiff (h k : ℝ → CPhase → ℝ)
    (w : CPhase) (s : ℝ) : ℝ :=
  h s (shift3D s w) - k s (shift3D s w)

private noncomputable def cPathSource (h k : ℝ → CPhase → ℝ)
    (w : CPhase) (s : ℝ) : ℝ :=
  Q (fun u => h s ((shift3D s w).1, u)) w.2 -
    Q (fun u => k s ((shift3D s w).1, u)) w.2

private noncomputable def cRiseCost (h k : ℝ → CPhase → ℝ)
    (t : ℝ) (z : CPhase) : ℝ :=
  ∫ s in Icc (0 : ℝ) t,
    cRise (cPathDiff h k (shift3D (-t) z))
      (cPathSource h k (shift3D (-t) z)) s

private noncomputable def cGenerated (h k : ℝ → CPhase → ℝ)
    (t : ℝ) (z : CPhase) : ℝ :=
  min |h t z - k t z| (cRiseCost h k t z + cRiseCost k h t z)

private lemma c_cost_nonneg (h k : ℝ → CPhase → ℝ) (t : ℝ) (z : CPhase) :
    0 ≤ cRiseCost h k t z :=
  integral_nonneg (c_rise_nonneg _ _)

private lemma c_generated_nonneg (h k : ℝ → CPhase → ℝ) (t : ℝ) (z : CPhase) :
    0 ≤ cGenerated h k t z :=
  le_min (abs_nonneg _) (add_nonneg (c_cost_nonneg _ _ _ _) (c_cost_nonneg _ _ _ _))

private lemma c_one_path {p T t : ℝ} {h k : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) (hk : IsMild3DSolOn p T k)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ z : CPhase ∂volume,
      h t z - k t z ≤
        |h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)| + cRiseCost h k t z := by
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae
    (hh.mild_eq.and hk.mild_eq)] with z hz
  let w := shift3D (-t) z
  have hm : Measurable (fun s : ℝ => (s, shift3D s w)) :=
    measurable_id.prodMk (c_shift_cont.measurable.comp
      (measurable_id.prodMk measurable_const))
  have hd : Measurable (cPathDiff h k w) :=
    (hh.meas.comp hm).sub (hk.meas.comp hm)
  have he : ∀ r ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (cPathSource h k w) volume 0 r ∧
      cPathDiff h k w r = cPathDiff h k w 0 +
        ∫ s in (0 : ℝ)..r, cPathSource h k w s := by
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
    have h₁ : IntervalIntegrable
        (fun s => Q (fun u => h s ((shift3D s w).1, u)) w.2) volume 0 r ∧
        h r (shift3D r w) = h 0 w +
          ∫ s in (0 : ℝ)..r, Q (fun u => h s ((shift3D s w).1, u)) w.2 :=
      hz.1 r hr'
    have h₂ : IntervalIntegrable
        (fun s => Q (fun u => k s ((shift3D s w).1, u)) w.2) volume 0 r ∧
        k r (shift3D r w) = k 0 w +
          ∫ s in (0 : ℝ)..r, Q (fun u => k s ((shift3D s w).1, u)) w.2 :=
      hz.2 r hr'
    refine ⟨h₁.1.sub h₂.1, ?_⟩
    unfold cPathDiff cPathSource
    rw [c_shift_zero, h₁.2, h₂.2, intervalIntegral.integral_sub h₁.1 h₂.1]
    ring
  have hb := c_primitive_rise ht.1 hd he
  have hw : shift3D t w = z := by
    unfold w
    rw [c_shift_add, neg_add_cancel, c_shift_zero]
  have he₀ : cPathDiff h k w 0 = h 0 w - k 0 w := by
    unfold cPathDiff
    rw [c_shift_zero]
  have het : cPathDiff h k w t = h t z - k t z := by
    unfold cPathDiff
    rw [hw]
  rw [het, he₀] at hb
  exact hb

private lemma c_generated_bound {p T t : ℝ} {h k : ℝ → CPhase → ℝ}
    (hh : IsMild3DSolOn p T h) (hk : IsMild3DSolOn p T k)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ z : CPhase ∂volume,
      |h t z - k t z| ≤
        |h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)| + |cGenerated h k t z| := by
  filter_upwards [c_one_path hh hk ht, c_one_path hk hh ht] with z h₁ h₂
  rw [abs_sub_comm (k 0 _) (h 0 _)] at h₂
  have h₃ := c_cost_nonneg h k t z
  have h₄ := c_cost_nonneg k h t z
  have h₅ := abs_nonneg (h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z))
  rw [abs_of_nonneg (c_generated_nonneg h k t z)]
  unfold cGenerated
  rw [add_min]
  refine le_min (by linarith) ?_
  apply abs_le.mpr
  constructor <;> linarith

private lemma c_flux_dom {a b d : CPhase → ℝ}
    (hma : Measurable a)
    (hd : ∀ᵐ z : CPhase ∂volume, |d z| ≤ |a z| + |b z|) :
    fluxNorm3D d ≤ fluxNorm3D a + fluxNorm3D b := by
  change ∀ᵐ z ∂(volume : Measure Torus3).prod (volume : Measure Vec3),
    |d z| ≤ |a z| + |b z| at hd
  unfold fluxNorm3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hd,
    c_ae_sup (fun x : Torus3 =>
      ∫⁻ v : Vec3, ENNReal.ofReal (ang v * |a (x, v)|)) volume,
    c_ae_sup (fun x : Torus3 =>
      ∫⁻ v : Vec3, ENNReal.ofReal (ang v * |b (x, v)|)) volume] with x hx ha hb
  have hm : Measurable (fun v : Vec3 => a (x, v)) :=
    hma.comp (measurable_const.prodMk measurable_id)
  have hang : Measurable ang := by unfold ang angR; fun_prop
  have hm' : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v * |a (x, v)|)) := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using
      (hang.mul hm.norm).ennreal_ofReal
  refine le_trans ?_ (add_le_add ha hb)
  rw [← lintegral_add_left hm']
  apply lintegral_mono_ae
  filter_upwards [hx] with v hv
  have hav := (ang_pos v).le
  rw [← ENNReal.ofReal_add (mul_nonneg hav (abs_nonneg _))
    (mul_nonneg hav (abs_nonneg _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hav)

private lemma c_sup_dom {a b d : CPhase → ℝ}
    (hd : ∀ᵐ z : CPhase ∂volume, |d z| ≤ |a z| + |b z|) :
    essSup (fun z => ENNReal.ofReal |d z|) volume ≤
      essSup (fun z => ENNReal.ofReal |a z|) volume +
        essSup (fun z => ENNReal.ofReal |b z|) volume := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hd, c_ae_sup (fun z => ENNReal.ofReal |a z|) volume,
    c_ae_sup (fun z => ENNReal.ofReal |b z|) volume] with z hz ha hb
  refine le_trans (ENNReal.ofReal_le_ofReal hz) ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add ha hb

private def CVelProfile (p A : ℝ) (F : Vec3 → ℝ) : Prop :=
  Measurable F ∧ (∀ v, 0 ≤ F v) ∧
    weightedSupENNVel p F ≤ ENNReal.ofReal A

private lemma c_vel_profile_ae {p A : ℝ} {F : Vec3 → ℝ}
    (hA : 0 ≤ A) (hf : CVelProfile p A F) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ p * F v ≤ A := by
  have he := c_ae_sup (fun v => ENNReal.ofReal (ang v ^ p * |F v|)) volume
  filter_upwards [he] with v hv
  have h := (ENNReal.ofReal_le_ofReal_iff hA).mp (hv.trans hf.2.2)
  rwa [abs_of_nonneg (hf.2.1 v)] at h

private lemma c_vel_profile_diff {p A : ℝ} {F G : Vec3 → ℝ}
    (hA : 0 ≤ A) (hf : CVelProfile p A F) (hg : CVelProfile p A G) :
    CVelProfile p A (fun v => |F v - G v|) := by
  refine ⟨?_, fun _ => abs_nonneg _, ?_⟩
  · simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.1.sub hg.1).norm
  · unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [c_vel_profile_ae hA hf, c_vel_profile_ae hA hg] with v hv hw
    apply ENNReal.ofReal_le_ofReal
    rw [abs_abs]
    have ha := Real.rpow_nonneg (ang_pos v).le p
    rcases le_total (F v) (G v) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, mul_sub]
      exact (sub_le_self _ (mul_nonneg ha (hf.2.1 v))).trans hw
    · rw [abs_of_nonneg (sub_nonneg.mpr h), mul_sub]
      exact (sub_le_self _ (mul_nonneg ha (hg.2.1 v))).trans hv

private noncomputable def cRay (v : Vec3) (F : Vec3 → ℝ) (e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (F (v + s • e))

private lemma c_ray_meas (v : Vec3) {F : Vec3 → ℝ} (hf : Measurable F) :
    Measurable (cRay v F) := by
  have hm : Measurable (fun z : Vec3 × ℝ =>
      ENNReal.ofReal z.2 * ENNReal.ofReal (F (v + z.2 • z.1))) := by
    fun_prop
  exact hm.lintegral_prod_right'

private lemma c_ray_zero (v : Vec3) {F : Vec3 → ℝ} (hf : Measurable F)
    (hz : ∀ᵐ w : Vec3 ∂volume, F w = 0) :
    ∀ᵐ ω : Sphere2 ∂sphereArea, cRay v F ω.1 = 0 := by
  have hm : Measurable (fun ω : Sphere2 => cRay v F ω.1) :=
    (c_ray_meas v hf).comp measurable_subtype_coe
  have he := lintegral_div_norm_eq_sphere_radial v
    (fun w => ENNReal.ofReal (F w)) hf.ennreal_ofReal
  have hzero : (∫⁻ ω : Sphere2, cRay v F ω.1 ∂sphereArea) = 0 := by
    refine he.symm.trans ?_
    calc
      _ = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hz] with w hw
        simp [hw]
      _ = 0 := by simp
  exact (lintegral_eq_zero_iff hm).mp hzero

private lemma c_ray_mono_ae (v : Vec3) {F G : Vec3 → ℝ}
    (hf : Measurable F) (hg : Measurable G)
    (hle : ∀ᵐ w : Vec3 ∂volume, F w ≤ G w) :
    ∀ᵐ ω : Sphere2 ∂sphereArea, cRay v F ω.1 ≤ cRay v G ω.1 := by
  let E := fun w => max (F w - G w) 0
  have hm : Measurable E := (hf.sub hg).max measurable_const
  have hz : ∀ᵐ w : Vec3 ∂volume, E w = 0 := by
    filter_upwards [hle] with w hw
    exact max_eq_right (sub_nonpos.mpr hw)
  filter_upwards [c_ray_zero v hm hz] with ω hω
  have hm' : Measurable (fun s : ℝ =>
      ENNReal.ofReal s * ENNReal.ofReal (E (v + s • ω.1))) := by
    fun_prop
  have hzero := (lintegral_eq_zero_iff hm').mp
    (show (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * ENNReal.ofReal (E (v + s • ω.1))) = 0 from hω)
  unfold cRay
  apply lintegral_mono_ae
  filter_upwards [hzero] with s hs
  change ENNReal.ofReal s * ENNReal.ofReal (E (v + s • ω.1)) = 0 at hs
  rcases mul_eq_zero.mp hs with hs | hs
  · rw [hs, zero_mul, zero_mul]
  · have h := ENNReal.ofReal_eq_zero.mp hs
    have h' : F (v + s • ω.1) - G (v + s • ω.1) ≤ 0 :=
      (le_max_left _ _).trans h
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_nonpos.mp h')) _

set_option maxHeartbeats 600000 in
private lemma c_carleman_rays (hZ5 : ZhuCarlemanZ5)
    {F G : Vec3 → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hnf : ∀ w, 0 ≤ F w) (hng : ∀ w, 0 ≤ G w) (v : Vec3) :
    QplusENN F G v = ENNReal.ofReal (1 / Real.pi) *
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        cRay v F ω.1 * cRay v G (orthoDir ω θ)) ∂sphereArea := by
  rw [hZ5 F G hf hg hnf hng v]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  let e := orthoDir ω θ
  have hmF : Measurable (fun s : ℝ =>
      ENNReal.ofReal s * ENNReal.ofReal (F (v + s • ω.1))) := by
    fun_prop
  have hmG : Measurable (fun r : ℝ =>
      ENNReal.ofReal r * ENNReal.ofReal (G (v + r • e))) := by
    fun_prop
  change _ = (∫⁻ s in Ioi (0 : ℝ),
    ENNReal.ofReal s * ENNReal.ofReal (F (v + s • ω.1))) * cRay v G e
  rw [← lintegral_mul_const _ hmF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 ≤ s := le_of_lt hs
  unfold cRay
  rw [← lintegral_const_mul _ hmG]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 ≤ r := le_of_lt hr
  rw [ENNReal.ofReal_mul (mul_nonneg hs' (hnf _)),
    ENNReal.ofReal_mul hs', ENNReal.ofReal_mul hr']

private lemma c_plus_symm (hZ5 : ZhuCarlemanZ5)
    {F G : Vec3 → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hnf : ∀ w, 0 ≤ F w) (hng : ∀ w, 0 ≤ G w) (v : Vec3) :
    QplusENN F G v = QplusENN G F v := by
  rw [c_carleman_rays hZ5 hf hg hnf hng v,
    c_carleman_rays hZ5 hg hf hng hnf v]
  have hm : Measurable (Function.uncurry (fun a b : Vec3 =>
      cRay v F a * cRay v G b)) :=
    ((c_ray_meas v hf).comp measurable_fst).mul
      ((c_ray_meas v hg).comp measurable_snd)
  rw [sphere_ortho_swap (fun a b => cRay v F a * cRay v G b) hm]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  exact mul_comm _ _

private lemma c_plus_mono_first (hZ5 : ZhuCarlemanZ5)
    {F G U : Vec3 → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hu : Measurable U) (hnf : ∀ w, 0 ≤ F w) (hng : ∀ w, 0 ≤ G w)
    (hnu : ∀ w, 0 ≤ U w) (hle : ∀ᵐ w : Vec3 ∂volume, F w ≤ U w)
    (v : Vec3) :
    QplusENN F G v ≤ QplusENN U G v := by
  rw [c_carleman_rays hZ5 hf hg hnf hng v,
    c_carleman_rays hZ5 hu hg hnu hng v]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [c_ray_mono_ae v hf hu hle] with ω hω
  apply lintegral_mono
  intro θ
  exact mul_le_mul_left hω _

private noncomputable def cRadial (A : ℝ) (w : Vec3) : ℝ :=
  A * (1 + ‖w‖ ^ 2) ^ (-(2 : ℝ))

private lemma c_radial_meas (A : ℝ) : Measurable (cRadial A) := by
  unfold cRadial
  fun_prop

private lemma c_radial_nonneg {A : ℝ} (hA : 0 ≤ A) (w : Vec3) :
    0 ≤ cRadial A w := by
  unfold cRadial
  positivity

private lemma c_radial_dom {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {F : Vec3 → ℝ} (hf : CVelProfile p A F) :
    ∀ᵐ w : Vec3 ∂volume, F w ≤ cRadial A w := by
  filter_upwards [c_vel_profile_ae hA hf] with w hw
  have ha := ang_pos w
  have hpow : (1 + ‖w‖ ^ 2) ^ (2 : ℝ) ≤ ang w ^ p := by
    calc
      (1 + ‖w‖ ^ 2) ^ (2 : ℝ) = ang w ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.rpow_add ha,
          Real.rpow_two, Real.rpow_two, ang_sq, sq]
      _ ≤ ang w ^ p :=
        Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
  unfold cRadial
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖w‖ ^ 2), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hpow (hf.2.1 w)).trans hw

private lemma c_radial_plane {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Vec3) (ω : Sphere2),
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        cRay v (cRadial A) (orthoDir ω θ)) ≤ ENNReal.ofReal B := by
  let f := fun u : ℝ => A * (1 + u) ^ (-(2 : ℝ))
  have hi : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    have hi' : IntegrableOn (fun u : ℝ => (1 + u) ^ (-(2 : ℝ)))
        (Ioi (0 : ℝ)) volume := by
      simpa only [add_comm] using
        (integrableOn_add_rpow_Ioi_of_lt (a := -(2 : ℝ)) (m := 1) (c := 0)
          (by norm_num) (by norm_num))
    exact hi'.const_mul A
  have hn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    unfold f
    positivity
  let J := ∫ u in Ioi (0 : ℝ), f u
  have hJ : 0 ≤ J := integral_nonneg_of_ae hn
  refine ⟨Real.pi * J, mul_nonneg Real.pi_pos.le hJ, ?_⟩
  intro v ω
  have hm : Measurable (fun u => ENNReal.ofReal (f u)) := by
    unfold f
    fun_prop
  have he := plane_radial_integral ω v (fun u => ENNReal.ofReal (f u)) hm
  refine he.le.trans ?_
  rw [ENNReal.ofReal_mul Real.pi_pos.le]
  apply mul_le_mul_right
  have he' : ENNReal.ofReal J =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f u) :=
    ofReal_integral_eq_lintegral_ofReal hi hn
  rw [he']
  exact lintegral_mono_set (Ioi_subset_Ioi (sq_nonneg _))

private lemma c_inverse_ball (v : Vec3) {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ w in Metric.closedBall v δ, (ENNReal.ofReal ‖v - w‖)⁻¹) ≤
      ENNReal.ofReal (2 * Real.pi * δ ^ 2) := by
  let f := (Metric.closedBall v δ).indicator
    (fun w : Vec3 => (ENNReal.ofReal ‖v - w‖)⁻¹)
  have hm : Measurable f := by
    unfold f
    exact Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hmp : MeasurePreserving (fun w : Vec3 => w + v) volume volume :=
    measurePreserving_add_right volume v
  have he : (∫⁻ w : Vec3, f (w + v)) = ∫⁻ w : Vec3, f w := by
    rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
  rw [← lintegral_indicator measurableSet_closedBall]
  change (∫⁻ w : Vec3, f w) ≤ _
  rw [← he]
  refine le_trans (le_of_eq ?_) (lintegral_ball_inv_norm_le (0 : Vec3) hδ.le)
  rw [← lintegral_indicator measurableSet_closedBall]
  apply lintegral_congr
  intro w
  have hmem : w + v ∈ Metric.closedBall v δ ↔ w ∈ Metric.closedBall (0 : Vec3) δ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖v - (w + v)‖ = ‖(0 : Vec3) - w‖ := by
    rw [norm_sub_rev, add_sub_cancel_right, zero_sub, norm_neg]
  unfold f
  by_cases hw : w ∈ Metric.closedBall (0 : Vec3) δ
  · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw, hnorm]
  · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]

set_option maxHeartbeats 600000 in
private lemma c_potential_bound {p A δ : ℝ} (hp : 6 < p)
    (hA : 0 ≤ A) (hδ : 0 < δ) {F : Vec3 → ℝ}
    (hf : CVelProfile p A F) (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (F w) / ENNReal.ofReal ‖v - w‖) ≤
      ENNReal.ofReal (A * (2 * Real.pi * δ ^ 2) +
        δ⁻¹ * ∫ w : Vec3, ang w * F w) := by
  let S := Metric.closedBall v δ
  let K := S.indicator (fun w : Vec3 => (ENNReal.ofReal ‖v - w‖)⁻¹)
  let H := fun w : Vec3 => ENNReal.ofReal (ang w * F w)
  have hmK : Measurable K :=
    Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hmH : Measurable H := by
    have ha : Measurable ang := by unfold ang angR; fun_prop
    exact (ha.mul hf.1).ennreal_ofReal
  have hi := c_velocity_integrable hp hA hf.1 hf.2.2
  have hn : ∀ w, 0 ≤ ang w * F w :=
    fun w => mul_nonneg (ang_pos w).le (hf.2.1 w)
  have hJ : 0 ≤ ∫ w : Vec3, ang w * F w := integral_nonneg hn
  have hK : (∫⁻ w : Vec3, K w) ≤ ENNReal.ofReal (2 * Real.pi * δ ^ 2) := by
    unfold K S
    rw [lintegral_indicator measurableSet_closedBall]
    exact c_inverse_ball v hδ
  calc
    _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal A * K w + ENNReal.ofReal δ⁻¹ * H w := by
      apply lintegral_mono_ae
      filter_upwards [c_vel_profile_ae hA hf] with w hw
      have hF : F w ≤ A := by
        have ha : 1 ≤ ang w ^ p :=
          Real.one_le_rpow (one_le_ang w) (by linarith)
        exact (le_mul_of_one_le_left (hf.2.1 w) ha).trans hw
      rw [div_eq_mul_inv]
      by_cases hmem : w ∈ S
      · apply le_add_right
        unfold K
        rw [Set.indicator_of_mem hmem]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hF) _
      · apply le_add_left
        have hnorm : δ ≤ ‖v - w‖ := by
          have h : δ < dist w v := lt_of_not_ge (by
            intro h
            exact hmem (Metric.mem_closedBall.mpr h))
          rw [dist_eq_norm, norm_sub_rev] at h
          exact h.le
        have hle : F w ≤ ang w * F w :=
          le_mul_of_one_le_left (hf.2.1 w) (one_le_ang w)
        unfold H
        rw [mul_comm (ENNReal.ofReal δ⁻¹), ENNReal.ofReal_inv_of_pos hδ]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle)
          (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hnorm))
    _ = ENNReal.ofReal A * (∫⁻ w : Vec3, K w) +
        ENNReal.ofReal δ⁻¹ * (∫⁻ w : Vec3, H w) := by
      have hm : Measurable (fun w => ENNReal.ofReal A * K w) :=
        measurable_const.mul hmK
      rw [lintegral_add_left hm, lintegral_const_mul _ hmK,
        lintegral_const_mul _ hmH]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
      exact add_le_add (mul_le_mul_right hK _) le_rfl

set_option maxHeartbeats 600000 in
private lemma c_mixed_gain (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
      ∀ F G : Vec3 → ℝ, CVelProfile p A F → CVelProfile p A G →
      ∀ v : Vec3, QplusENN F G v ≤
        ENNReal.ofReal (K * (A * (2 * Real.pi * δ ^ 2) +
          δ⁻¹ * ∫ w : Vec3, ang w * F w)) := by
  obtain ⟨B, hB, hplane⟩ := c_radial_plane hA
  let L := 1 / Real.pi
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * B + 1, by positivity, ?_⟩
  intro δ hδ F G hf hg v
  let U := cRadial A
  have hu := c_radial_meas A
  have hnu := c_radial_nonneg hA
  have hb : QplusENN F G v ≤ QplusENN F U v := by
    rw [c_plus_symm hZ5 hf.1 hg.1 hf.2.1 hg.2.1 v,
      c_plus_symm hZ5 hf.1 hu hf.2.1 hnu v]
    exact c_plus_mono_first hZ5 hg.1 hf.1 hu hg.2.1 hf.2.1 hnu
      (c_radial_dom hp hA hg) v
  have hm : Measurable (fun ω : Sphere2 => cRay v F ω.1) :=
    (c_ray_meas v hf.1).comp measurable_subtype_coe
  have hray := lintegral_div_norm_eq_sphere_radial v
    (fun w => ENNReal.ofReal (F w)) hf.1.ennreal_ofReal
  let D := A * (2 * Real.pi * δ ^ 2) + δ⁻¹ * ∫ w : Vec3, ang w * F w
  have hJ : 0 ≤ ∫ w : Vec3, ang w * F w :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (hf.2.1 w)
  have hD : 0 ≤ D := by unfold D; positivity
  have hr : (∫⁻ ω : Sphere2, cRay v F ω.1 ∂sphereArea) ≤ ENNReal.ofReal D :=
    hray.symm.le.trans (c_potential_bound hp hA hδ hf v)
  refine hb.trans ?_
  rw [c_carleman_rays hZ5 hf.1 hu hf.2.1 hnu v]
  calc
    _ ≤ ENNReal.ofReal L *
        ∫⁻ ω : Sphere2, cRay v F ω.1 * ENNReal.ofReal B ∂sphereArea := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro ω
      change (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        cRay v F ω.1 * cRay v (cRadial A) (orthoDir ω θ)) ≤
          cRay v F ω.1 * ENNReal.ofReal B
      have hθ : Measurable (fun θ => cRay v (cRadial A) (orthoDir ω θ)) := by
        apply (c_ray_meas v hu).comp
        unfold orthoDir
        fun_prop
      rw [lintegral_const_mul _ hθ]
      exact mul_le_mul_right (hplane v ω) _
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal D * ENNReal.ofReal B) := by
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_right (mul_le_mul_left hr _) _
    _ ≤ ENNReal.ofReal ((L * B + 1) * D) := by
      rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hL.le]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

private noncomputable def cGainIntegrand (v : Vec3) (F G : Vec3 → ℝ)
    (z : Vec3 × Sphere2) : ℝ :=
  ‖v - z.1‖ * (F (vPost v z.1 z.2.1) * G (wPost v z.1 z.2.1))

private lemma c_gain_integrand_meas (v : Vec3) {F G : Vec3 → ℝ}
    (hf : Measurable F) (hg : Measurable G) :
    Measurable (cGainIntegrand v F G) := by
  unfold cGainIntegrand vPost wPost
  fun_prop

private lemma c_gain_prod (v : Vec3) {F G : Vec3 → ℝ}
    (hf : Measurable F) (hg : Measurable G) :
    QplusENN F G v =
      ∫⁻ z, ENNReal.ofReal (cGainIntegrand v F G z)
        ∂((volume : Measure Vec3).prod sphereProb) := by
  rw [lintegral_prod _ (c_gain_integrand_meas v hf hg).ennreal_ofReal.aemeasurable]
  rfl

private lemma c_gain_real (v : Vec3) {F : Vec3 → ℝ}
    (hf : Measurable F) (hn : ∀ w, 0 ≤ F w)
    (hfin : QplusENN F F v < ⊤) :
    ENNReal.ofReal (Qplus F F v) = QplusENN F F v := by
  rw [c_gain_prod v hf hf] at hfin ⊢
  have hm := c_gain_integrand_meas v hf hf
  have hnn : ∀ z, 0 ≤ cGainIntegrand v F F z :=
    fun z => mul_nonneg (norm_nonneg _) (mul_nonneg (hn _) (hn _))
  have hi : Integrable (cGainIntegrand v F F)
      ((volume : Measure Vec3).prod sphereProb) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖cGainIntegrand v F F z‖ₑ
      ∂((volume : Measure Vec3).prod sphereProb)) < ⊤
    refine lt_of_eq_of_lt ?_ hfin
    apply lintegral_congr
    intro z
    first
    | exact Real.enorm_eq_ofReal (hnn z)
    | rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    integral_prod _ hi]
  rfl

set_option maxHeartbeats 600000 in
private lemma c_gain_difference_enn (v : Vec3) {F G : Vec3 → ℝ}
    (hf : Measurable F) (hg : Measurable G)
    (hnf : ∀ w, 0 ≤ F w) (hng : ∀ w, 0 ≤ G w) :
    let d := fun w => |F w - G w|
    QplusENN F F v ≤ QplusENN G G v + (QplusENN d F v + QplusENN G d v) := by
  let d := fun w => |F w - G w|
  have hd : Measurable d := by
    simpa only [d, Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm
  change QplusENN F F v ≤ QplusENN G G v + (QplusENN d F v + QplusENN G d v)
  rw [c_gain_prod v hf hf, c_gain_prod v hg hg, c_gain_prod v hd hf,
    c_gain_prod v hg hd,
    ← lintegral_add_left (c_gain_integrand_meas v hd hf).ennreal_ofReal,
    ← lintegral_add_left (c_gain_integrand_meas v hg hg).ennreal_ofReal]
  apply lintegral_mono
  intro z
  let x := vPost v z.1 z.2.1
  let y := wPost v z.1 z.2.1
  let r := ‖v - z.1‖
  have hr : 0 ≤ r := norm_nonneg _
  have hd' : ∀ w, 0 ≤ d w := fun _ => abs_nonneg _
  change ENNReal.ofReal (r * (F x * F y)) ≤
    ENNReal.ofReal (r * (G x * G y)) +
      (ENNReal.ofReal (r * (d x * F y)) + ENNReal.ofReal (r * (G x * d y)))
  have h₁ := mul_nonneg hr (mul_nonneg (hd' x) (hnf y))
  have h₂ := mul_nonneg hr (mul_nonneg (hng x) (hd' y))
  rw [← ENNReal.ofReal_add h₁ h₂,
    ← ENNReal.ofReal_add (mul_nonneg hr (mul_nonneg (hng x) (hng y)))
      (add_nonneg h₁ h₂), ← mul_add, ← mul_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hr
  have hx : F x - G x ≤ d x := le_abs_self _
  have hy : F y - G y ≤ d y := le_abs_self _
  nlinarith only [mul_le_mul_of_nonneg_right hx (hnf y),
    mul_le_mul_of_nonneg_left hy (hng x)]

set_option maxHeartbeats 800000 in
private lemma c_gain_difference (hZ5 : ZhuCarlemanZ5)
    {p A ε : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ F G : Vec3 → ℝ,
      CVelProfile p A F → CVelProfile p A G →
      ∀ v, Qplus F F v - Qplus G G v ≤
        ε + C * ∫ w : Vec3, ang w * |F w - G w| := by
  obtain ⟨K, hK, hmix⟩ := c_mixed_gain hZ5 hp hA
  have hc : Continuous (fun δ : ℝ => 2 * K * (A * (2 * Real.pi * δ ^ 2))) := by
    fun_prop
  have he : 2 * K * (A * (2 * Real.pi * (0 : ℝ) ^ 2)) < ε := by
    simpa using hε
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 * K * (A * (2 * Real.pi * δ ^ 2)) < ε :=
    (hc.continuousAt.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hsmall, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ' : 0 < δ := hδ
  refine ⟨2 * K * δ⁻¹, by positivity, ?_⟩
  intro F G hf hg v
  let d := fun w => |F w - G w|
  have hd : CVelProfile p A d := c_vel_profile_diff hA hf hg
  have hf' := c_gain_real v hf.1 hf.2.1
    (lt_of_le_of_lt (hmix δ hδ' F F hf hf v) ENNReal.ofReal_lt_top)
  have hg' := c_gain_real v hg.1 hg.2.1
    (lt_of_le_of_lt (hmix δ hδ' G G hg hg v) ENNReal.ofReal_lt_top)
  have hdiff := c_gain_difference_enn v hf.1 hg.1 hf.2.1 hg.2.1
  change QplusENN F F v ≤ QplusENN G G v +
    (QplusENN d F v + QplusENN G d v) at hdiff
  rw [← hf', ← hg', c_plus_symm hZ5 hg.1 hd.1 hg.2.1 hd.2.1 v] at hdiff
  let J := ∫ w : Vec3, ang w * d w
  have hJ : 0 ≤ J := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hd.2.1 w)
  let R := K * (A * (2 * Real.pi * δ ^ 2) + δ⁻¹ * J)
  have hR : 0 ≤ R := by unfold R; positivity
  have hG : 0 ≤ Qplus G G v :=
    integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hg.2.1 _) (hg.2.1 _))
  have hbound : ENNReal.ofReal (Qplus F F v) ≤
      ENNReal.ofReal (Qplus G G v) + (ENNReal.ofReal R + ENNReal.ofReal R) :=
    hdiff.trans (add_le_add le_rfl
      (add_le_add (hmix δ hδ' d F hd hf v) (hmix δ hδ' d G hd hg v)))
  rw [← ENNReal.ofReal_add hR hR, ← ENNReal.ofReal_add hG (add_nonneg hR hR)] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg hG (add_nonneg hR hR))).mp hbound
  change Qplus F F v - Qplus G G v ≤ ε + 2 * K * δ⁻¹ * J
  unfold R at hreal
  nlinarith only [hreal, hsmall]

private lemma c_frequency_distance (v w : Vec3) :
    ‖v - w‖ ≤ 2 * ang v * ang w := by
  have h₁ := le_mul_of_one_le_right (ang_pos v).le (one_le_ang w)
  have h₂ := le_mul_of_one_le_left (ang_pos w).le (one_le_ang v)
  have h₃ := (norm_sub_le v w).trans (add_le_add (norm_le_ang v) (norm_le_ang w))
  nlinarith

private lemma c_frequency_integrable {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {F : Vec3 → ℝ} (hf : CVelProfile p A F) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * F w) volume := by
  have hi := c_velocity_integrable hp hA hf.1 hf.2.2
  apply (hi.const_mul (2 * ang v)).mono'
  · exact (((measurable_const.sub measurable_id).norm).mul hf.1).aestronglyMeasurable
  · filter_upwards with w
    change ‖‖v - w‖ * F w‖ ≤ 2 * ang v * (ang w * F w)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hf.2.1 w)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c_frequency_distance v w) (hf.2.1 w)

private lemma c_loss_difference {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {F G : Vec3 → ℝ} (hf : CVelProfile p A F) (hg : CVelProfile p A G)
    (v : Vec3) (hv : ang v ^ p * G v ≤ A) (hle : G v ≤ F v) :
    G v * nu G v - F v * nu F v ≤
      2 * A * ∫ w : Vec3, ang w * |F w - G w| := by
  have hd := c_vel_profile_diff hA hf hg
  have hi := c_velocity_integrable hp hA hd.1 hd.2.2
  let J := ∫ w : Vec3, ang w * |F w - G w|
  have hJ : 0 ≤ J :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)
  have hnu : 0 ≤ nu F v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.2.1 w)
  have hdnu : nu G v - nu F v ≤ 2 * ang v * J := by
    unfold nu J
    rw [← integral_sub (c_frequency_integrable hp hA hg v)
      (c_frequency_integrable hp hA hf v), ← integral_const_mul]
    apply integral_mono
      ((c_frequency_integrable hp hA hg v).sub (c_frequency_integrable hp hA hf v))
      (hi.const_mul (2 * ang v))
    intro w
    change ‖v - w‖ * G w - ‖v - w‖ * F w ≤
      2 * ang v * (ang w * |F w - G w|)
    rw [← mul_sub, ← mul_assoc]
    have hab : G w - F w ≤ |F w - G w| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (c_frequency_distance v w) (abs_nonneg _))
  have hweight : ang v * G v ≤ A := by
    have h : ang v ≤ ang v ^ p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show (1 : ℝ) ≤ p by linarith)
    exact (mul_le_mul_of_nonneg_right h (hg.2.1 v)).trans hv
  change _ ≤ 2 * A * J
  nlinarith only [mul_le_mul_of_nonneg_right hle hnu,
    mul_le_mul_of_nonneg_left hdnu (hg.2.1 v),
    mul_le_mul_of_nonneg_right hweight hJ]

private lemma c_source_difference (hZ5 : ZhuCarlemanZ5)
    {p A ε : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ F G : Vec3 → ℝ,
      CVelProfile p A F → CVelProfile p A G →
      ∀ v, ang v ^ p * G v ≤ A → G v ≤ F v →
        Q F v - Q G v ≤ ε + C * ∫ w : Vec3, ang w * |F w - G w| := by
  obtain ⟨K, hK, hb⟩ := c_gain_difference hZ5 hp hA hε
  refine ⟨K + 2 * A, by positivity, ?_⟩
  intro F G hf hg v hv hle
  have h₁ := hb F G hf hg v
  have h₂ := c_loss_difference hp hA hf hg v hv hle
  unfold Q
  linarith

private noncomputable def cTravel (d : ℝ → CPhase → ℝ) (t : ℝ) (z : CPhase) : ℝ :=
  ∫ s in Icc (0 : ℝ) t, (cMoment d s (shift3D s (shift3D (-t) z)).1).toReal

private lemma c_point_lines {p A t : ℝ} {h : ℝ → CPhase → ℝ}
    (hA : 0 ≤ A) (hm : Measurable (Function.uncurry h))
    (hb : ∀ s ∈ Icc (0 : ℝ) t, weightedSupENN3D p (h s) ≤ ENNReal.ofReal A) :
    ∀ᵐ z : CPhase ∂volume, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t),
      ang z.2 ^ p * h s (shift3D s z) ≤ A := by
  let S := {y : CPhase × ℝ | ang y.1.2 ^ p * h y.2 (shift3D y.2 y.1) ≤ A}
  have hshift : Measurable (fun y : CPhase × ℝ => shift3D y.2 y.1) :=
    c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hval : Measurable (fun y : CPhase × ℝ => h y.2 (shift3D y.2 y.1)) :=
    hm.comp (measurable_snd.prodMk hshift)
  have ha : Measurable (fun y : CPhase × ℝ => ang y.1.2 ^ p) := by
    unfold ang angR
    fun_prop
  have hS : MeasurableSet S := measurableSet_le (ha.mul hval) measurable_const
  have h : ∀ᵐ y ∂(volume : Measure CPhase).prod (volume.restrict (Icc (0 : ℝ) t)),
      y ∈ S := by
    apply c_sections hS
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    filter_upwards [(c_shift_mp s).quasiMeasurePreserving.ae
      (c_ae_bound hA (hb s hs))] with z hz
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (Real.rpow_nonneg (ang_pos z.2).le p)).trans hz
  exact Measure.ae_ae_of_ae_prod h

private lemma c_moment_real {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {d : ℝ → CPhase → ℝ} {s : ℝ} {x : Torus3}
    (hm : Measurable (d s))
    (hb : weightedSupENNVel p (fun w => d s (x, w)) ≤ ENNReal.ofReal A) :
    (cMoment d s x).toReal = ∫ w : Vec3, ang w * |d s (x, w)| := by
  have hm' : Measurable (fun w : Vec3 => d s (x, w)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hi := (c_velocity_integrable hp hA hm' hb).norm
  have hi' : Integrable (fun w : Vec3 => ang w * |d s (x, w)|) volume := by
    apply hi.congr
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ang_pos w)]
  have hn : ∀ w : Vec3, 0 ≤ ang w * |d s (x, w)| :=
    fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)
  unfold cMoment
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

private lemma c_travel_integral {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ s, 0 ≤ f s)
    (hle : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b) :
    IntegrableOn f (Icc (0 : ℝ) t) volume ∧
      (∫ s in Icc (0 : ℝ) t, f s) ≤ b * t := by
  have hi : IntegrableOn (fun _ : ℝ => b) (Icc (0 : ℝ) t) volume :=
    integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := t)).ne
  have hf : IntegrableOn f (Icc (0 : ℝ) t) volume := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [hle] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hn s)]
    exact hs
  refine ⟨hf, (integral_mono_ae hf hi hle).trans ?_⟩
  rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]

private lemma c_cost_integral {t ε C : ℝ} (ht : 0 ≤ t)
    {f d F : ℝ → ℝ} (hi : IntegrableOn f (Icc (0 : ℝ) t) volume)
    (hb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), cRise d F s ≤ ε + C * f s) :
    (∫ s in Icc (0 : ℝ) t, cRise d F s) ≤
      ε * t + C * ∫ s in Icc (0 : ℝ) t, f s := by
  have hc : IntegrableOn (fun _ : ℝ => ε) (Icc (0 : ℝ) t) volume :=
    integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := t)).ne
  refine (integral_mono_of_nonneg (ae_of_all _ (c_rise_nonneg d F))
    (hc.add (hi.const_mul C)) hb).trans ?_
  change (∫ s in Icc (0 : ℝ) t, ε + C * f s) ≤
    ε * t + C * ∫ s in Icc (0 : ℝ) t, f s
  rw [integral_add hc (hi.const_mul C), integral_const_mul, setIntegral_const,
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht,
    smul_eq_mul, mul_comm t ε]

set_option maxHeartbeats 1200000 in
private lemma c_generated_lines (hZ5 : ZhuCarlemanZ5)
    {p P t2 ε : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ T : ℝ, 0 < T → T ≤ t2 →
      ∀ h k : ℝ → CPhase → ℝ,
        IsMild3DSolOn p T h → IsMild3DSolOn p T k →
        (∀ s ∈ Icc (0 : ℝ) T,
          weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
          weightedSupENN3D p (k s) ≤ ENNReal.ofReal P) →
        ∀ b : ℝ, 0 ≤ b →
          (∀ s ∈ Icc (0 : ℝ) T,
            fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
          ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z : CPhase ∂volume,
            |cGenerated h k t z| ≤
              ε + L * cTravel (fun s y => h s y - k s y) t z ∧
            cTravel (fun s y => h s y - k s y) t z ≤ b * t2 := by
  let e := ε / (2 * t2)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C, hC, hsrc⟩ := c_source_difference hZ5 hp hP he
  refine ⟨2 * C, by positivity, ?_⟩
  intro T hT hT' h k hh hk hb b hb' hflux t ht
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
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hgood] with z hz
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
  have h₁ : cRiseCost h k t z ≤ e * t + C * cTravel d t z :=
    c_cost_integral ht.1 hi (hboth.mono fun _ hs => hs.1)
  have h₂ : cRiseCost k h t z ≤ e * t + C * cTravel d t z :=
    c_cost_integral ht.1 hi (hboth.mono fun _ hs => hs.2)
  have htt := ht.2.trans hT'
  refine ⟨?_, htravel.trans (mul_le_mul_of_nonneg_left htt hb')⟩
  rw [abs_of_nonneg (c_generated_nonneg h k t z)]
  apply (min_le_right _ _).trans
  have he' : e * (2 * t2) = ε := by unfold e; field_simp
  change cRiseCost h k t z + cRiseCost k h t z ≤ ε + 2 * C * cTravel d t z
  nlinarith only [h₁, h₂, he', mul_le_mul_of_nonneg_left htt he.le]

private def cDrift (a : ℝ) (v : Vec3) : Torus3 :=
  fun i => ((a * v i : ℝ) : Torus1)

private lemma c_drift_add (a : ℝ) (v w : Vec3) :
    cDrift a (v + w) = cDrift a v + cDrift a w := by
  funext i
  simp [cDrift, mul_add]

private lemma c_drift_shift (s t : ℝ) (x : Torus3) (v : Vec3) :
    (shift3D s (shift3D (-t) (x, v))).1 = x + cDrift (s - t) v := by
  rw [c_shift_add, show -t + s = s - t by ring]
  rfl

private lemma c_drift_preimage {a κ : ℝ} (hκ : 0 < κ) (ha : a ≤ -κ)
    (y : Torus3) :
    ∃ w : Vec3, ‖w‖ ≤ 2 / κ ∧ cDrift a w = y := by
  let E := AddCircle.equivIoc (1 : ℝ) 0
  let u : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i => (E (y i)).1)
  have hu : ∀ i : Fin 3, 0 < u i ∧ u i ≤ 1 := by
    intro i
    have hi := (E (y i)).2
    change 0 < (E (y i)).1 ∧ (E (y i)).1 ≤ 1
    exact ⟨hi.1, by simpa only [zero_add] using hi.2⟩
  have hu2 : ∀ i : Fin 3, (u i) ^ 2 ≤ 1 := by
    intro i
    nlinarith [(hu i).1, (hu i).2]
  have hun : ‖u‖ ≤ 2 := by
    nlinarith [norm_sq_vec3 u, hu2 0, hu2 1, hu2 2, norm_nonneg u]
  have ha0 : a ≠ 0 := by linarith
  have hab : κ ≤ |a| := by linarith [neg_le_abs a]
  refine ⟨a⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
    apply (div_le_div_iff₀ (abs_pos.mpr ha0) hκ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hun hκ.le]
  · funext i
    have he : ((u i : ℝ) : Torus1) = y i := by
      exact E.symm_apply_apply (y i)
    have hmul : a * (a⁻¹ • u : Vec3) i = u i := by
      change a * (a⁻¹ * u i) = u i
      rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    unfold cDrift
    rw [hmul, he]

private lemma c_swap_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → Y → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ) = ∫⁻ y, ∫⁻ x, f x y ∂μ ∂ν := by
  exact (lintegral_prod _ hf.aemeasurable).symm.trans
    (lintegral_prod_symm _ hf.aemeasurable)

private lemma c_torus_volume :
    (volume : Measure Torus3) univ = 1 := by
  letI : IsProbabilityMeasure (volume : Measure Torus1) := by
    constructor
    simp [Torus1]
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure Torus1))) univ = 1
  exact measure_univ

private lemma c_drift_translate {R κ a : ℝ}
    (hκ : 0 < κ) (ha : a ≤ -κ)
    (x y : Torus3) {f : Torus3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + cDrift a v)) ≤
      ∫⁻ v in Metric.closedBall (0 : Vec3) (R + 2 / κ),
        f (y + cDrift a v) := by
  obtain ⟨w, hw, he⟩ := c_drift_preimage hκ ha (x - y)
  let S := Metric.closedBall (0 : Vec3) R
  let U := Metric.closedBall (0 : Vec3) (R + 2 / κ)
  let F := U.indicator (fun v => f (y + cDrift a v))
  have hm : Measurable F := by
    apply Measurable.indicator _ measurableSet_closedBall
    apply hf.comp
    unfold cDrift
    fun_prop
  have hmp : MeasurePreserving (fun v : Vec3 => v + w) volume volume :=
    measurePreserving_add_right volume w
  have htrans : (∫⁻ v : Vec3, F (v + w)) = ∫⁻ v : Vec3, F v := by
    rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
  rw [← lintegral_indicator measurableSet_closedBall,
    ← lintegral_indicator measurableSet_closedBall]
  change (∫⁻ v : Vec3, S.indicator (fun u => f (x + cDrift a u)) v) ≤
    ∫⁻ v : Vec3, F v
  rw [← htrans]
  apply lintegral_mono
  intro v
  change S.indicator (fun u => f (x + cDrift a u)) v ≤ F (v + w)
  by_cases hv : v ∈ S
  · have hv' : ‖v‖ ≤ R := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using hv
    have hmem : v + w ∈ U := by
      simp only [U, Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hv' hw)
    have he' : y + cDrift a (v + w) = x + cDrift a v := by
      rw [c_drift_add, he]
      abel
    unfold F
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hmem, he']
  · rw [Set.indicator_of_notMem hv]
    exact bot_le

set_option maxHeartbeats 600000 in
private lemma c_drift_average (R : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ a : ℝ, a ≤ -κ →
      ∀ x : Torus3, ∀ f : Torus3 → ℝ≥0∞, Measurable f →
        (∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + cDrift a v)) ≤
          ENNReal.ofReal V * ∫⁻ y : Torus3, f y := by
  let U := Metric.closedBall (0 : Vec3) (R + 2 / κ)
  have hU : (volume : Measure Vec3) U ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) (R + 2 / κ)).measure_lt_top.ne
  refine ⟨((volume : Measure Vec3) U).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro a ha x f hf
  let J := ∫⁻ v in Metric.closedBall (0 : Vec3) R, f (x + cDrift a v)
  have hm : Measurable (Function.uncurry
      (fun (y : Torus3) (v : Vec3) => f (y + cDrift a v))) := by
    apply hf.comp
    unfold cDrift
    fun_prop
  have he : ∀ v : Vec3, (∫⁻ y : Torus3, f (y + cDrift a v)) =
      ∫⁻ y : Torus3, f y := by
    intro v
    have hmp : MeasurePreserving (fun y : Torus3 => y + cDrift a v)
        volume volume := measurePreserving_add_right volume _
    rw [← lintegral_map hf hmp.measurable, hmp.map_eq]
  calc
    J = ∫⁻ _y : Torus3, J := by
      rw [lintegral_const, c_torus_volume, mul_one]
    _ ≤ ∫⁻ y : Torus3, ∫⁻ v in U, f (y + cDrift a v) := by
      apply lintegral_mono
      intro y
      exact c_drift_translate hκ ha x y hf
    _ = ∫⁻ v in U, ∫⁻ y : Torus3, f (y + cDrift a v) :=
      c_swap_lintegral volume (volume.restrict U)
        (fun y v => f (y + cDrift a v)) hm
    _ = _ := by
      simp_rw [he]
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_toReal hU, mul_comm]

private lemma c_moment_mass {p A D : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {d : ℝ → CPhase → ℝ} (hm : Measurable (Function.uncurry d))
    (s : ℝ) (hb : weightedSupENN3D p (d s) ≤ ENNReal.ofReal A)
    (hd : (∫ z : CPhase, ang z.2 ^ 2 * |d s z|) ≤ D) :
    (∫⁻ x : Torus3, cMoment d s x) ≤ ENNReal.ofReal D := by
  have hi := c_weight_integrable hp hA (c_slice_meas hm s) hb
  have hn : ∀ z : CPhase, 0 ≤ ang z.2 ^ 2 * |d s z| :=
    fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have ha : Measurable (fun z : CPhase => ang z.2 ^ 2) := by
    unfold ang angR
    fun_prop
  have hm' : Measurable (fun z : CPhase =>
      ENNReal.ofReal (ang z.2 ^ 2 * |d s z|)) := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using
      (ha.mul (c_slice_meas hm s).norm).ennreal_ofReal
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hd)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  change _ ≤ ∫⁻ z, ENNReal.ofReal (ang z.2 ^ 2 * |d s z|)
    ∂((volume : Measure Torus3).prod (volume : Measure Vec3))
  rw [lintegral_prod _ hm'.aemeasurable]
  apply lintegral_mono
  intro x
  unfold cMoment
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (show ang v ≤ ang v ^ 2 by
      nlinarith [one_le_ang v]) (abs_nonneg _))

private noncomputable def cEarly (d : ℝ → CPhase → ℝ)
    (t κ : ℝ) (z : CPhase) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) (t - κ),
    cMoment d s (z.1 + cDrift (s - t) z.2)

set_option maxHeartbeats 800000 in
private lemma c_early_average {p A t2 κ : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (ht2 : 0 < t2) (hκ : 0 < κ)
    (R : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ t D : ℝ, 0 ≤ t → t ≤ t2 → 0 ≤ D →
      ∀ d : ℝ → CPhase → ℝ, Measurable (Function.uncurry d) →
        (∀ s ∈ Icc (0 : ℝ) t,
          weightedSupENN3D p (d s) ≤ ENNReal.ofReal A) →
        (∀ s ∈ Icc (0 : ℝ) t,
          (∫ z : CPhase, ang z.2 ^ 2 * |d s z|) ≤ D) →
        ∀ x : Torus3,
          (∫⁻ v in Metric.closedBall (0 : Vec3) R, cEarly d t κ (x, v)) ≤
            ENNReal.ofReal (V * D) := by
  obtain ⟨B, hB, hball⟩ := c_drift_average R hκ
  refine ⟨B * t2, mul_nonneg hB ht2.le, ?_⟩
  intro t D ht htt hD d hm hb hd x
  let S := Metric.closedBall (0 : Vec3) R
  let I := Icc (0 : ℝ) (t - κ)
  let F := fun (v : Vec3) (s : ℝ) =>
    cMoment d s (x + cDrift (s - t) v)
  have hF : Measurable (Function.uncurry F) := by
    have hmap : Measurable (fun z : Vec3 × ℝ =>
        (z.2, x + cDrift (z.2 - t) z.1)) := by
      unfold cDrift
      fun_prop
    exact (c_moment_meas hm).comp hmap
  have htime : (volume : Measure ℝ) I ≤ ENNReal.ofReal t2 := by
    unfold I
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ v in S, cEarly d t κ (x, v)) =
        ∫⁻ s in I, ∫⁻ v in S, F v s :=
      c_swap_lintegral (volume.restrict S) (volume.restrict I) F hF
    _ ≤ ∫⁻ _s in I, ENNReal.ofReal B * ENNReal.ofReal D := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)]
        with s hs
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
      have hm' : Measurable (cMoment d s) :=
        (c_moment_meas hm).comp (measurable_const.prodMk measurable_id)
      exact (hball (s - t) (by linarith [hs.2]) x _ hm').trans
        (mul_le_mul_right (c_moment_mass hp hA hm s (hb s hs') (hd s hs')) _)
    _ ≤ ENNReal.ofReal (B * t2 * D) := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.ofReal_mul (mul_nonneg hB ht2.le), ENNReal.ofReal_mul hB]
      exact (mul_le_mul_right htime _).trans (le_of_eq (by ac_rfl))

private lemma c_travel_cut {t κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b)
    {f : ℝ → ℝ} {F : ℝ → ℝ≥0∞}
    (hi : IntegrableOn f (Icc (0 : ℝ) t) volume)
    (hn : ∀ s, 0 ≤ f s)
    (hle : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b)
    (hF : ∀ s, ENNReal.ofReal (f s) ≤ F s) :
    ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, f s) ≤
      ENNReal.ofReal (b * κ) + ∫⁻ s in Icc (0 : ℝ) (t - κ), F s := by
  let J := Icc (t - κ) t
  let I := Icc (0 : ℝ) (t - κ)
  let U := J.indicator (fun _ => ENNReal.ofReal b)
  let V := I.indicator F
  have hU : Measurable U := measurable_const.indicator measurableSet_Icc
  have he : (∫⁻ s : ℝ, U s) = ENNReal.ofReal (b * κ) := by
    unfold U J
    rw [lintegral_indicator measurableSet_Icc, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, show t - (t - κ) = κ by ring,
      ENNReal.ofReal_mul hb]
  have he' : (∫⁻ s : ℝ, V s) = ∫⁻ s in Icc (0 : ℝ) (t - κ), F s := by
    unfold V I
    rw [lintegral_indicator measurableSet_Icc]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ← he, ← he', ← lintegral_add_left hU]
  refine le_trans ?_ (lintegral_mono_set
    (show Icc (0 : ℝ) t ⊆ univ from subset_univ _)
    (f := fun s => U s + V s) (μ := volume) |>.trans (by simp))
  apply lintegral_mono_ae
  filter_upwards [hle, ae_restrict_mem measurableSet_Icc] with s hs hs'
  change ENNReal.ofReal (f s) ≤ U s + V s
  rcases le_total (t - κ) s with h | h
  · apply le_add_right
    unfold U
    rw [Set.indicator_of_mem (show s ∈ J from ⟨h, hs'.2⟩)]
    exact ENNReal.ofReal_le_ofReal hs
  · apply le_add_left
    unfold V
    rw [Set.indicator_of_mem (show s ∈ I from ⟨hs'.1, h⟩)]
    exact hF s

set_option maxHeartbeats 600000 in
private lemma c_travel_early {p A t κ b : ℝ}
    (ht : 0 ≤ t) (hκ : 0 < κ) (hb : 0 ≤ b)
    {d : ℝ → CPhase → ℝ} (hm : Measurable (Function.uncurry d))
    (hbd : ∀ s ∈ Icc (0 : ℝ) t,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal A)
    (hf : ∀ s ∈ Icc (0 : ℝ) t,
      fluxNorm3D (d s) ≤ ENNReal.ofReal b) :
    ∀ᵐ z : CPhase ∂volume, ENNReal.ofReal (cTravel d t z) ≤
      ENNReal.ofReal (b * κ) + cEarly d t κ z := by
  have hg := c_good_lines hm hbd
  filter_upwards [(c_shift_mp (-t)).quasiMeasurePreserving.ae hg] with z hz
  let w := shift3D (-t) z
  let f := fun s => (cMoment d s (shift3D s w).1).toReal
  have hfm : Measurable f := by
    have hmap : Measurable (fun s : ℝ => (s, (shift3D s w).1)) :=
      measurable_id.prodMk
        (c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)).fst
    exact ((c_moment_meas hm).comp hmap).ennreal_toReal
  have hfn : ∀ s, 0 ≤ f s := fun _ => ENNReal.toReal_nonneg
  have hfb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), f s ≤ b := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Icc] with s hs hs'
    have h := hs.2.trans (hf s hs')
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (le_of_eq (ENNReal.toReal_ofReal hb))
  have hi := (c_travel_integral ht hb hfm hfn hfb).1
  refine c_travel_cut (F := fun s => cMoment d s
    (z.1 + cDrift (s - t) z.2)) hκ hb hi hfn hfb ?_
  intro s
  have he : (shift3D s (shift3D (-t) z)).1 = z.1 + cDrift (s - t) z.2 :=
    c_drift_shift s t z.1 z.2
  rw [he]
  exact ENNReal.ofReal_toReal_le

private lemma c_spatial_tail {p A e R : ℝ} (he : 0 < e)
    (hR : A / e ≤ R) (v : Vec3) (hv : R < ‖v‖)
    {a b : ℝ} (hab : |a| ≤ |b|)
    (hb : ang v ^ 2 * |b| ≤ A * ang v ^ ((2 : ℝ) - p)) :
    ang v * |a| ≤ e * ang v ^ ((2 : ℝ) - p) := by
  have ha := ang_pos v
  have hA : A ≤ ang v * e :=
    (div_le_iff₀ he).mp (hR.trans (hv.le.trans (norm_le_ang v)))
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    ang v * (ang v * |a|) = ang v ^ 2 * |a| := by ring
    _ ≤ ang v ^ 2 * |b| := mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    _ ≤ A * ang v ^ ((2 : ℝ) - p) := hb
    _ ≤ (ang v * e) * ang v ^ ((2 : ℝ) - p) :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg ha.le _)
    _ = _ := by ring

private lemma c_spatial_inner {H δ L b κ a r : ℝ}
    (hH : 0 ≤ H) (hδ : 0 < δ) (hL : 0 < L)
    (hb : 0 ≤ b) (hκ : 0 < κ)
    (hsmall : L * (b * κ) ≤ δ) (v : Vec3) (hv : ang v ≤ H)
    (hr : 0 ≤ r) (ha : |a| ≤ δ + L * r)
    {E : ℝ≥0∞} (he : ENNReal.ofReal r ≤ ENNReal.ofReal (b * κ) + E) :
    ENNReal.ofReal (ang v * |a|) ≤
      ENNReal.ofReal (H * (δ + δ)) + ENNReal.ofReal (H * L) * E := by
  have h₁ : ang v * |a| ≤ H * δ + H * L * r := by
    calc
      _ ≤ H * (δ + L * r) := mul_le_mul hv ha (abs_nonneg _) hH
      _ = _ := by ring
  have h₂ : H * δ + H * L * (b * κ) ≤ H * (δ + δ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hH]
  refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hH hL.le)]
  refine (add_le_add le_rfl (mul_le_mul_right he _)).trans ?_
  rw [mul_add, ← add_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg hH hL.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal h₂) le_rfl

set_option maxHeartbeats 800000 in
private lemma c_spatial_integrate {p e R N M D : ℝ}
    (hp : 6 < p) (he : 0 < e) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hD' : 0 ≤ D)
    (g : Vec3 → ℝ) (F : Vec3 → ℝ≥0∞)
    (hF : (∫⁻ v in Metric.closedBall (0 : Vec3) R, F v) ≤ ENNReal.ofReal D)
    (hpoint : ∀ᵐ v : Vec3 ∂volume,
      (R < ‖v‖ → ang v * |g v| ≤ e * ang v ^ ((2 : ℝ) - p)) ∧
      (‖v‖ ≤ R → ENNReal.ofReal (ang v * |g v|) ≤
        ENNReal.ofReal N + ENNReal.ofReal M * F v)) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v * |g v|)) ≤
      ENNReal.ofReal (e * (∫ v : Vec3, ang v ^ ((2 : ℝ) - p)) +
        (N * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) R) +
          M * D)) := by
  let S := Metric.closedBall (0 : Vec3) R
  let K := fun v : Vec3 => e * ang v ^ ((2 : ℝ) - p)
  let U := fun v => ENNReal.ofReal N + ENNReal.ofReal M * F v
  have hK : Measurable (fun v => ENNReal.ofReal (K v)) := by
    unfold K ang angR
    fun_prop
  have hKn : ∀ v, 0 ≤ K v :=
    fun v => mul_nonneg he.le (Real.rpow_nonneg (ang_pos v).le _)
  have hKi : Integrable K volume := (c_kernel hp).1.const_mul e
  have hS : (volume : Measure Vec3) S ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) R).measure_lt_top.ne
  have hkernel : (∫⁻ v : Vec3, ENNReal.ofReal (K v)) =
      ENNReal.ofReal (e * ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ hKn)]
    unfold K
    rw [integral_const_mul]
  have hJ : 0 ≤ ∫ v : Vec3, ang v ^ ((2 : ℝ) - p) :=
    integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hV : 0 ≤ (volume : Measure Vec3).real S := ENNReal.toReal_nonneg
  calc
    _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (K v) + S.indicator U v := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with v hv
      by_cases hmem : v ∈ S
      · have hv' : ‖v‖ ≤ R := by
          simpa only [S, Metric.mem_closedBall, dist_zero_right] using hmem
        rw [Set.indicator_of_mem hmem]
        exact le_add_left (hv.2 hv')
      · have hv' : R < ‖v‖ := by
          by_contra! h
          exact hmem (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using h)
        exact le_add_right (ENNReal.ofReal_le_ofReal (hv.1 hv'))
    _ = ENNReal.ofReal (e * ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)) +
        (ENNReal.ofReal N * volume S + ENNReal.ofReal M * ∫⁻ v in S, F v) := by
      rw [lintegral_add_left hK, hkernel, lintegral_indicator measurableSet_closedBall]
      unfold U
      rw [lintegral_add_left measurable_const, lintegral_const,
        Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (mul_nonneg he.le hJ)
        (add_nonneg (mul_nonneg hN hV) (mul_nonneg hM hD')),
        ENNReal.ofReal_add (mul_nonneg hN hV) (mul_nonneg hM hD'),
        ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hM]
      have heq : ENNReal.ofReal ((volume : Measure Vec3).real S) = volume S :=
        ENNReal.ofReal_toReal hS
      rw [heq]
      exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hF _))

set_option maxHeartbeats 1500000 in
private lemma c_spatial_average {p A t2 ε : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (ht2 : 0 < t2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 < B ∧
      ∀ (t D : ℝ), 0 ≤ t → t ≤ t2 → 0 ≤ D →
        ∀ d : ℝ → CPhase → ℝ, Measurable (Function.uncurry d) →
          (∀ s ∈ Icc (0 : ℝ) t,
            weightedSupENN3D p (d s) ≤ ENNReal.ofReal A) →
          (∀ s ∈ Icc (0 : ℝ) t,
            (∫ z : CPhase, ang z.2 ^ 2 * |d s z|) ≤ D) →
          ∀ g : CPhase → ℝ,
            (∀ᵐ z : CPhase ∂volume, |g z| ≤ |d t z|) →
            (∀ᵐ z : CPhase ∂volume, |g z| ≤ δ + L * cTravel d t z) →
            fluxNorm3D g ≤ ENNReal.ofReal (ε + B * D) := by
  let J := ∫ v : Vec3, ang v ^ ((2 : ℝ) - p)
  have hJ : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  let e := ε / (2 * (J + 1))
  have he : 0 < e := by unfold e; positivity
  have heq : e * (2 * (J + 1)) = ε := by
    unfold e
    field_simp
  have heJ : e * J ≤ ε / 2 := by nlinarith
  let R := A / e + 1
  have hR : 0 < R := by unfold R; positivity
  have hRA : A / e ≤ R := by unfold R; linarith
  let H := R + 1
  have hH : 0 < H := by unfold H; positivity
  let S := Metric.closedBall (0 : Vec3) R
  let V := (volume : Measure Vec3).real S
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let δ := ε / (4 * H * (V + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδeq : δ * (4 * H * (V + 1)) = ε := by
    unfold δ
    field_simp
  have hδV : H * (δ + δ) * V ≤ ε / 2 := by
    nlinarith only [hδeq, mul_pos hH hδ]
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  let b := K * A
  have hb : 0 ≤ b := mul_nonneg hK.le hA
  refine ⟨δ, hδ, ?_⟩
  intro L hL
  let κ := δ / (L * (b + 1))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκeq : κ * (L * (b + 1)) = δ := by
    unfold κ
    field_simp
  have hsmall : L * (b * κ) ≤ δ := by
    nlinarith only [hκeq, mul_pos hL hκ]
  obtain ⟨U, hU, havg⟩ := c_early_average hp hA ht2 hκ R
  refine ⟨H * L * U + 1, by positivity, ?_⟩
  intro t D ht htt hD d hm hbd hd g hgd hgt
  have hf : ∀ s ∈ Icc (0 : ℝ) t,
      fluxNorm3D (d s) ≤ ENNReal.ofReal b :=
    fun s hs => hflux A hA _ (hbd s hs)
  have hcut := c_travel_early ht hκ hb hm hbd hf
  have hdom := c_weight_dom hA (hbd t ⟨ht, le_rfl⟩)
  have hpoint : ∀ᵐ z : CPhase
      ∂((volume : Measure Torus3).prod (volume : Measure Vec3)),
      (R < ‖z.2‖ →
        ang z.2 * |g z| ≤ e * ang z.2 ^ ((2 : ℝ) - p)) ∧
      (‖z.2‖ ≤ R → ENNReal.ofReal (ang z.2 * |g z|) ≤
        ENNReal.ofReal (H * (δ + δ)) +
          ENNReal.ofReal (H * L) * cEarly d t κ z) := by
    filter_upwards [hgd, hgt, hcut, hdom] with z hz hz' hc hw
    constructor
    · intro hv
      exact c_spatial_tail he hRA z.2 hv hz hw
    · intro hv
      have hav : ang z.2 ≤ H := by
        have hbr : ang z.2 ≤ 1 + ‖z.2‖ := by
          nlinarith [ang_sq z.2, norm_nonneg z.2]
        unfold H
        linarith
      have hn : 0 ≤ cTravel d t z :=
        integral_nonneg fun _ => ENNReal.toReal_nonneg
      exact c_spatial_inner hH.le hδ hL hb hκ hsmall z.2 hav hn hz' hc
  unfold fluxNorm3D
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hpoint] with x hx
  have hball := havg t D ht htt hD d hm hbd hd x
  have hi := c_spatial_integrate (R := R) hp he
    (mul_nonneg hH.le (add_nonneg hδ.le hδ.le)) (mul_nonneg hH.le hL.le)
    (mul_nonneg hU hD) (fun v => g (x, v))
    (fun v => cEarly d t κ (x, v)) hball hx
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  change e * J + (H * (δ + δ) * V + H * L * (U * D)) ≤
    ε + (H * L * U + 1) * D
  nlinarith only [heJ, hδV, hD]

private lemma c_averaged_production
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p P t2 : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T D : ℝ), 0 < T → T ≤ t2 → 0 ≤ D →
        ∀ h k : ℝ → CPhase → ℝ,
          IsMild3DSolOn p T h → IsMild3DSolOn p T k →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D p (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
          (∀ t ∈ Icc (0 : ℝ) T, cError (h t) (k t) ≤ D) →
          ∀ t ∈ Icc (0 : ℝ) T,
            fluxNorm3D (cGenerated h k t) ≤ ENNReal.ofReal (ε + C * D) ∧
            ∀ b : ℝ, 0 ≤ b →
              (∀ s ∈ Icc (0 : ℝ) T,
                fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
              essSup (fun z : CPhase => ENNReal.ofReal |cGenerated h k t z|) volume ≤
                ENNReal.ofReal (ε + C * b) := by
  obtain ⟨δ, hδ, havg⟩ := c_spatial_average hp (add_nonneg hP hP) ht2 hε
  let e := min δ ε
  have he : 0 < e := lt_min hδ hε
  obtain ⟨L, hL, hline⟩ := c_generated_lines hZ5 hp hP ht2 he
  obtain ⟨B, hB, hspace⟩ := havg L hL
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  refine ⟨B + L * t2, by positivity, ?_⟩
  intro T D hT hT' hD h k hh hk hb herr t ht
  let d := fun s z => h s z - k s z
  have hd : Measurable (Function.uncurry d) := hh.meas.sub hk.meas
  have hdb : ∀ s ∈ Icc (0 : ℝ) T,
      weightedSupENN3D p (d s) ≤ ENNReal.ofReal (P + P) :=
    fun s hs => c_sub_bound hP hP (hb s hs).1 (hb s hs).2
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
  have hline' := hline T hT hT' h k hh hk hb
  constructor
  · have hf : ∀ s ∈ Icc (0 : ℝ) T,
        fluxNorm3D (d s) ≤ ENNReal.ofReal (K * (P + P)) :=
      fun s hs => hflux _ (add_nonneg hP hP) _ (hdb s hs)
    have ha := hline' (K * (P + P)) (by positivity) hf t ht
    refine (hspace t D ht.1 (ht.2.trans hT') hD d hd
      (fun s hs => hdb s (hsub hs)) (fun s hs => herr s (hsub hs))
      (cGenerated h k t) ?_ ?_).trans ?_
    · filter_upwards with z
      rw [abs_of_nonneg (c_generated_nonneg h k t z)]
      exact min_le_left _ _
    · filter_upwards [ha] with z hz
      exact hz.1.trans (add_le_add (min_le_left _ _) le_rfl)
    · apply ENNReal.ofReal_le_ofReal
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hL.le ht2.le)) hD)
  · intro b hb' hfb
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hline' b hb' hfb t ht] with z hz
    apply ENNReal.ofReal_le_ofReal
    refine hz.1.trans ?_
    apply add_le_add (min_le_right _ _)
    calc
      L * cTravel d t z ≤ L * (b * t2) :=
        mul_le_mul_of_nonneg_left hz.2 hL.le
      _ ≤ (B + L * t2) * b := by nlinarith [mul_nonneg hB.le hb']

private lemma c_transport_estimate
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p P t2 : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T r D : ℝ), 0 < T → T ≤ t2 → 0 < r → 0 ≤ D →
        ∀ h k : ℝ → CPhase → ℝ,
          IsMild3DSolOn p T h → IsMild3DSolOn p T k →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D p (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
          weightedSupENN3D p (fun z => h 0 z - k 0 z) < ENNReal.ofReal r →
          (∀ t ∈ Icc (0 : ℝ) T, cError (h t) (k t) ≤ D) →
          ∀ t ∈ Icc (0 : ℝ) T,
            fluxNorm3D (fun z => h t z - k t z) ≤ ENNReal.ofReal (ε + C * (r + D)) ∧
            ∀ b : ℝ, 0 ≤ b →
              (∀ s ∈ Icc (0 : ℝ) T,
                fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal b) →
              essSup (fun z : CPhase => ENNReal.ofReal |h t z - k t z|) volume ≤
                ENNReal.ofReal (ε + C * (r + b)) := by
  obtain ⟨K, hK, hflux⟩ := c_flux_constant hp
  obtain ⟨C, hC, hprod⟩ := c_averaged_production hZ4 hZ5 hp hP ht2 ε hε
  refine ⟨C + K + 1, by positivity, ?_⟩
  intro T r D hT hT' hr hD h k hh hk hb he herr t ht
  let a := fun z : CPhase => h 0 (shift3D (-t) z) - k 0 (shift3D (-t) z)
  have hma : Measurable a :=
    ((c_slice_meas hh.meas 0).sub (c_slice_meas hk.meas 0)).comp
      (c_shift_mp (-t)).measurable
  have ha : weightedSupENN3D p a ≤ ENNReal.ofReal r := by
    apply c_bound_of_ae
    exact (c_shift_mp (-t)).quasiMeasurePreserving.ae (c_ae_bound hr.le he.le)
  have hau : essSup (fun z => ENNReal.ofReal |a z|) volume ≤ ENNReal.ofReal r := by
    have ha' := c_lower_weight (q := 0) (show 0 ≤ p by linarith) hr.le ha
    simpa only [weightedSupENN3D, Real.rpow_zero, one_mul] using ha'
  have hd : ∀ᵐ z : CPhase ∂volume,
      |h t z - k t z| ≤ |a z| + |cGenerated h k t z| :=
    c_generated_bound hh hk ht
  obtain ⟨hgf, hgu⟩ := hprod T D hT hT' hD h k hh hk hb herr t ht
  constructor
  · refine (c_flux_dom (d := fun z => h t z - k t z)
      (b := cGenerated h k t) hma hd).trans ?_
    refine (add_le_add (hflux r hr.le a ha) hgf).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hK.le hr.le)
      (add_nonneg hε.le (mul_nonneg hC.le hD))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hr, hD, mul_nonneg hC.le hr.le, mul_nonneg hK.le hD]
  · intro b hb' hfb
    refine (c_sup_dom (d := fun z => h t z - k t z)
      (a := a) (b := cGenerated h k t) hd).trans ?_
    refine (add_le_add hau (hgu b hb' hfb)).trans ?_
    rw [← ENNReal.ofReal_add hr.le (add_nonneg hε.le (mul_nonneg hC.le hb'))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hb', mul_nonneg hC.le hr.le, mul_nonneg hK.le hr.le,
      mul_nonneg hK.le hb']

private lemma c_close_epsilon
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p P t2 : ℝ} (hp : 6 < p) (hP : 0 ≤ P) (ht2 : 0 < t2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (T r : ℝ), 0 < T → T ≤ t2 → 0 < r →
        ∀ h k : ℝ → CPhase → ℝ,
          IsMild3DSolOn p T h → IsMild3DSolOn p T k →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D p (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
          weightedSupENN3D p (fun z => h 0 z - k 0 z) < ENNReal.ofReal r →
          ∀ t ∈ Icc (0 : ℝ) T, CCloseBound (h t) (k t) (ε + A * r) := by
  obtain ⟨K, hK, hstab⟩ := c_error_uniform hZ4 hp hP ht2
  obtain ⟨C, hC, hsup⟩ :=
    c_transport_estimate hZ4 hZ5 hp hP ht2 (ε / 2) (by positivity)
  let d := ε / (2 * (C + 1))
  have hd : 0 < d := by unfold d; positivity
  have hde : d * (2 * (C + 1)) = ε := by
    unfold d
    field_simp
  have hd' : d ≤ ε := by nlinarith [mul_pos hd hC]
  have hCd : C * d ≤ ε / 2 := by nlinarith
  obtain ⟨B, hB, hflux⟩ := c_transport_estimate hZ4 hZ5 hp hP ht2 d hd
  let L := B * (1 + K)
  have hL : 0 < L := by unfold L; positivity
  let A := L + C * (1 + L)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro T r hT hT' hr h k hh hk hb he t ht
  have herr := hstab T r hT hT' hr h k hh hk hb he
  have hD : 0 ≤ K * r := (mul_pos hK hr).le
  have hF : ∀ s ∈ Icc (0 : ℝ) T,
      fluxNorm3D (fun z => h s z - k s z) ≤ ENNReal.ofReal (d + L * r) := by
    intro s hs
    have hv := (hflux T r (K * r) hT hT' hr hD h k hh hk hb he herr s hs).1
    have heq : d + B * (r + K * r) = d + L * r := by unfold L; ring
    rwa [heq] at hv
  refine ⟨(hF t ht).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hl : L ≤ A := by
      unfold A
      exact le_add_of_nonneg_right (by positivity)
    exact add_le_add hd' (mul_le_mul_of_nonneg_right hl hr.le)
  · have hs := (hsup T r (K * r) hT hT' hr hD h k hh hk hb he herr t ht).2
      (d + L * r) (by positivity) hF
    apply hs.trans
    apply ENNReal.ofReal_le_ofReal
    unfold A
    nlinarith [mul_pos hL hr]

private lemma c_modulus
    (C : ℝ → ℝ) (hC : ∀ ε > 0, 0 < C ε) :
    ∃ ω : ℝ → ℝ, Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ r > 0, 0 ≤ ω r ∧
        ∀ a : ℝ≥0∞, (∀ ε > 0, a ≤ ENNReal.ofReal (ε + C ε * r)) →
          a ≤ ENNReal.ofReal (ω r) := by
  let S := fun r : ℝ => {b : ℝ | ∃ ε : ℝ, 0 < ε ∧ b = ε + C ε * |r|}
  let ω := fun r => sInf (S r)
  have hne : ∀ r, (S r).Nonempty := by
    intro r
    exact ⟨1 + C 1 * |r|, 1, by norm_num, rfl⟩
  have hlo : ∀ r, ∀ b ∈ S r, 0 ≤ b := by
    intro r b hb
    obtain ⟨ε, hε, rfl⟩ := hb
    exact add_nonneg hε.le (mul_nonneg (hC ε hε).le (abs_nonneg _))
  have hbd : ∀ r, BddBelow (S r) := fun r => ⟨0, hlo r⟩
  have hω : ∀ r, 0 ≤ ω r := fun r => le_csInf (hne r) (hlo r)
  have hupper : ∀ r ε : ℝ, 0 < ε → ω r ≤ ε + C ε * |r| := by
    intro r ε hε
    exact csInf_le (hbd r) (show ε + C ε * |r| ∈ S r from ⟨ε, hε, rfl⟩)
  refine ⟨ω, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hc := hC (ε / 2) (by positivity)
    have hd : 0 < ε / 2 / C (ε / 2) := by positivity
    have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r < ε / 2 / C (ε / 2) :=
      (gt_mem_nhds hd : ∀ᶠ r : ℝ in 𝓝 0, r < ε / 2 / C (ε / 2)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr'
    have hr0 : 0 < r := hr'
    have hh := hupper r (ε / 2) (by positivity)
    rw [abs_of_pos hr0] at hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω r)]
    have hlt := (lt_div_iff₀ hc).mp hr
    nlinarith
  · intro r hr
    refine ⟨hω r, ?_⟩
    intro a ha
    have hf : a ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (ha 1 (by norm_num)) ENNReal.ofReal_lt_top)
    have hle : a.toReal ≤ ω r := by
      apply le_csInf (hne r)
      intro b hb
      obtain ⟨ε, hε, rfl⟩ := hb
      rw [abs_of_pos hr]
      have hn : 0 ≤ ε + C ε * r :=
        add_nonneg hε.le (mul_nonneg (hC ε hε).le hr.le)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha ε hε)).trans
        (le_of_eq (ENNReal.toReal_ofReal hn))
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hf).symm
      _ ≤ ENNReal.ofReal (ω r) := ENNReal.ofReal_le_ofReal hle

theorem lem_Cclose
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (p W P t2 : ℝ) (hp : 6 < p) (hW : 0 ≤ W) (hP : W + 1 ≤ P) (ht2 : 0 < t2) :
    ∃ ω : ℝ → ℝ, Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ (f : ℝ → Torus1 × Vec3 → ℝ),
        IsMildPlanarSol p f → (∀ t ≥ 0, weightedNorm1D p (f t) ≤ W) →
        ∀ (T r : ℝ), 0 < T → T ≤ t2 → 0 < r →
          ∀ (h : ℝ → Torus3 × Vec3 → ℝ),
            IsMild3DSolOn p T h →
            (∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ P) →
            weightedSupENN3D p (fun xv => h 0 xv - liftPlanar (f 0) xv) < ENNReal.ofReal r →
            ∀ t ∈ Icc (0 : ℝ) T,
              fluxNorm3D (fun xv => h t xv - liftPlanar (f t) xv) ≤ ENNReal.ofReal (ω r) ∧
              essSup (fun xv : Torus3 × Vec3 =>
                ENNReal.ofReal |h t xv - liftPlanar (f t) xv|) volume ≤
                ENNReal.ofReal (ω r) := by
  have hP0 : 0 ≤ P := by linarith
  have haux := fun ε (hε : 0 < ε) =>
    c_close_epsilon hZ4 hZ5 hp hP0 ht2 ε hε
  choose A hA hest using haux
  let C := fun ε : ℝ => if he : 0 < ε then A ε he else 1
  have hC : ∀ ε > 0, 0 < C ε := by
    intro ε hε
    simpa only [C, dif_pos hε] using hA ε hε
  obtain ⟨ω, hlim, hω⟩ := c_modulus C hC
  refine ⟨ω, hlim, ?_⟩
  intro f hf hw T r hT hT' hr h hh hb he t ht
  let k := fun s => liftPlanar (f s)
  have hk : IsMild3DSolOn p T k := c_lift_sol hf hT.le
  have hbounds : ∀ s ∈ Icc (0 : ℝ) T,
      weightedSupENN3D p (h s) ≤ ENNReal.ofReal P ∧
      weightedSupENN3D p (k s) ≤ ENNReal.ofReal P := by
    intro s hs
    refine ⟨c_sup_le (c_finite hh hs) (hb s hs), ?_⟩
    exact (c_lift_bound (c_planar_sup hf hs.1 (hw s hs.1))).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hboth : ∀ ε > 0, CCloseBound (h t) (k t) (ε + C ε * r) := by
    intro ε hε
    simp only [C, dif_pos hε]
    exact hest ε hε T r hT hT' hr h k hh hk hbounds he t ht
  exact ⟨(hω r hr).2 _ (fun ε hε => (hboth ε hε).1),
    (hω r hr).2 _ (fun ε hε => (hboth ε hε).2)⟩

private noncomputable def cJoin (a : ℝ) (h k : ℝ → CPhase → ℝ) :
    ℝ → CPhase → ℝ :=
  fun t => if t ≤ a then h t else k (t - a)

private lemma c_join_left {a t : ℝ} {h k : ℝ → CPhase → ℝ} (ht : t ≤ a) :
    cJoin a h k t = h t := by
  simp [cJoin, ht]

private lemma c_join_right {a t : ℝ} {h k : ℝ → CPhase → ℝ}
    (he : k 0 = h a) (ht : a ≤ t) :
    cJoin a h k t = k (t - a) := by
  rcases ht.eq_or_lt with hta | hta
  · subst t
    simp [cJoin, he]
  · simp [cJoin, not_le.mpr hta]

private lemma c_join_meas {a : ℝ} {h k : ℝ → CPhase → ℝ}
    (hh : Measurable (Function.uncurry h))
    (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (cJoin a h k)) := by
  have hm : Measurable (fun z : ℝ × CPhase => k (z.1 - a) z.2) :=
    hk.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have he : Function.uncurry (cJoin a h k) =
      (fun z : ℝ × CPhase =>
        if z.1 ≤ a then h z.1 z.2 else k (z.1 - a) z.2) := by
    funext z
    by_cases hz : z.1 ≤ a
    · simp [Function.uncurry, cJoin, hz]
    · simp [Function.uncurry, cJoin, hz]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hh hm

private lemma c_interval_congr {s t : ℝ} {f g : ℝ → ℝ}
    (hst : s ≤ t) (hi : IntervalIntegrable f volume s t)
    (he : EqOn f g (Icc s t)) :
    IntervalIntegrable g volume s t ∧
      (∫ r in s..t, g r) = ∫ r in s..t, f r := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst] at hi ⊢
    apply Integrable.congr hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact he hr
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    exact he.symm

private lemma c_join_mild {p a b : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : IsMild3DSolOn p a h) (hk : IsMild3DSolOn p b k)
    (he : k 0 = h a) :
    ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) (a + b),
      IntervalIntegrable
        (fun s => Q (fun u => cJoin a h k s ((shift3D s z).1, u)) z.2) volume 0 t ∧
      cJoin a h k t (shift3D t z) =
        cJoin a h k 0 z +
          ∫ s in (0 : ℝ)..t, Q (fun u => cJoin a h k s ((shift3D s z).1, u)) z.2 := by
  filter_upwards [hh.mild_eq, (c_shift_mp a).quasiMeasurePreserving.ae hk.mild_eq]
    with z hz hz'
  let J := fun s => Q (fun u => cJoin a h k s ((shift3D s z).1, u)) z.2
  let H := fun s => Q (fun u => h s ((shift3D s z).1, u)) z.2
  let K := fun r => Q (fun u => k r ((shift3D r (shift3D a z)).1, u)) z.2
  have hleft : ∀ t ∈ Icc (0 : ℝ) a,
      IntervalIntegrable J volume 0 t ∧
      cJoin a h k t (shift3D t z) = cJoin a h k 0 z + ∫ s in (0 : ℝ)..t, J s := by
    intro t ht
    have heq : EqOn H J (Icc 0 t) := by
      intro s hs
      unfold H J
      rw [c_join_left (hs.2.trans ht.2)]
    obtain ⟨hi, hi'⟩ := c_interval_congr ht.1 (hz t ht).1 heq
    refine ⟨hi, ?_⟩
    rw [c_join_left ht.2, c_join_left ha, hi']
    exact (hz t ht).2
  intro t ht
  change IntervalIntegrable J volume 0 t ∧
    cJoin a h k t (shift3D t z) = cJoin a h k 0 z + ∫ s in (0 : ℝ)..t, J s
  rcases le_total t a with hta | hat
  · exact hleft t ⟨ht.1, hta⟩
  have hr : t - a ∈ Icc (0 : ℝ) b :=
    ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩
  have hik : IntervalIntegrable K volume 0 (t - a) := (hz' (t - a) hr).1
  have hik' : IntervalIntegrable (fun s => K (s - a)) volume a t := by
    simpa only [zero_add, sub_add_cancel] using hik.comp_sub_right a
  have heq : EqOn (fun s => K (s - a)) J (Icc a t) := by
    intro s hs
    change K (s - a) = J s
    unfold K J
    rw [c_shift_sub, c_join_right he hs.1]
  obtain ⟨hir, hir'⟩ := c_interval_congr hat hik' heq
  rw [intervalIntegral.integral_comp_sub_right, sub_self] at hir'
  obtain ⟨hil, hil'⟩ := hleft a ⟨ha, le_rfl⟩
  refine ⟨hil.trans hir, ?_⟩
  have hkr : k (t - a) (shift3D (t - a) (shift3D a z)) =
      k 0 (shift3D a z) + ∫ r in (0 : ℝ)..t - a, K r :=
    (hz' (t - a) hr).2
  rw [c_shift_sub, he] at hkr
  rw [c_join_left le_rfl] at hil'
  rw [c_join_right he hat, hkr, hil',
    ← intervalIntegral.integral_add_adjacent_intervals hil hir, hir', add_assoc]

private lemma c_join_on {p a b : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : IsMild3DSolOn p a h) (hk : IsMild3DSolOn p b k)
    (he : k 0 = h a) :
    IsMild3DSolOn p (a + b) (cJoin a h k) := by
  refine ⟨c_join_meas hh.meas hk.meas, ?_, ?_, c_join_mild ha hb hh hk he⟩
  · intro t ht z
    rcases le_total t a with hta | hat
    · rw [c_join_left hta]
      exact hh.nonneg t ⟨ht.1, hta⟩ z
    · rw [c_join_right he hat]
      exact hk.nonneg (t - a) ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩ z
  · obtain ⟨A, hA, hAb⟩ := hh.bounded
    obtain ⟨B, hB, hBb⟩ := hk.bounded
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro t ht
    rcases le_total t a with hta | hat
    · rw [c_join_left hta]
      exact (hAb t ⟨ht.1, hta⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [c_join_right he hat]
      exact (hBb (t - a) ⟨sub_nonneg.mpr hat, by linarith [ht.2]⟩).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

private lemma c_global_of_on {p : ℝ} {h : ℝ → CPhase → ℝ}
    (hh : ∀ T ≥ 0, IsMild3DSolOn p T h) :
    IsMild3DSol p h := by
  refine ⟨(hh 0 le_rfl).meas, ?_, fun T hT => (hh T hT).bounded, ?_⟩
  · intro t ht z
    exact (hh t ht).nonneg t ⟨ht, le_rfl⟩ z
  · have hall := ae_all_iff.mpr (fun n : ℕ =>
      (hh (n : ℝ) (by positivity)).mild_eq)
    filter_upwards [hall] with z hz
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hz n t ⟨ht, hn.le⟩

private lemma c_join_global {p a : ℝ} {h k : ℝ → CPhase → ℝ}
    (ha : 0 ≤ a) (hh : IsMild3DSolOn p a h) (hk : IsMild3DSol p k)
    (he : k 0 = h a) :
    IsMild3DSol p (cJoin a h k) := by
  apply c_global_of_on
  intro T hT
  exact c_restrict (c_join_on ha hT hh (c_global_on hk hT) he) (by linarith)

private lemma c_flux_integral_bound
    {T L : ℝ} {h : ℝ → CPhase → ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, fluxNorm3D (h s) ≤ ENNReal.ofReal L) :
    cFluxInt h T ≤ L * T := by
  unfold cFluxInt
  by_cases hi : IntegrableOn (fun s => (fluxNorm3D (h s)).toReal) (Icc (0 : ℝ) T) volume
  · calc
      (∫ s in Icc (0 : ℝ) T, (fluxNorm3D (h s)).toReal) ≤
          ∫ _s in Icc (0 : ℝ) T, L := by
            apply integral_mono_ae hi
              (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := T)).ne)
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb s hs)).trans
              (le_of_eq (ENNReal.toReal_ofReal hL))
      _ = L * T := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hT, smul_eq_mul, mul_comm]
  · rw [integral_undef hi]
    exact mul_nonneg hL hT

private lemma c_reach
    (hZ4 : ZhuGainLossZ4) {p q T A L : ℝ}
    (hp : 6 < p) (hq : 6 < q) (hT : 0 < T)
    (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ M : ℝ, A ≤ M ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal A →
        (∀ S : ℝ, 0 < S → S ≤ T →
          ∀ h : ℝ → CPhase → ℝ, IsMild3DSolOn p S h → h 0 = h0 →
            (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
            ∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D q (h t) ≤ ENNReal.ofReal L) →
        ∃ h : ℝ → CPhase → ℝ, IsMild3DSolOn p T h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ M := by
  obtain ⟨η, C, hη, hη', hC, hlocal, hgrowth⟩ := lem_Cloc hZ4 p hp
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
      ∀ h : ℝ → CPhase → ℝ, IsMild3DSolOn p S h → h 0 = h0 →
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
      ∃ h : ℝ → CPhase → ℝ, IsMild3DSolOn p S h ∧ h 0 = h0 ∧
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
        have hh' := c_restrict hh hsmall
        refine ⟨h, hh', he, hboot S hS hST h hh' he ?_⟩
        intro t ht
        exact (hbound t ⟨ht.1, ht.2.trans hsmall⟩).trans hM
      · let a := S - τ
        have ha : 0 < a := sub_pos.mpr (lt_of_not_ge hsmall)
        have haS : a ≤ S := sub_le_self _ hτ.le
        have han : a ≤ (n : ℝ) * τ := by unfold a; linarith
        obtain ⟨h, hh, he, hbound⟩ := ih a ha (haS.trans hST) han
        have hat : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
        have hac := c_sup_le (c_finite hh hat) (hbound a hat)
        obtain ⟨k, hk, hk0, hkb, _⟩ := hloc (h a) (c_slice_meas hh.meas a)
          (hh.nonneg a hat) hac
        have hsum : a + τ = S := sub_add_cancel _ _
        have hj := c_join_on ha.le hτ.le hh hk hk0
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

private lemma c_track
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p q W T ε : ℝ} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hW : 0 ≤ W) (hT : 0 < T) (hε : 0 < ε)
    (hf : IsMildPlanarSol p f)
    (hw : ∀ t ≥ 0, weightedNorm1D p (f t) ≤ W) :
    ∃ r : ℝ, 0 < r ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p (fun z => h0 z - liftPlanar (f 0) z) < ENNReal.ofReal r →
        ∃ h : ℝ → CPhase → ℝ, IsMild3DSolOn p T h ∧ h 0 = h0 ∧
          weightedSupENN3D q (fun z => h T z - liftPlanar (f T) z) ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM, hreach⟩ := c_reach hZ4 hp hq hT
    (show 1 ≤ W + 1 by linarith) (show 0 ≤ W + 1 by linarith)
  have hM0 : 0 ≤ M := by linarith
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, hinterp⟩ := c_interpolate (show 0 < q by linarith) hqp
    (add_nonneg hM0 hW) he
  obtain ⟨ω, hlim, hclose⟩ := lem_Cclose hZ4 hZ5 p W M T hp hW hM hT
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ω r < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  have hev' : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hrδ, hr1, hr⟩ := (hev.and (hev'.and self_mem_nhdsWithin)).exists
  have hr0 : 0 < r := hr
  have hfb : ∀ t ≥ 0, weightedSupENN3D p (liftPlanar (f t)) ≤ ENNReal.ofReal W :=
    fun t ht => c_lift_bound (c_planar_sup hf ht (hw t ht))
  refine ⟨r, hr0, ?_⟩
  intro h0 hm hn hdiff
  have hb0 : weightedSupENN3D p h0 ≤ ENNReal.ofReal (W + 1) := by
    have hb := c_add_back hr0.le hW hdiff.le (hfb 0 le_rfl)
    exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hcontrol : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → CPhase → ℝ, IsMild3DSolOn p S h → h 0 = h0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) S,
          weightedSupENN3D q (fun z => h t z - liftPlanar (f t) z) ≤ ENNReal.ofReal e := by
    intro S hS hST h hh he0 hb t ht
    have hinit : weightedSupENN3D p (fun z => h 0 z - liftPlanar (f 0) z) <
        ENNReal.ofReal r := by rw [he0]; exact hdiff
    have hu := (hclose f hf hw S r hS hST hr0 h hh hb hinit t ht).2
    exact hinterp _ (c_sub_bound hM0 hW (c_sup_le (c_finite hh ht) (hb t ht))
      (hfb t ht.1)) (hu.trans (ENNReal.ofReal_le_ofReal hrδ.le))
  obtain ⟨h, hh, he0, hb⟩ := hreach h0 hm hn hb0 (by
    intro S hS hST h hh he0 hb t ht
    have hd := hcontrol S hS hST h hh he0 hb t ht
    have hl := c_lower_weight hqp.le hW (hfb t ht.1)
    exact (c_add_back he.le hW hd hl).trans
      (ENNReal.ofReal_le_ofReal (by
        have : e ≤ 1 := min_le_right _ _
        linarith)))
  exact ⟨h, hh, he0, (hcontrol T hT le_rfl h hh he0 hb T ⟨hT.le, le_rfl⟩).trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

private lemma c_sup_congr {p : ℝ} {g k : CPhase → ℝ}
    (he : g =ᵐ[volume] k) :
    weightedSupENN3D p g = weightedSupENN3D p k := by
  unfold weightedSupENN3D
  apply essSup_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

private lemma c_persist
    (hZ4 : ZhuGainLossZ4) {p q : ℝ} (hp : 6 < p) (hq : 6 < q)
    (hqp : q < p) {h : ℝ → CPhase → ℝ}
    (hh : IsMild3DSol q h) (hfin : weightedSupENN3D p (h 0) ≠ ⊤) :
    IsMild3DSol p h := by
  refine ⟨hh.meas, hh.nonneg, ?_, hh.mild_eq⟩
  intro T hT
  let U := T + 1
  have hU : 0 < U := by unfold U; linarith
  obtain ⟨L, hL, hl⟩ := hh.bounded_on_Icc U hU.le
  let A := max 1 (weightedNorm3D p (h 0))
  have hA : 1 ≤ A := le_max_left _ _
  have ha : weightedSupENN3D p (h 0) ≤ ENNReal.ofReal A :=
    c_sup_le hfin (le_max_right _ _)
  obtain ⟨M, hM, hreach⟩ := c_reach hZ4 hp hq hU hA hL
  obtain ⟨k, hk, he, hb⟩ := hreach (h 0) (c_slice_meas hh.meas 0)
    (hh.nonneg 0 le_rfl) ha (by
      intro S hS hSU k hk he _ t ht
      have heq := c_local_unique hZ4 hq hS.le (c_lower_sol hk hqp.le)
        (c_global_on hh hS.le) he t ht
      rw [c_sup_congr heq]
      exact hl t ⟨ht.1, ht.2.trans hSU⟩)
  have heq := c_local_unique hZ4 hq hU.le (c_global_on hh hU.le)
    (c_lower_sol hk hqp.le) he.symm
  refine ⟨M, by linarith, ?_⟩
  intro t ht
  have htU : t ∈ Icc (0 : ℝ) U := ⟨ht.1, by unfold U; linarith [ht.2]⟩
  rw [c_sup_congr (heq t htU)]
  exact c_sup_le (c_finite hk htU) (hb t htU)

private lemma c_test_integrable {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : CPhase → ℝ} (hm : Measurable g)
    (hb : weightedSupENN3D p g ≤ ENNReal.ofReal A)
    {ψ : Vec3 → ℝ} (hψ : Measurable ψ)
    (hdom : ∀ v, |ψ v| ≤ 2 * ang v ^ 2) :
    Integrable (fun z : CPhase => ψ z.2 * g z) volume := by
  have hi := (c_weight_integrable hp hA hm hb).const_mul (2 : ℝ)
  apply hi.mono'
  · exact ((hψ.comp measurable_snd).mul hm).aestronglyMeasurable
  · filter_upwards with z
    change ‖ψ z.2 * g z‖ ≤ 2 * (ang z.2 ^ 2 * |g z|)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom z.2) (abs_nonneg _)

private lemma c_momentum_integrable {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : CPhase → ℝ} (hm : Measurable g)
    (hb : weightedSupENN3D p g ≤ ENNReal.ofReal A) :
    Integrable (fun z : CPhase => g z • z.2) volume := by
  apply (c_weight_integrable hp hA hm hb).mono'
  · exact (hm.smul measurable_snd).aestronglyMeasurable
  · filter_upwards with z
    change ‖g z • z.2‖ ≤ ang z.2 ^ 2 * |g z|
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (norm_le_ang z.2).trans (by nlinarith [one_le_ang z.2])

private lemma c_shift_integral (a : ℝ) {g : CPhase → ℝ}
    (hg : Measurable g) :
    (∫ z : CPhase, g (shift3D a z)) = ∫ z : CPhase, g z := by
  calc
    (∫ z : CPhase, g (shift3D a z)) =
        ∫ z : CPhase, g z ∂(volume.map (shift3D a)) := by
          symm
          exact integral_map (c_shift_mp a).measurable.aemeasurable
            hg.aestronglyMeasurable
    _ = _ := by rw [(c_shift_mp a).map_eq]

private lemma c_integral_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ]
    {g : X × Y → ℝ} (hg : Measurable g) :
    Measurable (fun x => ∫ y, g (x, y) ∂μ) := by
  first
  | exact hg.integral_prod_right'
  | exact hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma c_Q_meas {X : Type*} [MeasurableSpace X]
    {F : X × Vec3 → ℝ} (hF : Measurable F)
    {v : X → Vec3} (hv : Measurable v) :
    Measurable (fun x => Q (fun w => F (x, w)) (v x)) := by
  have hν : Measurable (fun x => nu (fun w => F (x, w)) (v x)) := by
    let G := fun z : X × Vec3 => ‖v z.1 - z.2‖ * F z
    have hG : Measurable G := by
      unfold G
      fun_prop
    exact c_integral_meas volume hG
  have hplus : Measurable (fun x =>
      Qplus (fun w => F (x, w)) (fun w => F (x, w)) (v x)) := by
    let G := fun z : (X × Vec3) × Sphere2 =>
      ‖v z.1.1 - z.1.2‖ *
        (F (z.1.1, vPost (v z.1.1) z.1.2 z.2.1) *
          F (z.1.1, wPost (v z.1.1) z.1.2 z.2.1))
    have hG : Measurable G := by
      unfold G vPost wPost
      fun_prop
    exact c_integral_meas volume (c_integral_meas sphereProb hG)
  have hdiag : Measurable (fun x => F (x, v x)) :=
    hF.comp (measurable_id.prodMk hv)
  exact hplus.sub (hdiag.mul hν)

private def CTest (ψ : Vec3 → ℝ) : Prop :=
  Measurable ψ ∧ (∀ v, |ψ v| ≤ 2 * ang v ^ 2) ∧
    ∀ (v w : Vec3) (σ : Sphere2),
      ψ (vPost v w σ.1) + ψ (wPost v w σ.1) = ψ v + ψ w

private def CCancel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (B : ℝ) : Prop :=
  Integrable g μ ∧ (∫ x, g x ∂μ) = 0 ∧ (∫ x, ‖g x‖ ∂μ) ≤ B

private lemma c_cancel_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    {g : X × Y → ℝ} {B : ℝ} (hg : Measurable g)
    (hc : ∀ᵐ x ∂μ, CCancel ν (fun y => g (x, y)) B) :
    CCancel (μ.prod ν) g (μ.real univ * B) := by
  have hi : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨hc.mono (fun _ hx => hx.1), ?_⟩
    apply (integrable_const B).mono'
    · exact (c_integral_meas ν hg.norm).aestronglyMeasurable
    · filter_upwards [hc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hx.2.2
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_prod _ hi]
    calc
      _ = ∫ _x, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        exact hc.mono fun _ hx => hx.2.1
      _ = 0 := integral_zero _ _
  · rw [integral_prod _ hi.norm]
    calc
      _ ≤ ∫ _x, B ∂μ := by
        apply integral_mono_ae
          ((integrable_prod_iff hg.aestronglyMeasurable).mp hi).2
          (integrable_const B)
        exact hc.mono fun _ hx => hx.2.2
      _ = μ.real univ * B := by rw [integral_const, smul_eq_mul]

private abbrev CCollision := (Vec3 × Vec3) × Sphere2

private noncomputable abbrev cCollisionMeasure : Measure CCollision :=
  ((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb

private noncomputable def cPairTerm (ψ : Vec3 → ℝ)
    (K : CCollision → ℝ) (z : CCollision) : ℝ :=
  ψ z.1.1 * (‖z.1.1 - z.1.2‖ * K z)

private noncomputable def cPairMass (ψ : Vec3 → ℝ)
    (K : CCollision → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (cPairTerm ψ K z) ∂cCollisionMeasure

private lemma c_pair_meas {ψ : Vec3 → ℝ} {K : CCollision → ℝ}
    (hψ : Measurable ψ) (hK : Measurable K) :
    Measurable (cPairTerm ψ K) := by
  unfold cPairTerm
  fun_prop

private lemma c_triple {g : CCollision → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂cCollisionMeasure) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        g ((v, w), σ) ∂sphereProb := by
  rw [lintegral_prod _ hg.aemeasurable]
  have hm : Measurable (fun z : Vec3 × Vec3 =>
      ∫⁻ σ, g (z, σ) ∂sphereProb) := hg.lintegral_prod_right'
  exact lintegral_prod _ hm.aemeasurable

set_option maxHeartbeats 600000 in
private lemma c_pair_sum {ψ : Vec3 → ℝ} {K : CCollision → ℝ}
    (hψ : Measurable ψ) (hnψ : ∀ v, 0 ≤ ψ v)
    (hK : Measurable K) (hnK : ∀ z, 0 ≤ K z)
    (hsym : ∀ v w : Vec3, ∀ σ : Sphere2,
      K ((v, w), σ) = K ((w, v), σ)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        ENNReal.ofReal ((ψ v + ψ w) * K ((v, w), σ)) ∂sphereProb) =
      cPairMass ψ K + cPairMass ψ K := by
  let a := fun z : CCollision => ENNReal.ofReal (cPairTerm ψ K z)
  let b := fun z : CCollision =>
    ENNReal.ofReal (ψ z.1.2 * (‖z.1.1 - z.1.2‖ * K z))
  have ha : Measurable a := (c_pair_meas hψ hK).ennreal_ofReal
  have hb : Measurable b := by
    unfold b
    fun_prop
  have hswap : (∫⁻ z, b z ∂cCollisionMeasure) =
      ∫⁻ z, a z ∂cCollisionMeasure := by
    rw [c_triple hb, lintegral_prod _ ha.aemeasurable]
    have hm : Measurable (fun z : Vec3 × Vec3 =>
        ∫⁻ σ, a (z, σ) ∂sphereProb) := ha.lintegral_prod_right'
    rw [lintegral_prod_symm _ hm.aemeasurable]
    apply lintegral_congr
    intro v
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro σ
    change ENNReal.ofReal (ψ w * (‖v - w‖ * K ((v, w), σ))) =
      ENNReal.ofReal (ψ w * (‖w - v‖ * K ((w, v), σ)))
    rw [norm_sub_rev v w, hsym v w σ]
  have hab : Measurable (fun z => a z + b z) := ha.add hb
  calc
    _ = ∫⁻ z, a z + b z ∂cCollisionMeasure := by
      rw [c_triple hab]
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro w
      apply lintegral_congr
      intro σ
      change ENNReal.ofReal ‖v - w‖ *
          ENNReal.ofReal ((ψ v + ψ w) * K ((v, w), σ)) =
        ENNReal.ofReal (ψ v * (‖v - w‖ * K ((v, w), σ))) +
          ENNReal.ofReal (ψ w * (‖v - w‖ * K ((v, w), σ)))
      have hn := mul_nonneg (norm_nonneg (v - w)) (hnK ((v, w), σ))
      rw [← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (hnψ v) hn) (mul_nonneg (hnψ w) hn)]
      congr 1
      ring
    _ = cPairMass ψ K + cPairMass ψ K := by
      rw [lintegral_add_left ha, hswap]
      rfl

private noncomputable def cGainPair (F : Vec3 → ℝ) (z : CCollision) : ℝ :=
  F (vPost z.1.1 z.1.2 z.2.1) * F (wPost z.1.1 z.1.2 z.2.1)

private noncomputable def cLossPair (F : Vec3 → ℝ) (z : CCollision) : ℝ :=
  F z.1.1 * F z.1.2

private lemma c_gain_pair_meas {F : Vec3 → ℝ} (hF : Measurable F) :
    Measurable (cGainPair F) := by
  unfold cGainPair vPost wPost
  fun_prop

private lemma c_loss_pair_meas {F : Vec3 → ℝ} (hF : Measurable F) :
    Measurable (cLossPair F) := by
  unfold cLossPair
  fun_prop

set_option maxHeartbeats 600000 in
private lemma c_pair_exchange {ψ F : Vec3 → ℝ}
    (hψ : Measurable ψ) (hnψ : ∀ v, 0 ≤ ψ v)
    (hinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ψ (vPost v w σ.1) + ψ (wPost v w σ.1) = ψ v + ψ w)
    (hF : Measurable F) (hnF : ∀ v, 0 ≤ F v) :
    cPairMass ψ (cGainPair F) = cPairMass ψ (cLossPair F) := by
  have hg := c_pair_sum hψ hnψ (c_gain_pair_meas hF)
    (fun z => mul_nonneg (hnF _) (hnF _)) (by
      intro v w σ
      simp only [cGainPair, vPost, wPost]
      rw [add_comm v w, norm_sub_rev v w])
  have hl := c_pair_sum hψ hnψ (c_loss_pair_meas hF)
    (fun z => mul_nonneg (hnF _) (hnF _)) (by
      intro v w σ
      exact mul_comm _ _)
  have he := collision_exchange_lintegral
    (fun v w x y => ENNReal.ofReal ((ψ v + ψ w) * (F x * F y)))
    (by fun_prop)
  simp only [hinv] at he
  have hd := hg.symm.trans (he.trans hl)
  rw [← two_mul, ← two_mul] at hd
  have hd' := congrArg (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x) hd
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    one_mul] using hd'

private lemma c_vel_dom_three {p A : ℝ} (hA : 0 ≤ A)
    {F : Vec3 → ℝ} (hn : ∀ v, 0 ≤ F v)
    (hb : weightedSupENNVel p F ≤ ENNReal.ofReal A) :
    ∀ᵐ v : Vec3 ∂volume,
      ang v ^ 3 * F v ≤ A * ang v ^ ((3 : ℝ) - p) := by
  have he := c_ae_sup (fun v => ENNReal.ofReal (ang v ^ p * |F v|)) volume
  filter_upwards [he] with v hv
  have hv' := (ENNReal.ofReal_le_ofReal_iff hA).mp (hv.trans hb)
  rw [abs_of_nonneg (hn v)] at hv'
  have ha := ang_pos v
  calc
    ang v ^ 3 * F v =
        ang v ^ ((3 : ℝ) - p) * (ang v ^ p * F v) := by
      rw [← mul_assoc, ← Real.rpow_add ha, sub_add_cancel]
      norm_cast
    _ ≤ ang v ^ ((3 : ℝ) - p) * A :=
      mul_le_mul_of_nonneg_left hv' (Real.rpow_nonneg ha.le _)
    _ = _ := mul_comm _ _

private lemma c_distance_bound (v w : Vec3) :
    ‖v - w‖ ≤ 2 * ang v * ang w := by
  have h₁ := le_mul_of_one_le_right (ang_pos v).le (one_le_ang w)
  have h₂ := le_mul_of_one_le_left (ang_pos w).le (one_le_ang v)
  calc
    ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ ang v + ang w := add_le_add (norm_le_ang v) (norm_le_ang w)
    _ ≤ 2 * ang v * ang w := by nlinarith

private lemma c_loss_point {ψ F g : Vec3 → ℝ}
    (hψ : ∀ v, ψ v ≤ 4 * ang v ^ 2)
    (hn : ∀ v, 0 ≤ F v) (hg : ∀ v, 0 ≤ g v)
    (v w : Vec3)
    (hv : ang v ^ 3 * F v ≤ g v)
    (hw : ang w ^ 3 * F w ≤ g w) :
    ψ v * (‖v - w‖ * (F v * F w)) ≤ 8 * g v * g w := by
  have hav := ang_pos v
  have haw := ang_pos w
  have hw' : ang w * F w ≤ g w := by
    have hsq : 1 ≤ ang w ^ 2 := by nlinarith [one_le_ang w]
    have hc : ang w ≤ ang w ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq haw.le]
    exact (mul_le_mul_of_nonneg_right hc (hn w)).trans hw
  calc
    ψ v * (‖v - w‖ * (F v * F w)) ≤
        (4 * ang v ^ 2) * ((2 * ang v * ang w) * (F v * F w)) :=
      mul_le_mul (hψ v)
        (mul_le_mul_of_nonneg_right (c_distance_bound v w) (mul_nonneg (hn v) (hn w)))
        (mul_nonneg (norm_nonneg _) (mul_nonneg (hn v) (hn w))) (by positivity)
    _ = 8 * (ang v ^ 3 * F v) * (ang w * F w) := by ring
    _ ≤ 8 * g v * g w :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hw'
        (mul_nonneg haw.le (hn w)) (mul_nonneg (by norm_num) (hg v))

set_option maxHeartbeats 600000 in
private lemma c_loss_mass_bound {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {ψ : Vec3 → ℝ} (hmψ : Measurable ψ)
    (hψ : ∀ v, ψ v ≤ 4 * ang v ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Vec3 → ℝ,
      Measurable F → (∀ v, 0 ≤ F v) →
      weightedSupENNVel p F ≤ ENNReal.ofReal A →
      cPairMass ψ (cLossPair F) ≤ ENNReal.ofReal B := by
  let g := fun v : Vec3 => A * ang v ^ ((3 : ℝ) - p)
  have hg : ∀ v, 0 ≤ g v :=
    fun v => mul_nonneg hA (Real.rpow_nonneg (ang_pos v).le _)
  have hi : Integrable g volume := (c_kernel_three hp).const_mul A
  let J := ∫ v : Vec3, g v
  have hJ : 0 ≤ J := integral_nonneg hg
  refine ⟨8 * J * J, by positivity, ?_⟩
  intro F hm hn hb
  have hd := c_vel_dom_three hA hn hb
  have hterm := (c_pair_meas hmψ (c_loss_pair_meas hm)).ennreal_ofReal
  have hw : ∀ v : Vec3,
      (∫⁻ w : Vec3, ENNReal.ofReal (8 * g v * g w)) =
        ENNReal.ofReal ((8 * J) * g v) := by
    intro v
    have hnn : ∀ᵐ w : Vec3 ∂volume, 0 ≤ 8 * g v * g w :=
      ae_of_all _ fun w => mul_nonneg (mul_nonneg (by norm_num) (hg v)) (hg w)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (8 * g v)) hnn,
      integral_const_mul]
    change ENNReal.ofReal (8 * g v * J) = ENNReal.ofReal (8 * J * g v)
    congr 1
    ring
  unfold cPairMass
  rw [c_triple hterm]
  calc
    _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (8 * g v * g w) := by
      apply lintegral_mono_ae
      filter_upwards [hd] with v hv
      apply lintegral_mono_ae
      filter_upwards [hd] with w hw'
      change (∫⁻ _σ : Sphere2,
        ENNReal.ofReal (ψ v * (‖v - w‖ * (F v * F w))) ∂sphereProb) ≤ _
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (c_loss_point hψ hn hg v w hv hw')
    _ = ENNReal.ofReal (8 * J * J) := by
      simp_rw [hw]
      have hnn : ∀ᵐ v : Vec3 ∂volume, 0 ≤ 8 * J * g v :=
        ae_of_all _ fun v => mul_nonneg (by positivity) (hg v)
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (8 * J)) hnn,
        integral_const_mul]

private lemma c_integrable_marginal {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {g : X × Y → ℝ} (hm : Measurable g) (hi : Integrable g (μ.prod ν)) :
    Integrable (fun x => ∫ y, g (x, y) ∂ν) μ := by
  apply hi.integral_norm_prod_left.mono'
    (c_integral_meas ν hm).aestronglyMeasurable
  exact ae_of_all _ fun x => norm_integral_le_integral_norm _

private lemma c_pair_marginal {ψ : Vec3 → ℝ} {K : CCollision → ℝ}
    (hψ : Measurable ψ) (hnψ : ∀ v, 0 ≤ ψ v)
    (hK : Measurable K) (hnK : ∀ z, 0 ≤ K z)
    (hf : cPairMass ψ K < ⊤)
    {m : Vec3 → ℝ}
    (he : ∀ v : Vec3, (∫ w : Vec3, ∫ σ : Sphere2,
      cPairTerm ψ K ((v, w), σ) ∂sphereProb) = m v) :
    Integrable m volume ∧ ENNReal.ofReal (∫ v, m v) = cPairMass ψ K := by
  have hm := c_pair_meas hψ hK
  have hn : ∀ z, 0 ≤ cPairTerm ψ K z :=
    fun z => mul_nonneg (hnψ _) (mul_nonneg (norm_nonneg _) (hnK z))
  have hi : Integrable (cPairTerm ψ K) cCollisionMeasure := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖cPairTerm ψ K z‖ₑ ∂cCollisionMeasure) < ⊤
    refine lt_of_eq_of_lt ?_ hf
    unfold cPairMass
    apply lintegral_congr
    intro z
    first
    | exact Real.enorm_eq_ofReal (hn z)
    | rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hn z)]
  have hi₁ := c_integrable_marginal hm hi
  have hm₁ := c_integral_meas sphereProb hm
  have hi₂ := c_integrable_marginal hm₁ hi₁
  have hv := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
  rw [integral_prod _ hi, integral_prod _ hi₁] at hv
  rw [← funext he]
  exact ⟨hi₂, hv⟩

private lemma c_cancel_difference {f g : Vec3 → ℝ} {B D : ℝ}
    (hi : Integrable f volume) (hj : Integrable g volume)
    (he : (∫ v, f v) = ∫ v, g v)
    (hb : (∫ v, ‖f v‖) ≤ B) (hd : (∫ v, ‖g v‖) ≤ D) :
    CCancel volume (fun v => f v - g v) (B + D) := by
  refine ⟨hi.sub hj, ?_, ?_⟩
  · rw [integral_sub hi hj, he, sub_self]
  · calc
      (∫ v, ‖f v - g v‖) ≤ ∫ v, ‖f v‖ + ‖g v‖ :=
        integral_mono (hi.sub hj).norm (hi.norm.add hj.norm)
          (fun v => norm_sub_le _ _)
      _ ≤ B + D := by
        rw [integral_add hi.norm hj.norm]
        exact add_le_add hb hd

private lemma c_nonneg_norm_bound {f : Vec3 → ℝ} {B : ℝ}
    (hn : ∀ v, 0 ≤ f v) (hb : (∫ v, f v) ≤ B) :
    (∫ v, ‖f v‖) ≤ B := by
  refine le_trans (le_of_eq ?_) hb
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (hn v)]

set_option maxHeartbeats 800000 in
private lemma c_collision_nonneg {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {ψ : Vec3 → ℝ} (hmψ : Measurable ψ)
    (hnψ : ∀ v, 0 ≤ ψ v) (hbψ : ∀ v, ψ v ≤ 4 * ang v ^ 2)
    (hinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ψ (vPost v w σ.1) + ψ (wPost v w σ.1) = ψ v + ψ w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Vec3 → ℝ,
      Measurable F → (∀ v, 0 ≤ F v) →
      weightedSupENNVel p F ≤ ENNReal.ofReal A →
      CCancel volume (fun v => ψ v * Q F v) B := by
  obtain ⟨B, hB, hbound⟩ := c_loss_mass_bound hp hA hmψ hbψ
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro F hm hn hb
  have hl := hbound F hm hn hb
  have he := c_pair_exchange hmψ hnψ hinv hm hn
  have hfl : cPairMass ψ (cLossPair F) < ⊤ :=
    lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  have hfg : cPairMass ψ (cGainPair F) < ⊤ := he.trans_lt hfl
  let G := fun v => ψ v * Qplus F F v
  let L := fun v => ψ v * (F v * nu F v)
  have hnG : ∀ v, 0 ≤ G v := by
    intro v
    apply mul_nonneg (hnψ v)
    exact integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hn _) (hn _))
  have hnL : ∀ v, 0 ≤ L v := by
    intro v
    exact mul_nonneg (hnψ v) (mul_nonneg (hn v)
      (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hn w)))
  obtain ⟨hiG, hIG⟩ := c_pair_marginal hmψ hnψ (c_gain_pair_meas hm)
    (fun z => mul_nonneg (hn _) (hn _)) hfg (m := G) (by
      intro v
      unfold G Qplus
      simp only [cPairTerm, cGainPair]
      simp_rw [integral_const_mul])
  obtain ⟨hiL, hIL⟩ := c_pair_marginal hmψ hnψ (c_loss_pair_meas hm)
    (fun z => mul_nonneg (hn _) (hn _)) hfl (m := L) (by
      intro v
      unfold L nu
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      simp [cPairTerm, cLossPair] <;> ring <;> simp)
  have hreal := congrArg ENNReal.toReal (hIG.trans (he.trans hIL.symm))
  rw [ENNReal.toReal_ofReal (integral_nonneg hnG),
      ENNReal.toReal_ofReal (integral_nonneg hnL)] at hreal
  have hLb : (∫ v, L v) ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp (hIL.le.trans hl)
  have hGb : (∫ v, G v) ≤ B := hreal.le.trans hLb
  have hdiff : (fun v => ψ v * Q F v) = (fun v => G v - L v) := by
    funext v
    exact mul_sub _ _ _
  rw [hdiff]
  exact c_cancel_difference hiG hiL hreal
    (c_nonneg_norm_bound hnG hGb) (c_nonneg_norm_bound hnL hLb)

private lemma c_collision_cancel
    (hZ4 : ZhuGainLossZ4) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {ψ : Vec3 → ℝ} (hψ : CTest ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Vec3 → ℝ,
      Measurable F → (∀ v, 0 ≤ F v) →
      weightedSupENNVel p F ≤ ENNReal.ofReal A →
      CCancel volume (fun v => ψ v * Q F v) B := by
  let φ := fun v : Vec3 => 2 * ang v ^ 2
  have hmφ : Measurable φ := by
    unfold φ ang angR
    fun_prop
  have hnφ : ∀ v, 0 ≤ φ v := fun v => mul_nonneg (by norm_num) (sq_nonneg _)
  have hbφ : ∀ v, φ v ≤ 4 * ang v ^ 2 := by
    intro v
    unfold φ
    nlinarith [sq_nonneg (ang v)]
  have hiφ : ∀ v w : Vec3, ∀ σ : Sphere2,
      φ (vPost v w σ.1) + φ (wPost v w σ.1) = φ v + φ w := by
    intro v w σ
    simp only [φ, ang_sq]
    linarith [norm_sq_vPost_add_wPost v w σ]
  have hn : ∀ v, 0 ≤ ψ v + φ v := by
    intro v
    have hv := (abs_le.mp (hψ.2.1 v)).1
    unfold φ
    linarith
  have hb : ∀ v, ψ v + φ v ≤ 4 * ang v ^ 2 := by
    intro v
    have hv := (abs_le.mp (hψ.2.1 v)).2
    unfold φ
    linarith
  have hi : ∀ v w : Vec3, ∀ σ : Sphere2,
      (ψ (vPost v w σ.1) + φ (vPost v w σ.1)) +
        (ψ (wPost v w σ.1) + φ (wPost v w σ.1)) =
        (ψ v + φ v) + (ψ w + φ w) := by
    intro v w σ
    linarith [hψ.2.2 v w σ, hiφ v w σ]
  obtain ⟨B, hB, hc⟩ :=
    c_collision_nonneg hp hA (hψ.1.add hmφ) hn hb hi
  obtain ⟨D, hD, hd⟩ := c_collision_nonneg hp hA hmφ hnφ hbφ hiφ
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro F hm hnF hF
  obtain ⟨hi₁, he₁, hb₁⟩ := hc F hm hnF hF
  obtain ⟨hi₂, he₂, hb₂⟩ := hd F hm hnF hF
  have he : (fun v => ψ v * Q F v) =
      (fun v => (ψ v + φ v) * Q F v - φ v * Q F v) := by
    funext v
    ring
  rw [he]
  exact c_cancel_difference hi₁ hi₂ (he₁.trans he₂.symm) hb₁ hb₂

private lemma c_shift_integrable {g : CPhase → ℝ}
    (hg : Measurable g) (hi : Integrable g volume) (a : ℝ) :
    Integrable (fun z => g (shift3D a z)) volume := by
  have hi' : Integrable g (volume.map (shift3D a)) := by
    rw [(c_shift_mp a).map_eq]
    exact hi
  exact (integrable_map_measure hg.aestronglyMeasurable
    (c_shift_mp a).measurable.aemeasurable).mp hi'

private lemma c_cancel_shift {B : ℝ} {g : CPhase → ℝ}
    (hg : Measurable g) (hc : CCancel volume g B) (a : ℝ) :
    CCancel volume (fun z => g (shift3D a z)) B := by
  refine ⟨c_shift_integrable hg hc.1 a, ?_, ?_⟩
  · exact (c_shift_integral a hg).trans hc.2.1
  · exact (c_shift_integral a hg.norm).le.trans hc.2.2

set_option maxHeartbeats 600000 in
private lemma c_test_conservation
    (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : IsMild3DSol p h)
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
  let R := fun z : ℝ × CPhase => G (z.1, shift3D z.1 z.2)
  have hR : Measurable R :=
    hG.comp (measurable_fst.prodMk c_shift_cont.measurable)
  have hc : ∀ s ∈ Icc (0 : ℝ) t,
      CCancel volume (fun z => R (s, z))
        ((volume : Measure Torus3).real univ * B) := by
    intro s hs
    have hm : Measurable (fun z => G (s, z)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    apply c_cancel_shift hm _ s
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
  have hshift := c_shift_integrable hmt hit t
  rw [← c_shift_integral t hmt]
  apply sub_eq_zero.mp
  rw [← integral_sub hshift h0]
  calc
    _ = ∫ z : CPhase, ∫ s, R (s, z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh.mild_eq] with z hz'
      change ψ z.2 * h t (shift3D t z) - ψ z.2 * h 0 z =
        ∫ s in Ioc (0 : ℝ) t,
          ψ z.2 * Q (fun w => h s ((shift3D s z).1, w)) z.2
      rw [(hz' t ht).2, intervalIntegral.integral_of_le ht, integral_const_mul]
      ring
    _ = ∫ z, R z ∂μ.prod volume := (integral_prod_symm _ hi).symm
    _ = 0 := hz

private lemma c_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

private lemma c_coordinate_bound (v : Vec3) (i : Fin 3) :
    |v i| ≤ ang v ^ 2 := by
  calc
    |v i| = |inner ℝ (stdBasis i) v| := by rw [inner_stdBasis_left]
    _ ≤ ‖stdBasis i‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by rw [stdBasis_norm, one_mul]
    _ ≤ ang v ^ 2 := (norm_le_ang v).trans (by nlinarith [one_le_ang v])

private lemma c_test_one : CTest (fun _ => 1) := by
  refine ⟨measurable_const, ?_, ?_⟩
  · intro v
    rw [abs_one]
    nlinarith [one_le_ang v]
  · intro v w σ
    rfl

private lemma c_test_energy : CTest (fun v => ‖v‖ ^ 2) := by
  refine ⟨by fun_prop, ?_, norm_sq_vPost_add_wPost⟩
  intro v
  rw [abs_of_nonneg (sq_nonneg _), ang_sq]
  nlinarith [sq_nonneg ‖v‖]

private lemma c_test_coordinate (i : Fin 3) : CTest (fun v => v i) := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro v
    exact (c_coordinate_bound v i).trans (by nlinarith [sq_nonneg (ang v)])
  · intro v w σ
    have he := congrArg (fun z : Vec3 => z i) (vPost_add_wPost v w σ.1)
    simpa using he

private lemma c_momentum_coordinate {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : IsMild3DSol p h)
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

private lemma c_moments
    (hZ4 : ZhuGainLossZ4) {p : ℝ} (hp : 6 < p)
    {h : ℝ → CPhase → ℝ} (hh : IsMild3DSol p h)
    {t : ℝ} (ht : 0 ≤ t) {m θ : ℝ} {u : Vec3} :
    HasMoments3D (h t) m u θ ↔ HasMoments3D (h 0) m u θ := by
  have hmass : mass3D (h t) = mass3D (h 0) := by
    simpa only [mass3D, one_mul] using
      c_test_conservation hZ4 hp hh c_test_one t ht
  have henergy : energy3D (h t) = energy3D (h 0) :=
    c_test_conservation hZ4 hp hh c_test_energy t ht
  have hmom : momentum3D (h t) = momentum3D (h 0) := by
    ext i
    rw [c_momentum_coordinate hp hh t ht i,
      c_momentum_coordinate hp hh 0 le_rfl i]
    exact c_test_conservation hZ4 hp hh (c_test_coordinate i) t ht
  constructor
  · intro hd
    exact ⟨hd.hm0, hd.htemp, hmass.symm.trans hd.eq_mass,
      hmom.symm.trans hd.eq_momentum, henergy.symm.trans hd.eq_energy⟩
  · intro hd
    exact ⟨hd.hm0, hd.htemp, hmass.trans hd.eq_mass,
      hmom.trans hd.eq_momentum, henergy.trans hd.eq_energy⟩

private lemma c_moments_unique {g : CPhase → ℝ}
    {m m' θ θ' : ℝ} {u u' : Vec3}
    (h : HasMoments3D g m u θ) (h' : HasMoments3D g m' u' θ') :
    m' = m ∧ u' = u ∧ θ' = θ := by
  have hm : m' = m := h'.eq_mass.symm.trans h.eq_mass
  subst m'
  have hu : u' = u := by
    have he := h'.eq_momentum.symm.trans h.eq_momentum
    have hi := congrArg (fun v : Vec3 => m⁻¹ • v) he
    simpa only [inv_smul_smul₀ h.hm0.ne'] using hi
  subst u'
  have he := h'.eq_energy.symm.trans h.eq_energy
  have he' := mul_left_cancel₀ h.hm0.ne' he
  exact ⟨rfl, rfl, by linarith⟩

private lemma c_maxwellian_bound {p m θ : ℝ} (hp : 0 ≤ p)
    (hm : 0 < m) (hθ : 0 < θ) (u : Vec3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Vec3, ang v ^ p * |maxwellian m u θ v| ≤ B := by
  let D := m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hD : 0 < D := by unfold D; positivity
  let E := p * ‖u‖ + p ^ 2 * θ / 2
  refine ⟨D * Real.exp E, (mul_pos hD (Real.exp_pos _)).le, ?_⟩
  intro v
  have ha := ang_pos v
  have hav : ang v ≤ 1 + ‖v‖ := by
    nlinarith [ang_sq v, norm_nonneg v]
  have hv : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - u) u
  have hl : Real.log (ang v) ≤ ‖v - u‖ + ‖u‖ := by
    linarith [Real.log_le_sub_one_of_pos ha]
  have hs : p * ‖v - u‖ - p ^ 2 * θ / 2 ≤ ‖v - u‖ ^ 2 / (2 * θ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * θ)).mpr
    nlinarith [sq_nonneg (‖v - u‖ - p * θ)]
  have hex : Real.log (ang v) * p + -‖v - u‖ ^ 2 / (2 * θ) ≤ E := by
    unfold E
    rw [neg_div]
    nlinarith [mul_le_mul_of_nonneg_left hl hp]
  rw [abs_of_pos (maxwellian_pos hm hθ u v), Real.rpow_def_of_pos ha]
  change Real.exp (Real.log (ang v) * p) *
    (D * Real.exp (-‖v - u‖ ^ 2 / (2 * θ))) ≤ D * Real.exp E
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) hD.le

private lemma c_max_sup {p m θ : ℝ} (hp : 0 ≤ p)
    (hm : 0 < m) (hθ : 0 < θ) (u : Vec3) :
    ∃ B : ℝ, 0 ≤ B ∧
      weightedSupENN3D p (fun z => maxwellian m u θ z.2) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := c_maxwellian_bound hp hm hθ u
  exact ⟨B, hB, c_bound_of_ae (ae_of_all _ fun z => hb z.2)⟩

private lemma c_diff_finite {p m θ : ℝ} {u : Vec3} {g : CPhase → ℝ}
    (hp : 0 ≤ p) (hm : 0 < m) (hθ : 0 < θ)
    (hg : weightedSupENN3D p g ≠ ⊤) :
    weightedSupENN3D p (fun z => g z - maxwellian m u θ z.2) ≠ ⊤ := by
  obtain ⟨B, hB, hb⟩ := c_max_sup hp hm hθ u
  have h := c_sub_bound (c_norm_nonneg p g) hB (c_sup_le hg le_rfl) hb
  exact ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top)

private lemma c_planar_diff_finite {p m θ : ℝ} {u : Vec3}
    {f : ℝ → Torus1 × Vec3 → ℝ} {t : ℝ}
    (hp : 0 ≤ p) (hm : 0 < m) (hθ : 0 < θ)
    (hf : IsMildPlanarSol p f) (ht : 0 ≤ t) :
    weightedSupENN1D p (fun z => f t z - maxwellian m u θ z.2) ≠ ⊤ := by
  obtain ⟨A, hA, ha⟩ := hf.bounded_on_Icc t ht
  obtain ⟨B, hB, hb⟩ := c_maxwellian_bound hp hm hθ u
  have hbound : weightedSupENN1D p (fun z => f t z - maxwellian m u θ z.2) ≤
      ENNReal.ofReal (A + B) := by
    unfold weightedSupENN1D
    refine essSup_le_of_ae_le _ ?_
    have h := c_ae_sup
      (fun z : Torus1 × Vec3 => ENNReal.ofReal (ang z.2 ^ p * |f t z|)) volume
    filter_upwards [h] with z hz
    have hz' := (ENNReal.ofReal_le_ofReal_iff hA).mp
      (hz.trans (ha t ⟨ht, le_rfl⟩))
    apply ENNReal.ofReal_le_ofReal
    calc
      ang z.2 ^ p * |f t z - maxwellian m u θ z.2| ≤
          ang z.2 ^ p * (|f t z| + |maxwellian m u θ z.2|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (ang_pos _).le _)
      _ ≤ A + B := by rw [mul_add]; exact add_le_add hz' (hb z.2)
  exact ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)

private lemma c_exp_small {C rate ε : ℝ} (hC : 0 ≤ C)
    (hrate : 0 < rate) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, C * Real.exp (-rate * t) < ε := by
  let T := (C / ε + 1) / rate
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T, hT, ?_⟩
  intro t ht
  have hlt : C / ε + 1 ≤ t * rate := (div_le_iff₀ hrate).mp ht
  have he : C / ε < Real.exp (rate * t) := by
    nlinarith [Real.add_one_le_exp (rate * t)]
  have hc := (div_lt_iff₀ hε).mp he
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by nlinarith)

private lemma c_decay_tendsto {q m θ rate C a : ℝ} {u : Vec3}
    {h : ℝ → CPhase → ℝ}
    (hrate : 0 < rate) (hC : 0 ≤ C)
    (hd : ∀ t ≥ a,
      weightedNorm3D q (fun z => h t z - maxwellian m u θ z.2) ≤
        C * Real.exp (-rate * (t - a))) :
    Tendsto (fun t => weightedNorm3D q (fun z => h t z - maxwellian m u θ z.2))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, hT, ht⟩ := c_exp_small hC hrate hε
  filter_upwards [eventually_ge_atTop (a + T)] with t ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (c_norm_nonneg _ _)]
  exact (hd t (by linarith)).trans_lt (ht (t - a) (by linarith))

private def CRate (p m θ : ℝ) (u : Vec3) (rate : ℝ) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ g : CPhase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      weightedSupENN3D p (fun z => g z - maxwellian m u θ z.2) ≤ ENNReal.ofReal ρ →
      ∃ (k : ℝ → CPhase → ℝ) (m' : ℝ) (u' : Vec3) (θ' : ℝ),
        IsMild3DSol p k ∧ k 0 = g ∧ HasMoments3D g m' u' θ' ∧
          ∀ t ≥ 0, weightedNorm3D p (fun z => k t z - maxwellian m' u' θ' z.2) ≤
            C * Real.exp (-rate * t) *
              weightedNorm3D p (fun z => g z - maxwellian m' u' θ' z.2)

private lemma c_rates
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p : ℝ} (hp : 6 < p) :
    ∃ rate : ℝ → Vec3 → ℝ → ℝ,
      ∀ m u θ, 0 < m → 0 < θ → 0 < rate m u θ ∧ CRate p m θ u (rate m u θ) := by
  have hex : ∀ (m : ℝ) (u : Vec3) (θ : ℝ),
      ∃ l : ℝ, 0 < m → 0 < θ → 0 < l ∧ CRate p m θ u l := by
    intro m u θ
    by_cases h : 0 < m ∧ 0 < θ
    · obtain ⟨ρ, l, C, hρ, hl, hC, hnear⟩ :=
        prop_near hZ4 hZ5 hCIP hGLPS3 p m θ u hp h.1 h.2
      refine ⟨l, fun _ _ => ⟨hl, ρ, C, hρ, hC, ?_⟩⟩
      intro g hm hn hb
      obtain ⟨k, m', u', θ', hk, he, _, hmo, hd⟩ := hnear g hm hn hb
      exact ⟨k, m', u', θ', hk, he, hmo, hd⟩
    · exact ⟨1, fun hm hθ => False.elim (h ⟨hm, hθ⟩)⟩
  choose l hl using hex
  exact ⟨l, hl⟩

set_option maxHeartbeats 3000000 in
private lemma c_late_decay
    (hZ4 : ZhuGainLossZ4) {p m θ rate : ℝ} {u : Vec3}
    (hp : 6 < p) (hlam : 0 < rate) (hrate : CRate p m θ u rate)
    {h : ℝ → CPhase → ℝ} (hh : IsMild3DSol p h)
    (hmo : HasMoments3D (h 0) m u θ)
    (hlim : Tendsto
      (fun t => weightedNorm3D p (fun z => h t z - maxwellian m u θ z.2))
      atTop (nhds 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0,
      weightedNorm3D p (fun z => h t z - maxwellian m u θ z.2) ≤
        C * Real.exp (-rate * t) := by
  obtain ⟨ρ, D, hρ, hD, hnear⟩ := hrate
  obtain ⟨a, ha, hsmall⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hρ))).exists
  have hp0 : 0 ≤ p := by linarith
  have hfin := c_finite (c_global_on hh ha) (show a ∈ Icc (0 : ℝ) a from ⟨ha, le_rfl⟩)
  have hdf := c_diff_finite (u := u) hp0 hmo.hm0 hmo.htemp hfin
  obtain ⟨k, m', u', θ', hk, he, hmo', hd⟩ :=
    hnear (h a) (c_slice_meas hh.meas a) (hh.nonneg a ha)
      (c_sup_le hdf hsmall.le)
  have hma := (c_moments hZ4 hp hh ha).mpr hmo
  obtain ⟨hem, heu, heθ⟩ := c_moments_unique hma hmo'
  subst m' u' θ'
  have hj := c_join_global ha (c_global_on hh ha) hk he
  have heq := c_global_unique hZ4 hp hh hj (c_join_left ha).symm
  obtain ⟨A, hA, hAb⟩ := hh.bounded_on_Icc a ha
  obtain ⟨B, hB, hBb⟩ := c_max_sup hp0 hmo.hm0 hmo.htemp u
  let N := weightedNorm3D p (fun z => h a z - maxwellian m u θ z.2)
  have hN : 0 ≤ N := c_norm_nonneg _ _
  let F := A + B + D * N + 1
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F * Real.exp (rate * a), mul_pos hF (Real.exp_pos _), ?_⟩
  intro t ht
  have hfactor : F * Real.exp (rate * a) * Real.exp (-rate * t) =
      F * Real.exp (-rate * (t - a)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfactor]
  rcases le_total t a with hta | hat
  · have hbound := c_norm_le (add_nonneg hA hB)
      (c_sub_bound hA hB (hAb t ⟨ht, hta⟩) hBb)
    have hle : A + B ≤ F := by unfold F; nlinarith [mul_nonneg hD.le hN]
    have he1 : 1 ≤ Real.exp (-rate * (t - a)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr hlam.le) (sub_nonpos.mpr hta))
    exact hbound.trans (hle.trans (le_mul_of_one_le_right hF.le he1))
  · have heqt := heq t ht
    rw [c_join_right he hat] at heqt
    have hdiff : (fun z => h t z - maxwellian m u θ z.2) =ᵐ[volume]
        (fun z => k (t - a) z - maxwellian m u θ z.2) := by
      filter_upwards [heqt] with z hz
      rw [hz]
    have hnorm : weightedNorm3D p (fun z => h t z - maxwellian m u θ z.2) =
        weightedNorm3D p (fun z => k (t - a) z - maxwellian m u θ z.2) := by
      unfold weightedNorm3D
      rw [c_sup_congr hdiff]
    rw [hnorm]
    refine (hd (t - a) (sub_nonneg.mpr hat)).trans ?_
    have hle : D * N ≤ F := by unfold F; linarith
    calc
      D * Real.exp (-rate * (t - a)) * N =
          D * N * Real.exp (-rate * (t - a)) := by ring
      _ ≤ F * Real.exp (-rate * (t - a)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
private lemma c_join_asymptotic
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p q T mh θ rate D : ℝ} {uh : Vec3}
    (hp : 6 < p) (hq : 6 < q) (hqp : q < p)
    (hT : 0 < T) (hrate : 0 < rate) (hD : 0 < D)
    {g k : ℝ → CPhase → ℝ}
    (hg : IsMild3DSolOn p T g) (hk : IsMild3DSol q k)
    (hk0 : k 0 = g T)
    (hmo : HasMoments3D (g T) mh uh θ)
    (hkd : ∀ t ≥ 0,
      weightedNorm3D q (fun z => k t z - maxwellian mh uh θ z.2) ≤
        D * Real.exp (-rate * t) *
          weightedNorm3D q (fun z => g T z - maxwellian mh uh θ z.2)) :
    ∃ h : ℝ → CPhase → ℝ,
      IsMild3DSol p h ∧ h 0 = g 0 ∧ HasMoments3D (h 0) mh uh θ ∧
        Tendsto (fun t => weightedNorm3D p
          (fun z => h t z - maxwellian mh uh θ z.2)) atTop (nhds 0) := by
  let h := cJoin T g k
  have hhq : IsMild3DSol q h :=
    c_join_global hT.le (c_lower_sol hg hqp.le) hk hk0
  have he : h 0 = g 0 := c_join_left (h := g) (k := k) hT.le
  have hfin : weightedSupENN3D p (h 0) ≠ ⊤ := by
    rw [he]
    exact c_finite hg ⟨le_rfl, hT.le⟩
  have hh := c_persist hZ4 hp hq hqp hhq hfin
  have hmh : HasMoments3D (h 0) mh uh θ := by
    apply (c_moments hZ4 hp hh hT.le).mp
    have ht' : h T = g T := c_join_left (h := g) (k := k) le_rfl
    rw [ht']
    exact hmo
  let N := weightedNorm3D q (fun z => g T z - maxwellian mh uh θ z.2)
  have hN : 0 ≤ N := c_norm_nonneg _ _
  have hlimq : Tendsto
      (fun t => weightedNorm3D q (fun z => h t z - maxwellian mh uh θ z.2))
      atTop (nhds 0) := by
    apply c_decay_tendsto (a := T) hrate (mul_nonneg hD.le hN)
    intro t htt
    have ht' : h t = k (t - T) := c_join_right hk0 htt
    rw [ht']
    refine (hkd (t - T) (sub_nonneg.mpr htt)).trans ?_
    change D * Real.exp (-rate * (t - T)) * N ≤ D * N * Real.exp (-rate * (t - T))
    exact le_of_eq (by ring)
  exact ⟨h, hh, he, hmh,
    lem_upgrade hZ4 hZ5 hq hqp hmo.hm0 hmo.htemp h hh hlimq⟩

set_option maxHeartbeats 6000000 in
theorem thm_C_proved
    (hZ2 : ZhuCollisionBoundZ2) (hZ4 : ZhuGainLossZ4)
    (hZ5 : ZhuCarlemanZ5) (hZ6 : ZhuExpGrowthZ6)
    (hGLPS : GLPSPlanar) (hBD : BDGainCompactness)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    (p : ℝ) (hp : 6 < p) :
    ∃ (lamFn : ℝ → Vec3 → ℝ → ℝ),
      (∀ mh uh temph, 0 < mh → 0 < temph → 0 < lamFn mh uh temph) ∧
      ∀ (m0 : ℝ) (u : Vec3) (temp : ℝ) (f : ℝ → Torus1 × Vec3 → ℝ),
        0 < m0 → 0 < temp → IsMildPlanarSol p f → PlanarDatum p (f 0) m0 u temp →
      ∃ r : ℝ, 0 < r ∧
        ∀ (h0 : Torus3 × Vec3 → ℝ),
          Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
          weightedSupENN3D p (fun xv => h0 xv - liftPlanar (f 0) xv) < ENNReal.ofReal r →
          (∃ h : ℝ → Torus3 × Vec3 → ℝ,
            IsMild3DSol p h ∧ h 0 = h0 ∧
            (∀ h' : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSol p h' → h' 0 = h0 →
              ∀ t ≥ 0, h' t =ᵐ[volume] h t) ∧
            (∃ (mh : ℝ) (uh : Vec3) (temph : ℝ),
              HasMoments3D h0 mh uh temph ∧
              ∃ C : ℝ, 0 < C ∧
                ∀ t ≥ 0,
                  weightedNorm3D p (fun xv => h t xv - maxwellian mh uh temph xv.2) ≤
                    C * Real.exp (-lamFn mh uh temph * t))) := by
  obtain ⟨lamFn, hrate⟩ := c_rates hZ4 hZ5 hCIP hGLPS3 hp
  refine ⟨lamFn, fun m v θ hm hθ => (hrate m v θ hm hθ).1, ?_⟩
  intro m0 u temp f hm0 htemp hsol hdat
  let q := (6 + p) / 2
  have hq : 6 < q := by unfold q; linarith
  have hqp : q < p := by unfold q; linarith
  have hp0 : 0 ≤ p := by linarith
  let H := relEntropy1D (f 0) (maxwellian m0 u temp)
  have hH : 0 ≤ H := ((lem_H hZ4 hsol hdat).1 0 le_rfl).2.2.2
  obtain ⟨A, hA, hAb⟩ := thm_A_proved hZ2 hZ4 hZ5 hZ6 p m0 u temp H
    hp hm0 htemp hH
  let W := A * (1 + weightedNorm1D p (f 0))
  have hN : 0 ≤ weightedNorm1D p (f 0) := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := by unfold W; positivity
  have hw : ∀ t ≥ 0, weightedNorm1D p (f t) ≤ W :=
    hAb f hsol hdat le_rfl
  obtain ⟨ρ, rate, D, hρ, hratepos, hD, hnear⟩ :=
    prop_near hZ4 hZ5 hCIP hGLPS3 q m0 temp u hq hm0 htemp
  obtain ⟨l, hl, hdec⟩ :=
    thm_B_proved hZ2 hZ4 hZ5 hZ6 hGLPS hBD hCIP hGLPS3 p m0 u temp hp hm0 htemp
  obtain ⟨C, hC, hc⟩ := hdec f hsol hdat
  have hhalf : 0 < ρ / 2 := by positivity
  obtain ⟨T, hT, ht⟩ := c_exp_small hC.le hl hhalf
  have hplan : weightedNorm1D p (fun z => f T z - maxwellian m0 u temp z.2) ≤
      ρ / 2 := (hc T hT.le).trans (ht T le_rfl).le
  have hpf := c_planar_diff_finite (u := u) hp0 hm0 htemp hsol hT.le
  have hps : weightedSupENN1D p (fun z => f T z - maxwellian m0 u temp z.2) ≤
      ENNReal.ofReal (ρ / 2) := by
    calc
      weightedSupENN1D p (fun z => f T z - maxwellian m0 u temp z.2) =
          ENNReal.ofReal (weightedNorm1D p
            (fun z => f T z - maxwellian m0 u temp z.2)) :=
        (ENNReal.ofReal_toReal hpf).symm
      _ ≤ ENNReal.ofReal (ρ / 2) := ENNReal.ofReal_le_ofReal hplan
  have hpl : weightedSupENN3D q
      (fun z => liftPlanar (f T) z - maxwellian m0 u temp z.2) ≤
      ENNReal.ofReal (ρ / 2) :=
    c_lower_weight hqp.le hhalf.le (c_lift_bound hps)
  obtain ⟨r, hr, htrack⟩ :=
    c_track hZ4 hZ5 hp hq hqp hW hT hhalf hsol hw
  refine ⟨r, hr, ?_⟩
  intro h0 hm hn hd
  obtain ⟨g, hg, hg0, hgt⟩ := htrack h0 hm hn hd
  have hgt' : weightedSupENN3D q (fun z => g T z - maxwellian m0 u temp z.2) ≤
      ENNReal.ofReal ρ := by
    have h := c_triangle hhalf.le hhalf.le hgt hpl
    rw [add_halves] at h
    exact h
  obtain ⟨k, mh, uh, θ, hk, hk0, _, hmo, hkd⟩ :=
    hnear (g T) (c_slice_meas hg.meas T) (hg.nonneg T ⟨hT.le, le_rfl⟩) hgt'
  obtain ⟨h, hh, he0, hmh, hlimp⟩ :=
    c_join_asymptotic hZ4 hZ5 hp hq hqp hT hratepos hD hg hk hk0 hmo hkd
  have he : h 0 = h0 := he0.trans hg0
  obtain ⟨hlam, hspec⟩ := hrate mh uh θ hmo.hm0 hmo.htemp
  obtain ⟨C', hC', hdecay⟩ := c_late_decay hZ4 hp hlam hspec hh hmh hlimp
  refine ⟨h, hh, he, ?_, mh, uh, θ, ?_, C', hC', hdecay⟩
  · intro h' hh' he'
    exact c_global_unique hZ4 hp hh' hh (he'.trans he.symm)
  · rw [← he]
    exact hmh

end BoltzmannRelaxation
