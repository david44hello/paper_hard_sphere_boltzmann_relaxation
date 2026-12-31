-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.LocalAverage
public import BoltzmannRelaxation.Proofs.StretchFinite
import all BoltzmannRelaxation.Proofs.WeakTests
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology



set_option maxHeartbeats 1500000

private lemma avg_bound {g : ℝ → Torus3 × Vec3 → ℝ} {p W : ℝ}
    (hW : 0 ≤ W) (hm : Measurable (Function.uncurry g))
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, weightedSupENN3D p (g t) ≤ ENNReal.ofReal W) :
    ∀ᵐ x ∂txMeasure, ∀ᵐ v ∂volume, |g x.1 (x.2,v) * ang v ^ p| ≤ W := by
  have hs : ∀ᵐ z ∂stMeasure, |g z.1 z.2 * ang z.2.2 ^ p| ≤ W := by
    have hu := (hm.mul ((c_ang_meas.comp measurable_snd.snd).pow_const p))
    have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 | |g z.1 z.2 * ang z.2.2 ^ p| ≤ W} :=
      measurableSet_le (continuous_abs.measurable.comp hu) measurable_const
    rw [stMeasure,Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [c_ae_bound hW (hb t ht)] with z hz
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (ang_pos _) p),mul_comm]
    exact hz
  have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0:ℝ) 1))
    (volume : Measure Torus3) (volume : Measure Vec3)
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hs)

private lemma avg_dense {u : ℕ → ℝ × Torus3 → Vec3 → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (hm : ∀ n x, Measurable (u n x))
    (hb : ∀ n, ∀ᵐ x ∂txMeasure, ∀ᵐ v ∂volume, |u n x v| ≤ W)
    (ha : ∀ ψ : Vec3 → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |∫ v, u n x v * ψ v| ∂txMeasure) atTop (𝓝 0))
    {φ : Vec3 → ℝ} (hi : Integrable φ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |∫ v, u n x v * φ v| ∂txMeasure)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1,zero_lt_one,le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  have hδ : 0 < r/2/(W+1) := by positivity
  obtain ⟨ψ,hs,herr,hc,hψ⟩ := hi.exists_hasCompactSupport_integral_sub_le hδ
  have herr' : W * ∫ v, ‖φ v - ψ v‖ ≤ r/2 := by
    apply (mul_le_mul_of_nonneg_left herr hW).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < W+1)]
    nlinarith
  obtain ⟨N,hN⟩ := ENNReal.tendsto_atTop_zero.mp (ha ψ hc hs)
    _ (ENNReal.ofReal_pos.mpr (half_pos hr))
  refine ⟨N,fun n hn => le_trans ?_ he⟩
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal |∫ v, u n x v * ψ v| + ENNReal.ofReal (r/2)) ∂txMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hb n] with x hx
      have h := (weak_test_mul (hm n x) hx (hi.sub hψ)).2.trans herr'
      simp only [Pi.sub_apply,mul_sub, integral_sub (weak_test_mul (hm n x) hx hi).1
        (weak_test_mul (hm n x) hx hψ).1,Real.norm_eq_abs] at h
      rw [← ENNReal.ofReal_add (abs_nonneg _) (half_pos hr).le]
      exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h))
    _ ≤ ENNReal.ofReal (r/2) + ENNReal.ofReal (r/2) := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,txMeasure_univ,mul_one]
      exact add_le_add (hN n hn) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le,add_halves]

private lemma avg_square {u : ℕ → ℝ × Torus3 → Vec3 → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (hm : ∀ n x, Measurable (u n x))
    (hb : ∀ n, ∀ᵐ x ∂txMeasure, ∀ᵐ v ∂volume, |u n x v| ≤ W)
    {φ : Vec3 → ℝ} (hi : Integrable φ)
    (ha : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |∫ v, u n x v * φ v| ∂txMeasure)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((∫ v, u n x v * φ v)^2) ∂txMeasure)
      atTop (𝓝 0) := by
  let K := W * ∫ v, ‖φ v‖
  have hK : 0 ≤ K := mul_nonneg hW (integral_nonneg fun _ => norm_nonneg _)
  have h : Tendsto (fun n => ENNReal.ofReal K *
      ∫⁻ x, ENNReal.ofReal |∫ v, u n x v * φ v| ∂txMeasure) atTop (𝓝 (ENNReal.ofReal K * 0)) :=
    ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hb n] with x hx
  have hle := (weak_test_mul (hm n x) hx hi).2
  rw [Real.norm_eq_abs] at hle
  rw [← ENNReal.ofReal_mul hK,← sq_abs,sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (abs_nonneg _))



/-- The strong velocity averaging in Section 8. The a.e. weighted
bound lets the tests grow linearly and upgrades convergence to L². -/
theorem AverageZero.square {p W : ℝ} {g : ℕ → ℝ → Torus3 × Vec3 → ℝ}
    (ha : AverageZero g) (hp : 6 < p) (hW : 0 ≤ W)
    (hm : ∀ n, Measurable (Function.uncurry (g n)))
    (hb : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, weightedSupENN3D p (g n t) ≤ ENNReal.ofReal W)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ v, |φ v| ≤ C * ang v) :
    Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal
      ((∫ v, g n x.1 (x.2,v) * φ v)^2) ∂txMeasure) atTop (𝓝 0) := by
  let u := fun n (x : ℝ × Torus3) (v : Vec3) => g n x.1 (x.2,v) * ang v ^ p
  have hum (n x) : Measurable (u n x) :=
    ((hm n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      (c_ang_meas.pow_const p)
  have hub := fun n => avg_bound hW (hm n) (hb n)
  have hua (ψ : Vec3 → ℝ) (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
      Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |∫ v, u n x v * ψ v| ∂txMeasure) atTop (𝓝 0) := by
    have hang : Continuous ang := by unfold ang angR; fun_prop
    have hcont : Continuous (fun v => ang v ^ p * ψ v) :=
      (hang.rpow_const (fun v => Or.inl (ang_pos v).ne')).mul hc
    simpa only [u,mul_assoc] using ha _ hcont (HasCompactSupport.mul_left hs)
  let w := fun v => ang v ^ (-p) * φ v
  have hi : Integrable w := by
    have hj : Integrable (fun v : Vec3 => ang v ^ (1 - p)) := by
      rw [show 1 - p = -(p-1) by ring]
      exact integrable_ang_rpow_neg (by linarith)
    refine (hj.const_mul C).mono' ((c_ang_meas.pow_const _).mul hφ.measurable).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (ang_pos _) _)]
    calc
      _ ≤ ang v ^ (-p) * (C * ang v) :=
        mul_le_mul_of_nonneg_left (hbound v) (Real.rpow_pos_of_pos (ang_pos _) _).le
      _ = C * ang v ^ (1 - p) := by
        rw [sub_eq_add_neg,Real.rpow_add (ang_pos _),Real.rpow_one]
        ring
  have iden (n x v) : u n x v * w v = g n x.1 (x.2,v) * φ v := by
    unfold u w
    rw [Real.rpow_neg (ang_pos v).le, mul_assoc, ← mul_assoc (ang v ^ p),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (ang_pos v) p).ne',one_mul]
  simpa only [iden] using avg_square hW hum hub hi (avg_dense hW hum hub hua hi)

/-- Damped free transport in Section 8. Time is normalized by the interval length T. -/
theorem perturbation_average_sq (hZ4 : ZhuGainLossZ4) (hGLPS : GLPSLocalBounded)
    {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hA : 0 ≤ A) (hf : IsMild3DSolOn p T f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    ∀ {φ : Vec3 → ℝ}, Continuous φ → ∀ {C : ℝ}, 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
    Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal
      ((∫ v, perturbation f (h n) (T*x.1) (x.2,v) * φ v)^2) ∂txMeasure) atTop (𝓝 0) := by
  intro φ hφ C hC hd
  have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (T*z.1,z.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have ht (t) (h : t ∈ Ioo (0:ℝ) 1) : T*t ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg hT.le h.1.le,mul_le_of_le_one_right hT.le h.2.le⟩
  exact (perturbation_average hZ4 hGLPS hp hT hA hf hm hn hb hc hw).square hp (add_nonneg hA hA)
    (fun n => (meas_perturbation hf.meas (hm n)).comp hmap)
    (fun n t h => perturbation_bound hf (ht t h) hA (hb n) (hc 0 ⟨le_rfl,hT.le⟩)) hφ hC hd

/-- The same estimate with converging transverse transport speeds. -/
theorem varying_average_sq (hZ4 : ZhuGainLossZ4) (hGLPS : GLPSLocalBoundedDiagonal)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (a n).factor ≤ 2)
    {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hA : 0 ≤ A) (hf : ∀ s : Stretch, @v_IsMild3DSolOn s p T f)
    (hpar : ParallelProfile f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    ∀ {φ : Vec3 → ℝ}, Continuous φ → ∀ {C : ℝ}, 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
    Tendsto (fun n => ∫⁻ x : ℝ × Torus3, ENNReal.ofReal
      ((∫ v, @v_perturbation (a n) f (h n) (T*x.1) (x.2,v) * φ v)^2) ∂txMeasure) atTop (𝓝 0) := by
  intro φ hφ C hC hd
  have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (T*z.1,z.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have ht (t) (h : t ∈ Ioo (0:ℝ) 1) : T*t ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg hT.le h.1.le,mul_le_of_le_one_right hT.le h.2.le⟩
  exact (v_perturbation_average (a := a) (b := b) hZ4 hGLPS ha ha2 hp hT hA hf hpar hm hn hb hc hw).square hp (add_nonneg hA hA)
    (fun n => (v_meas_perturbation (speed := a n) (hf b).meas (hm n)).comp hmap)
    (fun n t h => v_perturbation_bound (speed := a n) (hf (a n)) (ht t h) hA (hb n)
      (hc 0 ⟨le_rfl,hT.le⟩)) hφ hC hd

end BoltzmannRelaxation.PartII
