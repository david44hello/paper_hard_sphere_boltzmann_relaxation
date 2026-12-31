-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchWeak
public import BoltzmannRelaxation.Proofs.StretchReach
public import BoltzmannRelaxation.Proofs.DiagonalAverage
import all BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.ApproxFinite
import all BoltzmannRelaxation.Proofs.FixedFinite
import all BoltzmannRelaxation.Proofs.LocalAverage

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


set_option maxHeartbeats 2000000

lemma v_velocity_averaging (hGLPS : GLPSLocalBoundedDiagonal)
    {a : ℕ → Stretch} (ha2 : ∀ n, (a n).factor ≤ 2)
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (g : ℕ → ℝ → Torus3 × Vec3 → ℝ) (S : ℕ → ℝ × Torus3 × Vec3 → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (g n))) (hs : ∀ n, Measurable (S n))
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂volume, |g n t z| ≤ B ∧ |S n (t,z)| ≤ B)
    (he : ∀ n, ∀ᵐ z ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => S n (s,@v_shift3D (a n) s z)) volume 0 t ∧
      g n t (@v_shift3D (a n) t z) = g n 0 z + ∫ s in (0 : ℝ)..t, S n (s,@v_shift3D (a n) s z))
    (hw : ∀ t ∈ Icc (0:ℝ) T, ∀ ψ : Torus3 × Vec3 → ℝ, Integrable ψ →
      Tendsto (fun n => ∫ z, g n t z * ψ z) atTop (𝓝 0)) :
    AverageZero (fun n t => g n (T*t)) := by
  let u := fun n t => g n (T*t)
  have hum (n) : Measurable (Function.uncurry (u n)) :=
    (hm n).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have ht (t) (ht : t ∈ Ioo (0:ℝ) 1) : T*t ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩
  have hub (n) (t) (h : t ∈ Ioo (0:ℝ) 1) : ∀ᵐ z ∂volume, |u n t z| ≤ B :=
    (hb n _ (ht t h)).mono fun _ hz => hz.1
  have hweak := weak_time (g := u) hB hum hub (fun t h => hw _ (ht t h))
  have hloc := hGLPS (fun n => @multiplier (a n)) (fun n => stretch_in_range (ha2 n)) T B hT hB g S hm hs hb he hweak
  intro φ hφ hφs
  let a := fun n (tx : ℝ × Torus3) => ∫ v, u n tx.1 (tx.2,v) * φ v
  have ha (n) : Measurable (a n) := by
    have hmap : Measurable (fun z : (ℝ × Torus3) × Vec3 => (z.1.1,z.1.2,z.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact (((hum n).comp hmap).mul
      (hφ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
  have hi : Integrable (fun v => B * ‖φ v‖) volume :=
    (hφ.integrable_of_hasCompactSupport hφs).norm.const_mul B
  apply averaging_ends (a := a)
    (B := ∫ v, B * ‖φ v‖) (integral_nonneg fun _ => mul_nonneg hB (norm_nonneg _)) ha
  · intro n
    have hset := measurableSet_le (ha n).norm (measurable_const
      (a := ∫ v, B * ‖φ v‖))
    simp only [← Real.norm_eq_abs]
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
    filter_upwards [Measure.ae_ae_of_ae_prod (hub n t h)] with x hx
    apply norm_integral_le_of_norm_le hi
    filter_upwards [hx] with v hv
    rw [norm_mul, Real.norm_eq_abs (u n t (x,v))]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · exact fun χ => hloc φ χ hφ hφs

lemma v_perturbation_average (hZ4 : ZhuGainLossZ4) (hGLPS : GLPSLocalBoundedDiagonal)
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
    AverageZero (fun n t => @v_perturbation (a n) f (h n) (T*t)) := by
  let g := fun n => @v_perturbation (a n) f (h n)
  let S := fun n (z : ℝ × Torus3 × Vec3) => -(nuAt f z * g n z.1 z.2)
  have hgm (n) : Measurable (Function.uncurry (g n)) := v_meas_perturbation (speed := a n) (hf b).meas (hm n)
  have hs (n) : Measurable (S n) := ((meas_nuAt (hf b).meas).mul (hgm n)).neg
  obtain ⟨K,hK,hbound⟩ := collision_bounds hZ4 hp hA
  have hf0 := hc 0 ⟨le_rfl,hT.le⟩
  refine v_velocity_averaging (a := a) hGLPS ha2 hT (B := A+A+K*(A+A)) (by positivity)
    g S hgm hs ?_ ?_ (variable_perturbation_weak (a := a) (b := b) ha hf hpar hp hm hA hb hf0 hw)
  · intro n t ht
    have hg := c_ae_bound (add_nonneg hA hA) (v_perturbation_bound (speed := a n) (hf (a n)) ht hA (hb n) hf0)
    filter_upwards [hg,hbound f t (hf b).meas ((hf b).nonneg t ht) (hc t ht)] with z hz hu
    have hv : ang z.2 ≤ ang z.2 ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang z.2) (show 1 ≤ p by linarith)
    have hg' : ang z.2 * |g n t z| ≤ A+A :=
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans hz
    constructor
    · exact ((le_mul_of_one_le_left (abs_nonneg _) (one_le_ang _)).trans hg').trans
        (le_add_of_nonneg_right (by positivity))
    · change |-(nuAt f (t,z) * g n t z)| ≤ _
      rw [abs_neg,abs_mul,abs_of_nonneg hu.1]
      apply (mul_le_mul_of_nonneg_right hu.2.1 (abs_nonneg _)).trans
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hg' hK).trans (le_add_of_nonneg_left (by positivity))
  · intro n
    filter_upwards [v_comparison_paths (speed := a n) hZ4 hp hT.le (hf (a n)) (hn n)] with z hz
    exact fun t ht => ⟨(hz t ht).2.1,(hz t ht).2.2.1⟩

theorem v_finite_of_approx {a : ℕ → Stretch} (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p T A B : ℝ} (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (k : ℕ → ℝ → Torus3 × Vec3 → ℝ) (N : ℕ → ℝ × Torus3 × Vec3 → ℝ)
    (f : ℝ → Torus3 × Vec3 → ℝ)
    (hf : Measurable (Function.uncurry f))
    (hf' : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hk : ∀ n, @v_ApproxOn (a n) p T B (k n) (N n))
    (hb : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k n t) ≤ ENNReal.ofReal A)
    (hw : ∀ t ∈ Icc (0:ℝ) T, WeakTo (fun n => k n t) (f t))
    (he : Tendsto (fun n => defectMass T (N n)) atTop (𝓝 0)) :
    ∃ (P : ℝ) (h : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, @v_IsMild3DSolOn (a n) p T (h n) ∧ h n 0 = k n 0 ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => h n t) (f t) := by
  classical
  obtain ⟨P,R,δ,hP,hR,hδ,hreach⟩ := v_reach_approximation (speed := unitStretch) hZ4 hZ5 hp hT hA hB
  have hP' : 0 < P := zero_lt_one.trans_le (hA.trans hP)
  have hev : ∀ᶠ n in atTop, defectMass T (N n) ≤ ENNReal.ofReal δ :=
    he.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have hall : ∀ n, ∃ h : ℝ → Torus3 × Vec3 → ℝ,
      Measurable (Function.uncurry h) ∧
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
      (defectMass T (N n) ≤ ENNReal.ofReal δ →
        @v_IsMild3DSolOn (a n) p T h ∧ h 0 = k n 0 ∧
        ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k n t z|) ≤
          R * (defectMass T (N n)).toReal) := by
    intro n
    letI : Stretch := a n
    by_cases hd : defectMass T (N n) ≤ ENNReal.ofReal δ
    · obtain ⟨h,hh,h0,hs,hi⟩ := @hreach (a n) _ _ (hk n) (hb n) hd
      exact ⟨h,hh.meas,hs,fun _ => ⟨hh,h0,hi⟩⟩
    · exact ⟨k n,(hk n).meas,fun t ht => (hb n t ht).trans (ENNReal.ofReal_le_ofReal hP),
        fun h => (hd h).elim⟩
  choose h hm hsup heq using hall
  refine ⟨P,h,hP',?_,?_⟩
  · filter_upwards [hev] with n hn
    exact ⟨(heq n hn).1,(heq n hn).2.1,hsup n⟩
  intro t ht
  apply remainder_weak hp (fun n => c_slice_meas (hm n) t)
    (fun n => by letI := a n; exact c_slice_meas (hk n).meas t) (c_slice_meas hf t) hP'.le
    (fun n => hsup n t ht)
    (fun n => (hb n t ht).trans (ENNReal.ofReal_le_ofReal hP))
    ((hf' t ht).trans (ENNReal.ofReal_le_ofReal hP)) _ (hw t ht)
  have hlim : Tendsto (fun n => R * (defectMass T (N n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp he).const_mul R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (hev.mono fun n hn => (heq n hn).2.2 t ht)

lemma v_weak_comparison (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBoundedDiagonal)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (a n).factor ≤ 2)
    {p T A : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hf : ∀ s : Stretch, @v_IsMild3DSolOn s p T f)
    (hpar : ParallelProfile f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal A)
    (hc : ∀ t ∈ Icc (0:ℝ) T, weightedSupENN3D p (f t) ≤ ENNReal.ofReal A)
    (hw : WeakTo h (f 0)) :
    let k := fun n => @v_comparison (a n) f (h n)
    let N := fun n => residual (k n) f
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, @v_ApproxOn (a n) p T B (k n) (N n)) ∧
      (∀ t ∈ Icc (0:ℝ) T, WeakTo (fun n => k n t) (f t)) ∧
      Tendsto (fun n => defectMass T (N n)) atTop (𝓝 0) := by
  intro k N
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hW := add_nonneg hA' (add_nonneg hA' hA')
  have hkb (n) (t) (ht : t ∈ Icc (0:ℝ) T) := v_comparison_bound (speed := a n) (hf (a n)) ht hA' (hb n) hc
  have hfb (t) (ht : t ∈ Icc (0:ℝ) T) :=
    (hc t ht).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (add_nonneg hA' hA')))
  have hkm (n) : Measurable (Function.uncurry (k n)) := v_meas_comparison (speed := a n) (hf b).meas (hm n)
  have hkn (n) (t) (z) : 0 ≤ k n t z := le_max_left _ _
  obtain ⟨B,hB,hnb⟩ := residual_bound hZ4 hp hW
  have hd (n) := v_comparison_difference (speed := a n) hZ4 hp hT.le (hf (a n)) (hn n)
  refine ⟨B,hB,?_,?_,?_⟩
  · intro n
    letI : Stretch := a n
    refine ⟨hkm n,fun t _ => hkn n t,meas_residual (hkm n) (hf (a n)).meas,?_,?_⟩
    · exact fun t ht => hnb (k n) f t (hkm n) (hf (a n)).meas (hkn n t) ((hf (a n)).nonneg t ht)
        (hkb n t ht) (hfb t ht)
    · filter_upwards [v_comparison_paths (speed := a n) hZ4 hp hT.le (hf (a n)) (hn n)] with z hz
      exact fun t ht => (hz t ht).2.2.2
  · intro t ht φ hφ hs
    have hi : Integrable φ volume := by
      letI : IsProbabilityMeasure (volume : Measure Torus3) := ⟨c_torus_volume⟩
      exact hφ.integrable_of_hasCompactSupport hs
    have hw' := variable_perturbation_weak (a := a) (b := b) ha hf hpar hp hm hA' hb (hc 0 ⟨le_rfl,hT.le⟩) hw t ht φ hi
    refine hw'.congr' ?_
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [hd n t ht] with z hz
    exact congrArg (fun y => y * φ z) hz
  · apply residual_vanishes hZ4 hZ5 hBD hp hT hW k f hkm (hf b).meas
      (fun n t _ => hkn n t) (hf b).nonneg hkb hfb
    have ha := v_perturbation_average (a := a) (b := b) hZ4 hGLPS ha ha2 hp hT hA' hf hpar hm hn hb hc hw
    have hmap : Measurable (fun z : ℝ × Torus3 × Vec3 => (T*z.1,z.2)) :=
      (measurable_const.mul measurable_fst).prodMk measurable_snd
    refine AverageZero.congr (g := fun n t z => k n (T*t) z - f (T*t) z) ha
      (fun n => (v_meas_perturbation (speed := a n) (hf b).meas (hm n)).comp hmap)
      (fun n => ((hkm n).sub (hf b).meas).comp hmap) ?_
    intro n t ht
    exact hd n _ ⟨mul_nonneg hT.le ht.1.le,mul_le_of_le_one_right hT.le ht.2.le⟩

theorem v_finite_parallel (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBoundedDiagonal)
    {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun n => (a n).factor) atTop (𝓝 b.factor))
    (ha2 : ∀ n, (a n).factor ≤ 2)
    {p T M : ℝ} {f : ℝ → Torus3 × Vec3 → ℝ} {h : ℕ → Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hT : 0 < T) (hf : ∀ s : Stretch, @v_IsMild3DSolOn s p T f)
    (hpar : ParallelProfile f)
    (hm : ∀ n, Measurable (h n)) (hn : ∀ n z, 0 ≤ h n z)
    (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h (f 0)) :
    ∃ (P : ℝ) (u : ℕ → ℝ → Torus3 × Vec3 → ℝ), 0 < P ∧
      (∀ᶠ n in atTop, @v_IsMild3DSolOn (a n) p T (u n) ∧ u n 0 = h n ∧
        ∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (u n t) ≤ ENNReal.ofReal P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, WeakTo (fun n => u n t) (f t) := by
  obtain ⟨C,hC,hc⟩ := (hf b).bounded
  let A := max 1 (max M C)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' := zero_le_one.trans hA
  have hb' (n) := (hb n).trans (ENNReal.ofReal_le_ofReal
    (show M ≤ A from (le_max_left _ _).trans (le_max_right _ _)))
  have hc' (t) (ht : t ∈ Icc (0:ℝ) T) := (hc t ht).trans (ENNReal.ofReal_le_ofReal
    (show C ≤ A from (le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨B,hB,ha,hw',he⟩ := v_weak_comparison (a := a) (b := b) hZ4 hZ5 hBD hGLPS ha ha2 hp hT hA hf hpar hm hn hb' hc' hw
  have hW : 1 ≤ A + (A+A) := hA.trans (le_add_of_nonneg_right (add_nonneg hA' hA'))
  obtain ⟨P,u,hP,hu,hlim⟩ := v_finite_of_approx (a := a) hZ4 hZ5 hp hT hW hB
    (fun n => @v_comparison (a n) f (h n)) (fun n => residual (@v_comparison (a n) f (h n)) f) f (hf b).meas
    (fun t ht => (hc' t ht).trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (add_nonneg hA' hA')))) ha
    (fun n t ht => v_comparison_bound (speed := a n) (hf (a n)) ht hA' (hb' n) hc') hw' he
  refine ⟨P,u,hP,?_,hlim⟩
  filter_upwards [hu] with n hnu
  exact ⟨hnu.1,hnu.2.1.trans (v_comparison_initial (speed := a n) f (hn n)),hnu.2.2⟩

end BoltzmannRelaxation.PartII
