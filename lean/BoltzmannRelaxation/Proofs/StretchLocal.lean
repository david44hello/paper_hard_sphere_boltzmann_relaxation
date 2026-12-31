-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


variable [speed : Stretch]

set_option maxHeartbeats 1700000

private lemma v_c_characteristic_step
    {p η C T : ℝ} (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h : ℝ → CPhase → ℝ} (hT : 0 ≤ T) (hh : v_IsMild3DSolOn p T h) :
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
    fun s hs => c_sup_le (v_c_finite hh (hsub hs)) (hMb s hs)
  have haT : a ∈ Icc (0 : ℝ) T := ⟨ha, hab.trans hb⟩
  have htT := hsub ht
  have hstart := c_ae_bound (c_norm_nonneg p (h a))
    (c_sup_le (v_c_finite hh haT) le_rfl)
  have hgood := hh.mild_eq.and
    (((v_c_shift_mp a).quasiMeasurePreserving.ae hstart).and
      (v_c_good_lines hh.meas hMb'))
  filter_upwards [(v_c_shift_mp (-t)).quasiMeasurePreserving.ae hgood] with z hz
  let w := v_shift3D (-t) z
  let W := ang w.2 ^ p
  let F := fun s => Q (fun u => h s ((v_shift3D s w).1, u)) w.2
  have hw : ∀ r ∈ Icc (0 : ℝ) T,
      IntervalIntegrable F volume 0 r ∧
      h r (v_shift3D r w) = h 0 w + ∫ s in (0 : ℝ)..r, F s := hz.1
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
  have hye : ∀ r ∈ Icc (0 : ℝ) T, y r = W * h r (v_shift3D r w) := by
    intro r hr
    have hdr : d r = r := by
      unfold d
      rw [min_eq_left hr.2, max_eq_right hr.1]
    unfold y
    rw [hdr, (hw r hr).2]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · rw [hye a haT]
    have hstart' : W * |h a (v_shift3D a w)| ≤ weightedNorm3D p (h a) := hz.2.1
    rwa [abs_of_nonneg (hh.nonneg a haT _)] at hstart'
  · have he : v_shift3D t w = z := by
      unfold w
      rw [v_c_shift_add, neg_add_cancel, v_c_shift_zero]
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
      weightedSupENNVel p (fun v => h s ((v_shift3D s w).1, v)) ≤ ENNReal.ofReal M ∧
      cMoment h s (v_shift3D s w).1 ≤ fluxNorm3D (h s) := hz.2.2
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

private lemma v_c_growth
    {p η C T : ℝ} (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h : ℝ → CPhase → ℝ} (hT : 0 ≤ T) (hh : v_IsMild3DSolOn p T h) :
    ∀ t ∈ Icc (0 : ℝ) T,
      weightedNorm3D p (h t) ≤
        η⁻¹ * weightedNorm3D p (h 0) *
          Real.exp (η⁻¹ * C * cFluxInt h t) := by
  obtain ⟨δ, hδ, hstep⟩ := v_c_characteristic_step hp hη hη' hC hgain hT hh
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

private lemma v_c_lines_equal {T : ℝ} (hT : 0 < T) {f g : CFamily}
    (hf : ∀ᵐ z : CPhase ∂volume,
      ContinuousOn (fun t => f t (v_shift3D t z)) (Icc 0 T))
    (hg : ∀ᵐ z : CPhase ∂volume,
      ContinuousOn (fun t => g t (v_shift3D t z)) (Icc 0 T))
    (he : ∀ t ∈ Icc (0 : ℝ) T, f t =ᵐ[volume] g t) :
    ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      f t (v_shift3D t z) = g t (v_shift3D t z) := by
  let I := Icc (0 : ℝ) T
  letI : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  let s := TopologicalSpace.denseSeq I
  have hs : DenseRange s := TopologicalSpace.denseRange_denseSeq I
  have hall : ∀ᵐ z : CPhase ∂volume, ∀ n : ℕ,
      f (s n).1 (v_shift3D (s n).1 z) = g (s n).1 (v_shift3D (s n).1 z) :=
    ae_all_iff.mpr fun n =>
      (v_c_shift_mp (s n).1).quasiMeasurePreserving.ae (he _ (s n).2)
  filter_upwards [hf, hg, hall] with z hz hz' ha
  let S := {r : I | f r.1 (v_shift3D r.1 z) = g r.1 (v_shift3D r.1 z)}
  have hc : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp hz)
      (continuousOn_iff_continuous_restrict.mp hz')
  have hsub : range s ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact ha n
  intro t ht
  exact closure_minimal hsub hc (hs ⟨t, ht⟩)

private structure v_CDampedStep (p T B : ℝ) (h0 : CPhase → ℝ)
    (op : CFamily → CFamily → CFamily) (A : CFamily → CFamily → ℝ → ℝ) : Prop where
  maps : ∀ f g, CBox p T B f → CBox p T B g → CBox p T B (op f g)
  mono : ∀ f g f' g', CBox p T B f → CBox p T B g →
    CBox p T B f' → CBox p T B g' →
    CBelow T f f' → CBelow T g' g → CBelow T (op f g) (op f' g')
  initial : ∀ f, CBox p T B f → op f f 0 = h0
  cont : ∀ f, CBox p T B f → ∀ᵐ z : CPhase ∂volume,
    ContinuousOn (fun t => op f f t (v_shift3D t z)) (Icc 0 T)
  solve : ∀ f, CBox p T B f →
    (∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      op f f t (v_shift3D t z) = f t (v_shift3D t z)) → v_IsMild3DSolOn p T f
  bounded : ∃ U : ℝ, 0 ≤ U ∧ ∀ f g, CBox p T B f → CBox p T B g →
    CBelow T f g → ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ A f g t ∧ cGap f g t + A f g t ≤ U
  estimate : ∀ f g, CBox p T B f → CBox p T B g → CBelow T f g →
    IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      cGap (op f g) (op g f) t + A (op f g) (op g f) t ≤
        A f g t + (∫ s in Icc (0 : ℝ) T, cGap f g s) / (2 * T)

private lemma v_c_damped_fixed_point {p T B : ℝ} (hp : 6 < p)
    (hT : 0 < T) (hB : 0 ≤ B) {h0 : CPhase → ℝ}
    {op : CFamily → CFamily → CFamily} {A : CFamily → CFamily → ℝ → ℝ}
    (ho : v_CDampedStep p T B h0 op A) :
    ∃ h : CFamily, v_IsMild3DSolOn p T h ∧ h 0 = h0 ∧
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
  have hsol := ho.solve g hg (v_c_lines_equal hT (ho.cont g hg) (ho.cont f hf) he)
  exact ⟨g, hsol, ho.initial f hf, fun t h => c_norm_le hB (c_box_sup hg h)⟩

private lemma v_c_reset_initial {p T B : ℝ} {h : CFamily} {h0 : CPhase → ℝ}
    (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    (hh : v_IsMild3DSolOn p T h) (he : h 0 =ᵐ[volume] h0)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, weightedNorm3D p (h t) ≤ B) :
    ∃ g : CFamily, v_IsMild3DSolOn p T g ∧ g 0 = h0 ∧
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
    let F := fun s => Q (fun w => h s ((v_shift3D s z).1, w)) z.2
    let G := fun s => Q (fun w => g s ((v_shift3D s z).1, w)) z.2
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
      simp [v_c_shift_zero]
    · have hgt : g t = h t := by simp [g, htz]
      rw [hgt, hg0, ← hez, (hz t ht).2,
        intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact congrArg (fun r => h 0 z + r) (integral_congr_ae heq)
  · intro t ht
    unfold weightedNorm3D
    rw [hsup]
    exact hb t ht

private noncomputable def v_cdLine (H : CFamily) (z : CPhase) (s : ℝ) : ℝ :=
  H s (v_shift3D s z)

private noncomputable def v_cdRaw (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) (z : CPhase) (t : ℝ) : ℝ :=
  cdPath (cdRate p B z.2) (h0 z) (v_cdLine (cdS p B f g) z) t

private noncomputable def v_cdOp (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) : CFamily :=
  fun t z => min (cdCap p B z.2) (v_cdRaw p B h0 f g (v_shift3D (-t) z) t)

private lemma v_cd_op_line (p B : ℝ) (h0 : CPhase → ℝ)
    (f g : CFamily) (z : CPhase) (t : ℝ) :
    v_cdOp p B h0 f g t (v_shift3D t z) =
      min (cdCap p B z.2) (v_cdRaw p B h0 f g z t) := by
  unfold v_cdOp
  rw [v_c_shift_add, add_neg_cancel, v_c_shift_zero]
  rfl

private lemma v_cd_line_meas {H : CFamily} (hm : Measurable (Function.uncurry H))
    (z : CPhase) : Measurable (v_cdLine H z) :=
  hm.comp (measurable_id.prodMk
    (v_c_shift_cont.measurable.comp (measurable_id.prodMk measurable_const)))

private lemma v_cd_op_meas {p B T : ℝ} {h0 : CPhase → ℝ} (hm : Measurable h0)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g) :
    Measurable (Function.uncurry (v_cdOp p B h0 f g)) := by
  let H := cdS p B f g
  have hH : Measurable (Function.uncurry H) := cd_S_meas hf hg
  let w := fun q : ℝ × CPhase => v_shift3D (-q.1) q.2
  have hw : Measurable w :=
    v_c_shift_cont.measurable.comp (measurable_fst.neg.prodMk measurable_snd)
  let r := fun q : ℝ × CPhase => cdRate p B (w q).2
  have hr : Measurable r := by
    unfold r cdRate ang angR
    fun_prop
  let K := fun q : (ℝ × CPhase) × ℝ =>
    Real.exp (r q.1 * q.2) * H q.2 (v_shift3D q.2 (w q.1))
  have hK : Measurable K := by
    have hval : Measurable (fun q : (ℝ × CPhase) × ℝ =>
        H q.2 (v_shift3D q.2 (w q.1))) :=
      hH.comp (measurable_snd.prodMk (v_c_shift_cont.measurable.comp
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

private lemma v_cd_line_data {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (z : CPhase) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let F := v_cdLine (cdS p B f g) z
    (∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s) ∧
    IntegrableOn F (Icc (0 : ℝ) t) volume ∧
    IntegrableOn (fun s => Real.exp (cdRate p B z.2 * s) * F s)
      (Icc (0 : ℝ) t) volume := by
  let F := v_cdLine (cdS p B f g) z
  let M := ((4 + C) * cdJ p B * ang z.2) * cdCap p B z.2
  have hm : Measurable F := v_cd_line_meas (cd_S_meas hf hg) z
  have hb : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ F s ∧ F s ≤ M := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    exact cd_source_bound hp hB hη hη' hC hgain
      (cd_profile hf hs' (v_shift3D s z).1) (cd_profile hg hs' (v_shift3D s z).1) z.2
  refine ⟨fun s hs => (hb s hs).1, cd_time_int hm hb, ?_⟩
  apply cd_time_int (M := Real.exp (cdRate p B z.2 * t) * M)
    (((measurable_const.mul measurable_id).exp).mul hm)
  intro s hs
  exact ⟨mul_nonneg (Real.exp_pos _).le (hb s hs).1,
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2
      (cd_rn hB p z.2))) (hb s hs).2 (hb s hs).1 (Real.exp_pos _).le⟩

private lemma v_cd_maps {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g) :
    CBox p T B (v_cdOp p B h0 f g) := by
  refine ⟨v_cd_op_meas hm hf hg, ?_⟩
  intro t ht z
  have hd := v_cd_line_data hp hB hη hη' hC hgain hf hg (v_shift3D (-t) z) ht
  refine ⟨le_min (cd_cap_profile (p := p) hB |>.2 z.2).1
    (cd_path_nonneg (hn _) hd.1), ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (Real.rpow_nonneg (ang_pos z.2).le p)).trans (cd_cap_eq p B z.2).le

private lemma v_cd_mono {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (h0 : CPhase → ℝ) {f g f' g' : CFamily}
    (hf : CBox p T B f) (hg : CBox p T B g)
    (hf' : CBox p T B f') (hg' : CBox p T B g')
    (hff : CBelow T f f') (hgg : CBelow T g' g) :
    CBelow T (v_cdOp p B h0 f g) (v_cdOp p B h0 f' g') := by
  intro t ht z
  let w := v_shift3D (-t) z
  have hi := (v_cd_line_data hp hB hη hη' hC hgain hf hg w ht).2.2
  have hj := (v_cd_line_data hp hB hη hη' hC hgain hf' hg' w ht).2.2
  apply min_le_min le_rfl
  apply cd_path_mono hi hj
  intro s hs
  exact cd_S_mono hp hB hf hg hf' hg' hff hgg s
    ⟨hs.1, hs.2.trans ht.2⟩ (v_shift3D s w)

private lemma v_cd_initial {p B P : ℝ} (hPB : P ≤ B)
    {h0 : CPhase → ℝ} (hb : ∀ z, ang z.2 ^ p * h0 z ≤ P)
    (f : CFamily) : v_cdOp p B h0 f f 0 = h0 := by
  funext z
  unfold v_cdOp v_cdRaw
  rw [neg_zero, v_c_shift_zero, cd_path_zero, min_eq_right (cd_cap_le ((hb z).trans hPB))]

private lemma v_cd_cont {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 ≤ T)
    (h0 : CPhase → ℝ) {f : CFamily} (hf : CBox p T B f) (z : CPhase) :
    ContinuousOn (fun t => v_cdOp p B h0 f f t (v_shift3D t z)) (Icc 0 T) := by
  simp_rw [v_cd_op_line]
  have hc : ContinuousOn (v_cdRaw p B h0 f f z) (Icc 0 T) :=
    cd_path_cont (a := h0 z) hT
      (v_cd_line_data hp hB hη hη' hC hgain hf hf z ⟨hT, le_rfl⟩).2.2
  have hmin : Continuous (fun y : ℝ => min (cdCap p B z.2) y) := by
    fun_prop
  exact hmin.comp_continuousOn hc

private lemma v_cd_solve {p B T η C P : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 ≤ T)
    (hP : P ≤ (1 - η) * B) (hsmall : C * cdJ p B * T ≤ η)
    {h0 : CPhase → ℝ} (hb : ∀ z, ang z.2 ^ p * h0 z ≤ P)
    {f : CFamily} (hf : CBox p T B f)
    (he : ∀ᵐ z : CPhase ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
      v_cdOp p B h0 f f t (v_shift3D t z) = f t (v_shift3D t z)) :
    v_IsMild3DSolOn p T f := by
  have hPB : P ≤ B := hP.trans (by nlinarith [mul_nonneg hη.le hB])
  refine ⟨hf.1, fun t ht z => (hf.2 t ht z).1,
    ⟨B, hB, fun _ ht => c_box_sup hf ht⟩, ?_⟩
  filter_upwards [he] with z hz
  let W := ang z.2 ^ p
  let r := cdRate p B z.2
  let F := v_cdLine (cdS p B f f) z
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
      f s (v_shift3D s z) = min (cdCap p B z.2) (y s) := by
    intro s hs
    rw [← hz s hs, v_cd_op_line]
    rfl
  have hhigh : ∀ s ∈ Icc (0 : ℝ) T, L ≤ y s → F s - r * y s ≤ D := by
    intro s hs hys
    let G := fun w => f s ((v_shift3D s z).1, w)
    have hg : CDProfile p B G := cd_profile hf hs _
    have hν := (cd_nu_data hp hg z.2).2.1
    have hq := (cd_gain_bound hp hB hη hη' hC hgain hg z.2).1
    have hg₁ : L ≤ G z.2 := by
      change L ≤ f s (v_shift3D s z)
      rw [hfix s hs]
      exact le_min hcap hys
    have hg₂ : G z.2 ≤ y s := by
      change f s (v_shift3D s z) ≤ y s
      rw [hfix s hs]
      exact min_le_right _ _
    have hlow : (1 - η) * B ≤ G z.2 * W := (div_le_iff₀ hW).mp hg₁
    have hr : 0 ≤ r := cd_rn hB p z.2
    apply (le_div_iff₀ hW).mpr
    change (Qplus G G z.2 + (r - nu G z.2) * G z.2 - r * y s) * W ≤ _
    change W * Qplus G G z.2 ≤ _ at hq
    nlinarith only [hq, mul_le_mul_of_nonneg_right hlow hν,
      mul_le_mul_of_nonneg_right hg₂ (mul_nonneg hr hW.le)]
  have hraw : ∀ s ∈ Icc (0 : ℝ) T, y s = f s (v_shift3D s z) := by
    intro s hs
    have hd := v_cd_line_data hp hB hη hη' hC hgain hf hf z hs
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
    rw [v_c_shift_zero, v_cd_initial hPB hb] at h
    exact h.symm
  intro t ht
  have hd := v_cd_line_data hp hB hη hη' hC hgain hf hf z ht
  have hy : ContinuousOn y (Icc 0 t) := cd_path_cont ht.1 hd.2.2
  have hiy : IntegrableOn y (Icc 0 t) volume := hy.integrableOn_compact isCompact_Icc
  let q := fun s => Q (fun w => f s ((v_shift3D s z).1, w)) z.2
  have heq : (fun s => F s - r * y s) =ᵐ[volume.restrict (Icc 0 t)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [hraw s ⟨hs.1, hs.2.trans ht.2⟩]
    change Qplus (fun w => f s ((v_shift3D s z).1, w))
        (fun w => f s ((v_shift3D s z).1, w)) z.2 +
      (r - nu (fun w => f s ((v_shift3D s z).1, w)) z.2) * f s (v_shift3D s z) -
        r * f s (v_shift3D s z) =
      Qplus (fun w => f s ((v_shift3D s z).1, w))
        (fun w => f s ((v_shift3D s z).1, w)) z.2 -
      f s (v_shift3D s z) * nu (fun w => f s ((v_shift3D s z).1, w)) z.2
    ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (Integrable.congr (hd.2.1.sub (hiy.const_mul r)) heq), ?_⟩
  rw [← hraw t ht, hzero, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc]
  change y t = h0 z + ∫ s in Icc (0 : ℝ) t, q s
  rw [← integral_congr_ae heq]
  exact cd_path_eq ht.1 hd.2.2

private lemma v_cd_line_int {p B T L t : ℝ}
    {H : CFamily} (hh : CDBound p B T L H) (ht : t ≤ T) (z : CPhase) :
    IntegrableOn (v_cdLine H z) (Icc (0 : ℝ) t) volume := by
  apply cd_time_int (M := L * cdE p B z.2) (v_cd_line_meas hh.1 z)
  intro s hs
  exact hh.2 s ⟨hs.1, hs.2.trans ht⟩ (v_shift3D s z)

private lemma v_cd_shift_mass (s : ℝ) {H : CPhase → ℝ} (hm : Measurable H) :
    (∫ z : CPhase, H (v_shift3D s z)) = ∫ z : CPhase, H z := by
  calc
    _ = ∫ z : CPhase, H z ∂(volume.map (v_shift3D s)) := by
      symm
      exact integral_map (v_c_shift_mp s).measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := by rw [(v_c_shift_mp s).map_eq]

private lemma v_cd_acc_lines {p B T L t : ℝ} (hp : 6 < p)
    {H : CFamily} (hh : CDBound p B T L H) (ht : t ≤ T) :
    Integrable (fun z => ∫ s in Icc (0 : ℝ) t, v_cdLine H z s) volume ∧
    (∫ z, ∫ s in Icc (0 : ℝ) t, v_cdLine H z s) = cdAcc H t := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 t)
  haveI : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  let R := fun q : CPhase × ℝ => H q.2 (v_shift3D q.2 q.1)
  have hR : Measurable R :=
    hh.1.comp (measurable_snd.prodMk
      (v_c_shift_cont.measurable.comp (measurable_snd.prodMk measurable_fst)))
  have hi : Integrable R (volume.prod μ) := by
    apply (integrable_prod_iff hR.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => v_cd_line_int hh ht z, ?_⟩
    apply ((cd_E_phase hp B).const_mul (μ.real univ * L)).mono'
      (cd_integral_meas μ hR.norm).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ _s, L * cdE p B z.2 ∂μ := by
        apply integral_mono_ae (Integrable.norm (v_cd_line_int hh ht z))
          (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h := hh.2 s ⟨hs.1, hs.2.trans ht⟩ (v_shift3D s z)
        change ‖H s (v_shift3D s z)‖ ≤ L * cdE p B z.2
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
  exact v_cd_shift_mass s (c_slice_meas hh.1 s)

private lemma v_cd_line_step {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : CPhase) :
    let l := v_cdOp p B h0 f g
    let u := v_cdOp p B h0 g f
    cdY l u t (v_shift3D t z) + (∫ s in Icc (0 : ℝ) t, v_cdLine (cdR p B l u) z s) ≤
      ∫ s in Icc (0 : ℝ) t, v_cdLine (cdH p B f g) z s := by
  let l := v_cdOp p B h0 f g
  let u := v_cdOp p B h0 g f
  let F := v_cdLine (cdS p B f g) z
  let G := v_cdLine (cdS p B g f) z
  let r := cdRate p B z.2
  let a := h0 z
  let y := cdPath r a F
  let w := cdPath r a G
  let V := ang z.2 ^ 2
  have hV : 0 ≤ V := sq_nonneg _
  have hr : 0 ≤ r := cd_rn hB p _
  have hl : CBox p T B l := v_cd_maps hp hB hη hη' hC hgain hm hn hf hg
  have hu : CBox p T B u := v_cd_maps hp hB hη hη' hC hgain hm hn hg hf
  have hlu : CBelow T l u := v_cd_mono hp hB hη hη' hC hgain h0 hf hg hg hf hle hle
  have hR := cd_R_bound hB hl hu hlu
  have hF := v_cd_line_data hp hB hη hη' hC hgain hf hg z ht
  have hG := v_cd_line_data hp hB hη hη' hC hgain hg hf z ht
  have hyw : ∀ s ∈ Icc (0 : ℝ) t, y s ≤ w s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    apply cd_path_mono
      (v_cd_line_data hp hB hη hη' hC hgain hf hg z hs').2.2
      (v_cd_line_data hp hB hη hη' hC hgain hg hf z hs').2.2
    intro b hb
    exact cd_S_mono hp hB hf hg hg hf hle hle b
      ⟨hb.1, hb.2.trans hs'.2⟩ (v_shift3D b z)
  have hpt : ∀ s ∈ Icc (0 : ℝ) t,
      cdY l u s (v_shift3D s z) ≤ V * (w s - y s) := by
    intro s hs
    unfold cdY l u
    rw [v_cd_op_line, v_cd_op_line]
    exact mul_le_mul_of_nonneg_left (cd_min_diff (hyw s hs)) hV
  obtain ⟨hiy, hey⟩ := cd_path_balance (a := a) ht.1 hF.2.1 hF.2.2
  obtain ⟨hiw, hew⟩ := cd_path_balance (a := a) ht.1 hG.2.1 hG.2.2
  have hI : (∫ s in Icc (0 : ℝ) t, v_cdLine (cdR p B l u) z s) ≤
      V * ((∫ s in Icc (0 : ℝ) t, r * w s) - ∫ s in Icc (0 : ℝ) t, r * y s) := by
    rw [← integral_sub hiw hiy, ← integral_const_mul]
    apply integral_mono_ae (v_cd_line_int hR ht.2 z) ((hiw.sub hiy).const_mul V)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change r * cdY l u s (v_shift3D s z) ≤ V * (r * w s - r * y s)
    nlinarith only [mul_le_mul_of_nonneg_left (hpt s hs) hr]
  have hH : (∫ s in Icc (0 : ℝ) t, v_cdLine (cdH p B f g) z s) =
      V * ((∫ s in Icc (0 : ℝ) t, G s) - ∫ s in Icc (0 : ℝ) t, F s) := by
    change (∫ s in Icc (0 : ℝ) t, V * (G s - F s)) = _
    rw [integral_const_mul, integral_sub hG.2.1 hF.2.1]
  change cdY l u t (v_shift3D t z) + _ ≤ _
  rw [hH]
  change y t + (∫ s in Icc (0 : ℝ) t, r * y s) =
    a + ∫ s in Icc (0 : ℝ) t, F s at hey
  change w t + (∫ s in Icc (0 : ℝ) t, r * w s) =
    a + ∫ s in Icc (0 : ℝ) t, G s at hew
  nlinarith only [hpt t ⟨ht.1, le_rfl⟩, hI,
    congrArg (fun b : ℝ => V * b) hey, congrArg (fun b : ℝ => V * b) hew]

private lemma v_cd_estimate {p B T η C : ℝ}
    (hp : 6 < p) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C) (hT : 0 < T)
    (hsmall : 4 * cdJ p B * (2 * T) ≤ 1)
    {h0 : CPhase → ℝ} (hm : Measurable h0) (hn : ∀ z, 0 ≤ h0 z)
    {f g : CFamily} (hf : CBox p T B f) (hg : CBox p T B g)
    (hle : CBelow T f g) :
    IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      let l := v_cdOp p B h0 f g
      let u := v_cdOp p B h0 g f
      cGap l u t + cdAcc (cdR p B l u) t ≤
        cdAcc (cdR p B f g) t + (∫ s in Icc (0 : ℝ) T, cGap f g s) / (2 * T) := by
  have hY := cd_Y_bound hf hg hle
  have hR := cd_R_bound hB hf hg hle
  have hH := cd_H_bound hp hB hη hη' hC hgain hf hg hle
  have hiY : IntegrableOn (cGap f g) (Icc (0 : ℝ) T) volume :=
    cd_mass_int hp hY le_rfl
  refine ⟨hiY, ?_⟩
  intro t ht
  let l := v_cdOp p B h0 f g
  let u := v_cdOp p B h0 g f
  have hl : CBox p T B l := v_cd_maps hp hB hη hη' hC hgain hm hn hf hg
  have hu : CBox p T B u := v_cd_maps hp hB hη hη' hC hgain hm hn hg hf
  have hlu : CBelow T l u := v_cd_mono hp hB hη hη' hC hgain h0 hf hg hg hf hle hle
  have hY' := cd_Y_bound hl hu hlu
  have hR' := cd_R_bound hB hl hu hlu
  obtain ⟨hiR', heR'⟩ := v_cd_acc_lines hp hR' ht.2
  obtain ⟨hiH, heH⟩ := v_cd_acc_lines hp hH ht.2
  have hline : cGap l u t + cdAcc (cdR p B l u) t ≤ cdAcc (cdH p B f g) t := by
    have hmY := c_slice_meas hY'.1 t
    have hi : Integrable (fun z => cdY l u t (v_shift3D t z)) volume := by
      have hi' : Integrable (cdY l u t) (volume.map (v_shift3D t)) := by
        rw [(v_c_shift_mp t).map_eq]
        exact cd_slice_int hp hY' ht
      exact (integrable_map_measure hmY.aestronglyMeasurable
        (v_c_shift_mp t).measurable.aemeasurable).mp hi'
    change (∫ z, cdY l u t z) + _ ≤ _
    rw [← v_cd_shift_mass t hmY, ← heR', ← heH, ← integral_add hi hiR']
    exact integral_mono (hi.add hiR') hiH
      (fun z => v_cd_line_step hp hB hη hη' hC hgain hm hn hf hg hle ht z)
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

private lemma v_c_damped_operator
    (hZ4 : ZhuGainLossZ4) {p η C : ℝ}
    (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ T : ℝ, 0 < T ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        (∀ z, ang z.2 ^ p * h0 z ≤ P) →
        ∃ (op : CFamily → CFamily → CFamily) (A : CFamily → CFamily → ℝ → ℝ),
          v_CDampedStep p T (2 * P / η) h0 op A := by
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
  refine ⟨v_cdOp p B h0, fun f g => cdAcc (cdR p B f g), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, cd_bounded hp hB hT.le, ?_⟩
  · intro f g hf hg
    exact v_cd_maps hp hB hη hη' hC hgain hm hn hf hg
  · intro f g f' g' hf hg hf' hg' hff hgg
    exact v_cd_mono hp hB hη hη' hC hgain h0 hf hg hf' hg' hff hgg
  · intro f _
    exact v_cd_initial hPB' hb f
  · intro f hf
    exact ae_of_all _ (v_cd_cont hp hB hη hη' hC hgain hT.le h0 hf)
  · intro f hf he
    exact v_cd_solve hp hB hη hη' hC hgain hT.le hPB hsmall hb hf he
  · intro f g hf hg hle
    exact v_cd_estimate hp hB hη hη' hC hgain hT hsmall' hm hn hf hg hle

private lemma v_c_delayed_limit
    (hZ4 : ZhuGainLossZ4) {p η C : ℝ}
    (hp : 6 < p) (hη : 0 < η) (hη' : η < 1 / 2)
    (hC : 0 < C) (hgain : CGain p η C)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ h0 : CPhase → ℝ, Measurable h0 → (∀ z, 0 ≤ h0 z) →
        weightedSupENN3D p h0 ≤ ENNReal.ofReal P →
        ∃ h : ℝ → CPhase → ℝ, v_IsMild3DSolOn p τ h ∧ h 0 = h0 ∧
          ∀ t ∈ Icc (0 : ℝ) τ, weightedNorm3D p (h t) ≤ 2 * P / η := by
  obtain ⟨T, hT, hop⟩ := v_c_damped_operator hZ4 hp hη hη' hC hgain P hP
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
    v_c_damped_fixed_point hp hT (by positivity) ho
  apply v_c_reset_initial hm hn hh _ hbound
  rw [he0]
  exact he

theorem v_lem_Cloc
    (hZ4 : ZhuGainLossZ4) (p : ℝ) (hp : 6 < p) :
    ∃ (η Cp : ℝ), 0 < η ∧ η < 1 / 2 ∧ 0 < Cp ∧ ∀ [s : Stretch],
      (∀ P : ℝ, 1 ≤ P → ∃ τ : ℝ, 0 < τ ∧
        ∀ (h0 : Torus3 × Vec3 → ℝ), Measurable h0 → (∀ xv, 0 ≤ h0 xv) →
          weightedSupENN3D p h0 ≤ ENNReal.ofReal P →
          ∃ h : ℝ → Torus3 × Vec3 → ℝ,
            v_IsMild3DSolOn p τ h ∧ h 0 = h0 ∧
            (∀ t ∈ Icc (0 : ℝ) τ, weightedNorm3D p (h t) ≤ 2 * P / η) ∧
            (∀ h' : ℝ → Torus3 × Vec3 → ℝ, v_IsMild3DSolOn p τ h' → h' 0 = h0 →
              ∀ t ∈ Icc (0 : ℝ) τ, h' t =ᵐ[volume] h t)) ∧
      (∀ (t1 : ℝ) (h : ℝ → Torus3 × Vec3 → ℝ), 0 ≤ t1 → v_IsMild3DSolOn p t1 h →
        ∀ t ∈ Icc (0 : ℝ) t1,
          weightedNorm3D p (h t) ≤
            η⁻¹ * weightedNorm3D p (h 0) *
              Real.exp (η⁻¹ * Cp * ∫ s in Icc (0 : ℝ) t, (fluxNorm3D (h s)).toReal)) := by
  obtain ⟨η, C, hη, hη', hC, hg⟩ := c_gain hZ4 hp
  refine ⟨η, C, hη, hη', hC, ?_⟩
  intro sv
  constructor
  · intro P hP
    obtain ⟨τ, hτ, hex⟩ := v_c_delayed_limit hZ4 hp hη hη' hC hg P hP
    refine ⟨τ, hτ, ?_⟩
    intro h0 hm hn hb
    obtain ⟨h, hh, he, hbound⟩ := hex h0 hm hn hb
    refine ⟨h, hh, he, hbound, ?_⟩
    intro k hk he'
    exact v_c_local_unique hZ4 hp hτ.le hk hh (he'.trans he.symm)
  · intro T h hT hh
    exact v_c_growth hp hη hη' hC hg hT hh

end BoltzmannRelaxation.PartII
