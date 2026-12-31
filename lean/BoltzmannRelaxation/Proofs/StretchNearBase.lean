-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.StretchBase

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


open scoped RealInnerProductSpace

variable [speed : Stretch]

set_option maxHeartbeats 6000000

private noncomputable def v_nearSource (g : ℝ → NearPhase → ℝ)
    (z : NearPhase) (s : ℝ) : ℝ :=
  Q (fun v => g s ((v_shift3D s z).1, v)) z.2

private def v_NearChar (g : ℝ → NearPhase → ℝ) (z : NearPhase) (s : ℝ) : Prop :=
  IntervalIntegrable (v_nearSource g z) volume 0 s ∧
    g s (v_shift3D s z) = g 0 z + ∫ r in (0 : ℝ)..s, v_nearSource g z r

private def v_NearSegment (T : ℝ) (g : ℝ → NearPhase → ℝ) : Prop :=
  Measurable (Function.uncurry g) ∧
  (∀ s ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ g s z) ∧
  ∀ᵐ z : NearPhase ∂volume, ∀ s ∈ Icc (0 : ℝ) T, v_NearChar g z s

private lemma v_near_shift_mp (t : ℝ) :
    MeasurePreserving (v_shift3D t) (volume : Measure NearPhase) volume := v_c_shift_mp t

private lemma v_near_shift_add (a s : ℝ) (z : NearPhase) :
    v_shift3D s (v_shift3D a z) = v_shift3D (a + s) z := by
  apply Prod.ext
  · funext i
    dsimp only [v_shift3D]
    rw [add_assoc]
    congr 1
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ring
  · rfl

private lemma v_near_shift_zero (z : NearPhase) : v_shift3D 0 z = z := by
  apply Prod.ext
  · funext i
    simp [v_shift3D]
  · rfl

private lemma v_near_char_extend
    {T a s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (f g : ℝ → NearPhase → ℝ) (z : NearPhase)
    (hmatch : ∀ r ∈ Icc (0 : ℝ) T, f (a + r) = g r)
    (hprev : v_NearChar f z a)
    (hnext : v_NearChar g (v_shift3D a z) s) :
    v_NearChar f z (a + s) := by
  have hsrc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      v_nearSource f z (r + a) = v_nearSource g (v_shift3D a z) r := by
    unfold v_nearSource
    rw [add_comm r a, hmatch r hr, v_near_shift_add]
    rfl
  have hsrc' (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) s) :
      v_nearSource f z (r + a) = v_nearSource g (v_shift3D a z) r := by
    rw [uIcc_of_le hs.1] at hr
    exact hsrc r ⟨hr.1, hr.2.trans hs.2⟩
  have hi : IntervalIntegrable (fun r => v_nearSource f z (r + a)) volume 0 s :=
    hnext.1.congr fun r hr => (hsrc' r ⟨hr.1.le, hr.2⟩).symm
  have hi' : IntervalIntegrable (v_nearSource f z) volume a (a + s) := by
    have h := hi.comp_add_right (-a)
    simpa only [sub_neg_eq_add, zero_add, add_comm s a,
      show ∀ r : ℝ, r + -a + a = r by intro r; ring] using h
  have he : (∫ r in a..(a + s), v_nearSource f z r) =
      ∫ r in (0 : ℝ)..s, v_nearSource g (v_shift3D a z) r := by
    calc
      _ = ∫ r in (0 : ℝ)..s, v_nearSource f z (r + a) := by
        rw [intervalIntegral.integral_comp_add_right
          (f := v_nearSource f z) a, zero_add, add_comm s a]
      _ = _ := intervalIntegral.integral_congr hsrc'
  have hstart : f a = g 0 := by
    simpa only [add_zero] using hmatch 0 ⟨le_rfl, hs.1.trans hs.2⟩
  refine ⟨hprev.1.trans hi', ?_⟩
  rw [hmatch s hs, ← v_near_shift_add, hnext.2, ← hstart, hprev.2,
    ← intervalIntegral.integral_add_adjacent_intervals hprev.1 hi', he]
  ring

private lemma v_near_paste_segments
    {T : ℝ} (hT : 0 < T)
    (g : ℕ → ℝ → NearPhase → ℝ)
    (hg : ∀ n, v_NearSegment T (g n))
    (hjoin : ∀ n, g (n + 1) 0 = g n T) :
    ∃ f : ℝ → NearPhase → ℝ,
      Measurable (Function.uncurry f) ∧
      (∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, f ((n : ℝ) * T + s) = g n s) ∧
      (∀ᵐ z : NearPhase ∂volume, ∀ t ≥ 0, v_NearChar f z t) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) * T
  let idx : ℝ → ℕ := fun t => ⌊t / T⌋₊
  let f : ℝ → NearPhase → ℝ := fun t => g (idx t) (t - a (idx t))
  have hidx : Measurable idx := by
    have hmono : Monotone idx := by
      intro x y hxy
      exact Nat.floor_mono (div_le_div_of_nonneg_right hxy hT.le)
    exact hmono.measurable
  have hfm : Measurable (Function.uncurry f) := by
    intro S hS
    have he : Function.uncurry f ⁻¹' S =
        ⋃ n : ℕ, (fun z : ℝ × NearPhase => idx z.1) ⁻¹' {n} ∩
          (fun z : ℝ × NearPhase => (z.1 - a n, z.2)) ⁻¹'
            (Function.uncurry (g n) ⁻¹' S) := by
      ext z
      simp [f, Function.uncurry]
    rw [he]
    refine MeasurableSet.iUnion fun n => ?_
    exact ((hidx.comp measurable_fst) (measurableSet_singleton n)).inter
      (((measurable_fst.sub measurable_const).prodMk measurable_snd) ((hg n).1 hS))
  have hinside (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < T) :
      f (a n + s) = g n s := by
    have ha : 0 ≤ a n := by unfold a; positivity
    have hid : idx (a n + s) = n := by
      unfold idx
      rw [Nat.floor_eq_iff (div_nonneg (add_nonneg ha hs) hT.le)]
      constructor
      · rw [le_div_iff₀ hT]
        exact le_add_of_nonneg_right hs
      · rw [div_lt_iff₀ hT]
        unfold a
        linarith
    unfold f
    rw [hid, add_sub_cancel_left]
  have ha (n : ℕ) : a (n + 1) = a n + T := by
    unfold a
    push_cast
    ring
  have hmatch (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      f (a n + s) = g n s := by
    rcases hs.2.eq_or_lt with he | hl
    · subst s
      rw [← ha, ← hjoin n]
      simpa only [add_zero] using hinside (n + 1) 0 le_rfl hT
    · exact hinside n s hs.1 hl
  refine ⟨f, hfm, hmatch, ?_⟩
  have hchar : ∀ᵐ z : NearPhase ∂volume,
      ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, v_NearChar (g n) (v_shift3D (a n) z) s := by
    apply ae_all_iff.mpr
    intro n
    exact (v_near_shift_mp (a n)).quasiMeasurePreserving.ae (hg n).2.2
  filter_upwards [hchar] with z hz
  have hend (n : ℕ) : v_NearChar f z (a n) := by
    induction n with
    | zero =>
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0]
      simp [v_NearChar, v_near_shift_zero]
    | succ n ih =>
      rw [ha]
      exact v_near_char_extend ⟨hT.le, le_rfl⟩ f (g n) z (hmatch n)
        ih (hz n T ⟨hT.le, le_rfl⟩)
  intro t ht
  obtain ⟨n, s, hs, he⟩ := near_time_decompose hT t ht
  rw [he]
  exact v_near_char_extend hs f (g n) z (hmatch n) (hend n) (hz n s hs)

private def v_NearStep (q T B r : ℝ) (M : Vec3 → ℝ) : Prop :=
  ∀ (m : ℝ) (b : Vec3) (θ : ℝ),
    0 < m → 0 < θ →
    (∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r) →
    ∀ f : NearPhase → ℝ, Measurable f → (∀ z, 0 ≤ f z) →
      HasMoments3D f m b θ →
      nearError q (maxwellian m b θ) f ≤ ENNReal.ofReal r →
      ∃ g : ℝ → NearPhase → ℝ,
        v_NearSegment T g ∧ g 0 = f ∧ HasMoments3D (g T) m b θ ∧
        (∀ s ∈ Icc (0 : ℝ) T,
          nearError q (maxwellian m b θ) (g s) ≤
            ENNReal.ofReal (B * (nearError q (maxwellian m b θ) f).toReal)) ∧
        nearError q (maxwellian m b θ) (g T) ≤
          ENNReal.ofReal ((nearError q (maxwellian m b θ) f).toReal / 2)

private lemma v_near_iterate
    {q T B r : ℝ} {M : Vec3 → ℝ}
    (hq : 6 < q) (hT : 0 < T) (hB : 0 < B) (hr : 0 < r)
    (hstep : v_NearStep q T B r M)
    (m : ℝ) (b : Vec3) (θ : ℝ)
    (hclose : ∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r)
    (f0 : NearPhase → ℝ) (hf0 : Measurable f0) (hf0n : ∀ z, 0 ≤ f0 z)
    (hmom : HasMoments3D f0 m b θ)
    (hsmall : nearError q (maxwellian m b θ) f0 ≤ ENNReal.ofReal r) :
    ∃ f : ℝ → NearPhase → ℝ,
      v_IsMild3DSol q f ∧ f 0 = f0 ∧
      ∀ t ≥ 0,
        weightedNorm3D q (fun z => f t z - maxwellian m b θ z.2) ≤
          (2 * B) * Real.exp (-(Real.log 2 / T) * t) *
            weightedNorm3D q (fun z => f0 z - maxwellian m b θ z.2) := by
  classical
  let N := maxwellian m b θ
  let Good : (NearPhase → ℝ) → Prop := fun f =>
    Measurable f ∧ (∀ z, 0 ≤ f z) ∧ HasMoments3D f m b θ ∧
      nearError q N f ≤ ENNReal.ofReal r
  let X := {f : NearPhase → ℝ // Good f}
  let x0 : X := ⟨f0, hf0, hf0n, hmom, hsmall⟩
  have hone (x : X) :
      ∃ g : ℝ → NearPhase → ℝ,
        v_NearSegment T g ∧ g 0 = x.val ∧ Good (g T) ∧
        (∀ s ∈ Icc (0 : ℝ) T,
          nearError q N (g s) ≤ ENNReal.ofReal (B * (nearError q N x.val).toReal)) ∧
        nearError q N (g T) ≤ ENNReal.ofReal ((nearError q N x.val).toReal / 2) := by
    obtain ⟨g, hg, hg0, hgm, hgb, hge⟩ :=
      hstep m b θ hmom.hm0 hmom.htemp hclose x.val x.property.1
        x.property.2.1 x.property.2.2.1 x.property.2.2.2
    have hd := near_error_real_le hr.le x.property.2.2.2
    have hgTm : Measurable (g T) := hg.1.comp (measurable_const.prodMk measurable_id)
    have hgTn : ∀ z, 0 ≤ g T z := hg.2.1 T ⟨hT.le, le_rfl⟩
    refine ⟨g, hg, hg0, ⟨hgTm, hgTn, hgm, ?_⟩, hgb, hge⟩
    exact hge.trans (ENNReal.ofReal_le_ofReal (by
      change (nearError q N x.val).toReal / 2 ≤ r
      linarith))
  choose G hG hG0 hGT hGb hGe using hone
  let x : ℕ → X := Nat.rec x0 (fun _ y => ⟨G y T, hGT y⟩)
  let g : ℕ → ℝ → NearPhase → ℝ := fun n => G (x n)
  have hx (n : ℕ) : (x (n + 1)).val = g n T := rfl
  have hg (n : ℕ) : v_NearSegment T (g n) := hG (x n)
  have hjoin (n : ℕ) : g (n + 1) 0 = g n T :=
    (hG0 (x (n + 1))).trans (hx n)
  obtain ⟨f, hfm, hmatch, hchar⟩ := v_near_paste_segments hT g hg hjoin
  let d : ℕ → ℝ := fun n => (nearError q N (x n).val).toReal
  have hd (n : ℕ) : 0 ≤ d n := ENNReal.toReal_nonneg
  have hdr (n : ℕ) : d n ≤ r := near_error_real_le hr.le (x n).property.2.2.2
  have hds (n : ℕ) : d (n + 1) ≤ d n / 2 := by
    apply near_error_real_le (div_nonneg (hd n) (by norm_num))
    change nearError q N (x (n + 1)).val ≤ ENNReal.ofReal (d n / 2)
    rw [hx]
    exact hGe (x n)
  have hdec := near_step_decay hT d hd hds
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      nearError q N (f ((n : ℝ) * T + s)) ≤ ENNReal.ofReal (B * d n) := by
    rw [hmatch n s hs]
    exact hGb (x n) s hs
  have hinit : f 0 = f0 := by
    have he := hmatch 0 0 ⟨le_rfl, hT.le⟩
    simp only [Nat.cast_zero, zero_mul, zero_add] at he
    exact he.trans (hG0 x0)
  have hnn (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) : 0 ≤ f t z := by
    obtain ⟨n, s, hs, he⟩ := near_time_decompose hT t ht
    rw [he, hmatch n s hs]
    exact (hg n).2.1 s hs z
  have hN (v : Vec3) : 0 < N v := maxwellian_pos hmom.hm0 hmom.htemp b v
  let A := nearEnvelope q (m, b, θ)
  have hA : 0 ≤ A := by
    exact (mul_pos (nearPref_pos (p := (m, b, θ)) hmom.hm0 hmom.htemp)
      (Real.exp_pos _)).le
  have hNb (v : Vec3) : ang v ^ q * |N v| ≤ A := by
    rw [abs_of_pos (hN v)]
    exact near_envelope_bound (by linarith : 0 ≤ q)
      (p := (m, b, θ)) hmom.hm0 hmom.htemp v
  have hsup (t : ℝ) (ht : 0 ≤ t) :
      weightedSupENN3D q (f t) ≤ ENNReal.ofReal (B * r + A) := by
    obtain ⟨n, s, hs, he⟩ := near_time_decompose hT t ht
    have herr : nearError q N (f t) ≤ ENNReal.ofReal (B * d n) := by
      rw [he]
      exact hbound n s hs
    apply near_sup_of_ae_bound
    filter_upwards [near_ae_bound (mul_nonneg hB.le (hd n)) herr] with z hz
    have htri : |f t z| ≤ |f t z - N z.2| + |N z.2| := by
      simpa only [sub_add_cancel] using abs_add_le (f t z - N z.2) (N z.2)
    calc
      _ ≤ ang z.2 ^ q * (|f t z - N z.2| + |N z.2|) :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (ang_pos _).le _)
      _ ≤ B * r + A := by
        rw [mul_add]
        exact add_le_add (hz.trans (mul_le_mul_of_nonneg_left (hdr n) hB.le))
          (hNb z.2)
  have hsol : v_IsMild3DSol q f := by
    refine ⟨hfm, hnn, ?_, hchar⟩
    intro t ht
    exact ⟨B * r + A, add_nonneg (mul_nonneg hB.le hr.le) hA,
      fun s hs => hsup s hs.1⟩
  refine ⟨f, hsol, hinit, ?_⟩
  intro t ht
  obtain ⟨n, s, hs, he⟩ := near_time_decompose hT t ht
  rw [he]
  change (nearError q N (f ((n : ℝ) * T + s))).toReal ≤
    2 * B * Real.exp (-(Real.log 2 / T) * ((n : ℝ) * T + s)) * d 0
  calc
    _ ≤ B * d n := near_error_real_le (mul_nonneg hB.le (hd n)) (hbound n s hs)
    _ ≤ B * (2 * Real.exp (-(Real.log 2 / T) * ((n : ℝ) * T + s)) * d 0) :=
      mul_le_mul_of_nonneg_left (hdec n s hs) hB.le
    _ = _ := by ring

private lemma v_near_restore_initial
    {T : ℝ} {g : ℝ → NearPhase → ℝ} (hg : v_NearSegment T g)
    (f : NearPhase → ℝ) (hf : Measurable f) (hfn : ∀ z, 0 ≤ f z)
    (he : f =ᵐ[volume] g 0) :
    ∃ G : ℝ → NearPhase → ℝ, v_NearSegment T G ∧ G 0 = f ∧
      ∀ s : ℝ, s ≠ 0 → G s = g s := by
  let G : ℝ → NearPhase → ℝ := fun s z => if s = 0 then f z else g s z
  have hG0 : G 0 = f := by funext z; simp [G]
  have hGs (s : ℝ) (hs : s ≠ 0) : G s = g s := by
    funext z
    simp [G, hs]
  refine ⟨G, ⟨?_, ?_, ?_⟩, hG0, hGs⟩
  · change Measurable (fun p : ℝ × NearPhase =>
      if p.1 = 0 then f p.2 else g p.1 p.2)
    exact Measurable.ite (measurable_fst (measurableSet_singleton (0 : ℝ)))
      (hf.comp measurable_snd) hg.1
  · intro s hs z
    by_cases hz : s = 0
    · rw [hz, hG0]
      exact hfn z
    · rw [hGs s hz]
      exact hg.2.1 s hs z
  · filter_upwards [he, hg.2.2] with z hz hchar
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      simp [v_NearChar, v_near_shift_zero]
    have hsrc (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) s) :
        v_nearSource G z r = v_nearSource g z r := by
      unfold v_nearSource
      rw [hGs r (ne_of_gt hr.1)]
    have hi : IntervalIntegrable (v_nearSource G z) volume 0 s := by
      refine (hchar s hs).1.congr fun r hr => ?_
      rw [uIoc_of_le hs.1] at hr
      exact (hsrc r hr).symm
    have hint : (∫ r in (0 : ℝ)..s, v_nearSource G z r) =
        ∫ r in (0 : ℝ)..s, v_nearSource g z r := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hsrc r hr
    refine ⟨hi, ?_⟩
    rw [hGs s hs0, hG0, hz, hint]
    exact (hchar s hs).2

private def v_NearProfile (q T B d : ℝ) (N : Vec3 → ℝ)
    (a : NearPhase → ℝ) (h : ℝ → NearPhase → ℝ) : Prop :=
  Measurable (Function.uncurry h) ∧
  v_NearSegment T (fun s => nearState N d (h s)) ∧
  h 0 = a ∧ NearZeroMoments (h T) ∧
  (∀ s ∈ Icc (0 : ℝ) T, ∀ z, ang z.2 ^ q * |h s z| ≤ B) ∧
  (∀ z, ang z.2 ^ q * |h T z| ≤ 1 / 2)

private lemma v_near_zero_profile
    {q T B m θ : ℝ} {b : Vec3} (hB : 0 ≤ B)
    (hm : 0 < m) (hθ : 0 < θ) :
    v_NearProfile q T B 0 (maxwellian m b θ) (fun _ => 0) (fun _ _ => 0) := by
  let N := maxwellian m b θ
  have hN : Measurable N := by unfold N maxwellian; fun_prop
  have hseg : v_NearSegment T (fun _ z => N z.2) := by
    refine ⟨hN.comp measurable_snd.snd,
      fun _ _ z => (maxwellian_pos hm hθ b z.2).le, ?_⟩
    filter_upwards with z
    intro s hs
    have hsrc : v_nearSource (fun _ z => N z.2) z = fun _ => 0 := by
      funext r
      exact Q_maxwellian_eq_zero m θ b z.2
    unfold v_NearChar
    rw [hsrc]
    simp [v_shift3D]
  refine ⟨measurable_const, ?_, rfl, ?_, ?_, ?_⟩
  · have he : (fun _ : ℝ => nearState (maxwellian m b θ) 0 (fun _ => 0)) =
        (fun _ : ℝ => fun z : NearPhase => N z.2) := by
      funext s z
      simp [nearState, N]
    rw [he]
    exact hseg
  · simp [NearZeroMoments, mass3D, momentum3D, energy3D]
  · intro s hs z
    simpa using hB
  · intro z
    norm_num

private def v_NearBoundedProfile (q T B d : ℝ) (N : Vec3 → ℝ)
    (a : NearPhase → ℝ) (h : ℝ → NearPhase → ℝ) : Prop :=
  Measurable (Function.uncurry h) ∧
  h 0 = a ∧ NearZeroMoments (h T) ∧
  (∀ s ∈ Icc (0 : ℝ) T, ∀ z, ang z.2 ^ q * |h s z| ≤ B) ∧
  (∀ s ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ nearState N d (h s) z) ∧
  (∀ z : NearPhase, ∀ s ∈ Icc (0 : ℝ) T,
    v_NearChar (fun r => nearState N d (h r)) z s)

private lemma v_near_shift3D_meas :
    Measurable (fun p : ℝ × NearPhase => v_shift3D p.1 p.2) := v_core_shift3D_meas

private def v_near_shift_equiv (t : ℝ) : NearPhase ≃ᵐ NearPhase where
  toFun := v_shift3D t
  invFun := v_shift3D (-t)
  left_inv z := by rw [v_near_shift_add, add_neg_cancel, v_near_shift_zero]
  right_inv z := by rw [v_near_shift_add, neg_add_cancel, v_near_shift_zero]
  measurable_toFun := (v_near_shift_mp t).measurable
  measurable_invFun := (v_near_shift_mp (-t)).measurable

private lemma v_near_moment_conserved
    {q T C : ℝ} (hq : 6 < q) (hT : 0 < T) (hC : 0 ≤ C)
    (hZ4 : ZhuGainLossZ4)
    {f : ℝ → NearPhase → ℝ}
    (hfm : Measurable (Function.uncurry f))
    (hfnn : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, 0 ≤ f s z)
    (hfbd : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ang z.2 ^ q * |f s z| ≤ C)
    (hchar : ∀ z : NearPhase, ∀ s ∈ Icc (0 : ℝ) T, v_NearChar f z s)
    (ψ : Vec3 → ℝ) (hψm : Measurable ψ)
    (hψb : ∀ v, |ψ v| ≤ ang v ^ 2)
    (hψinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1)) :
    (∫ z : NearPhase, ψ z.2 * f T z) = ∫ z : NearPhase, ψ z.2 * f 0 z := by
  obtain ⟨CQ, hCQ, hcoeff⟩ := near_tail_coefficient hZ4 hq
  have hQbd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z : NearPhase) :
      |Q (fun w => f s (z.1, w)) z.2| ≤ C * C * CQ * ang z.2 ^ (1 - q) := by
    have hfs : NearVBound q C (fun w => f s (z.1, w)) :=
      ⟨hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hfbd s hs (z.1, w)⟩
    have hm := near_mixed_bound hq hC hC hfs hfs z.2
    have h1 := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (ang_pos z.2).le q)
    have h2 := mul_le_mul_of_nonneg_left (hcoeff z.2) (mul_nonneg hC hC)
    have h3 : ang z.2 ^ q * |Q (fun w => f s (z.1, w)) z.2| ≤ C * C * CQ * ang z.2 := by
      calc ang z.2 ^ q * |Q (fun w => f s (z.1, w)) z.2|
          ≤ ang z.2 ^ q * (C * C * (Qplus (nearTail q) (nearTail q) z.2 +
              nearTail q z.2 * nu (nearTail q) z.2)) := h1
        _ = C * C * (ang z.2 ^ q * (Qplus (nearTail q) (nearTail q) z.2 +
              nearTail q z.2 * nu (nearTail q) z.2)) := by ring
        _ ≤ C * C * (CQ * ang z.2) := h2
        _ = C * C * CQ * ang z.2 := by ring
    have ha := ang_pos z.2
    have hpow := Real.rpow_pos_of_pos ha q
    calc |Q (fun w => f s (z.1, w)) z.2|
        = ang z.2 ^ (-q) * (ang z.2 ^ q * |Q (fun w => f s (z.1, w)) z.2|) := by
          rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ ang z.2 ^ (-q) * (C * C * CQ * ang z.2) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ha.le _)
      _ = C * C * CQ * (ang z.2 ^ (-q) * ang z.2 ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = C * C * CQ * ang z.2 ^ (1 - q) := by
          rw [← Real.rpow_add ha]; congr 2; ring
  have hdom_vel : Integrable (fun v : Vec3 => (C * C * CQ) * ang v ^ (-(q - 3))) :=
    (near_integrable_ang_rpow_neg (by linarith : (3 : ℝ) < q - 3)).const_mul _
  obtain ⟨hdom_phase, _⟩ := near_lift_integral
    (fun v : Vec3 => (C * C * CQ) * ang v ^ (-(q - 3)))
    (measurable_const.mul (measurable_ang.pow_const _)) hdom_vel
  have hF_meas : Measurable (fun p : NearPhase × ℝ =>
      ψ p.1.2 * v_nearSource f p.1 p.2) := by
    have hQm := near_Q_meas hfm
    have hcomp : Measurable (fun p : NearPhase × ℝ => (p.2, v_shift3D p.2 p.1)) :=
      measurable_snd.prodMk (v_near_shift3D_meas.comp (measurable_snd.prodMk measurable_fst))
    have hEq : (fun p : NearPhase × ℝ => v_nearSource f p.1 p.2) =
        (fun q : ℝ × NearPhase => Q (fun w => f q.1 (q.2.1, w)) q.2.2) ∘
          (fun p : NearPhase × ℝ => (p.2, v_shift3D p.2 p.1)) := by
      funext p; rfl
    have h1 : Measurable (fun p : NearPhase × ℝ => v_nearSource f p.1 p.2) := by
      rw [hEq]; exact hQm.comp hcomp
    exact (hψm.comp measurable_fst.snd).mul h1
  let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have hF_int : Integrable (fun p : NearPhase × ℝ => ψ p.1.2 * v_nearSource f p.1 p.2)
      ((volume : Measure NearPhase).prod μT) := by
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μT :=
      integrableOn_const (by simp)
    have hprod_dom : Integrable (fun p : NearPhase × ℝ =>
        ((C * C * CQ) * ang p.1.2 ^ (-(q - 3))) * (1 : ℝ))
        ((volume : Measure NearPhase).prod μT) :=
      hdom_phase.mul_prod hconst
    have hsupp : ∀ᵐ p : NearPhase × ℝ ∂((volume : Measure NearPhase).prod μT),
        p.2 ∈ Ioc (0 : ℝ) T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
    refine hprod_dom.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [hsupp] with p hp
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    have hs : p.2 ∈ Icc (0 : ℝ) T := ⟨hp.1.le, hp.2⟩
    have hq1 := hQbd p.2 hs (v_shift3D p.2 p.1)
    have ha := ang_pos p.1.2
    calc |ψ p.1.2| * |v_nearSource f p.1 p.2|
        ≤ ang p.1.2 ^ 2 * (C * C * CQ * ang p.1.2 ^ (1 - q)) :=
          mul_le_mul (hψb p.1.2) hq1 (abs_nonneg _) (sq_nonneg _)
      _ = (C * C * CQ) * (ang p.1.2 ^ (2 : ℝ) * ang p.1.2 ^ (1 - q)) := by
          rw [Real.rpow_two]; ring
      _ = (C * C * CQ) * ang p.1.2 ^ (-(q - 3)) := by
          rw [← Real.rpow_add ha]; congr 2; ring
  have hswap := integral_integral_swap (f := fun z s => ψ z.2 * v_nearSource f z s) hF_int
  have hslice_zero (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) :
      (∫ z : NearPhase, ψ z.2 * v_nearSource f z s) = 0 := by
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    have hsh : (∫ z : NearPhase, ψ z.2 * v_nearSource f z s) =
        ∫ z : NearPhase, ψ z.2 * Q (fun w => f s (z.1, w)) z.2 :=
      (v_near_shift_mp s).integral_comp (v_near_shift_equiv s).measurableEmbedding
        (fun z : NearPhase => ψ z.2 * Q (fun w => f s (z.1, w)) z.2)
    rw [hsh]
    have hFs_int : Integrable (fun z : NearPhase => ψ z.2 * Q (fun w => f s (z.1, w)) z.2) := by
      have hQm : Measurable (fun z : NearPhase => Q (fun w => f s (z.1, w)) z.2) := by
        have hEq : (fun z : NearPhase => Q (fun w => f s (z.1, w)) z.2) =
            (fun p : ℝ × NearPhase => Q (fun w => f p.1 (p.2.1, w)) p.2.2) ∘
              (fun z : NearPhase => (s, z)) := rfl
        rw [hEq]
        exact (near_Q_meas hfm).comp ((measurable_const (a := s)).prodMk measurable_id)
      refine hdom_phase.mono' ((hψm.comp measurable_snd).mul hQm).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul]
      have ha := ang_pos z.2
      calc |ψ z.2| * |Q (fun w => f s (z.1, w)) z.2|
          ≤ ang z.2 ^ 2 * (C * C * CQ * ang z.2 ^ (1 - q)) :=
            mul_le_mul (hψb z.2) (hQbd s hs' z) (abs_nonneg _) (sq_nonneg _)
        _ = (C * C * CQ) * (ang z.2 ^ (2 : ℝ) * ang z.2 ^ (1 - q)) := by
            rw [Real.rpow_two]; ring
        _ = (C * C * CQ) * ang z.2 ^ (-(q - 3)) := by
            rw [← Real.rpow_add ha]; congr 2; ring
    rw [Measure.volume_eq_prod, integral_prod _ hFs_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hfxm : Measurable (fun v => f s (x, v)) :=
      hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hfxsup : weightedSupENNVel q (fun v => f s (x, v)) ≤ ENNReal.ofReal C :=
      essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (hfbd s hs' (x, v)))
    have hqtr := (integral_mul_Q_eq_quarter hq hC zero_le_one hfxm hψm
      (fun v => hfnn s hs' (x, v)) hfxsup (fun v => by simpa only [one_mul] using hψb v)).2.2
    dsimp only
    rw [hqtr]
    have hzero : (∫ q' : (Vec3 × Vec3) × Sphere2,
        ‖q'.1.1 - q'.1.2‖ *
          (ψ q'.1.1 + ψ q'.1.2 - ψ (vPost q'.1.1 q'.1.2 q'.2.1) - ψ (wPost q'.1.1 q'.1.2 q'.2.1)) *
          (f s (x, vPost q'.1.1 q'.1.2 q'.2.1) * f s (x, wPost q'.1.1 q'.1.2 q'.2.1) -
            f s (x, q'.1.1) * f s (x, q'.1.2)) ∂collMeasure) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun q' => ?_)
      have hinv := hψinv q'.1.1 q'.1.2 q'.2
      have : ψ q'.1.1 + ψ q'.1.2 - ψ (vPost q'.1.1 q'.1.2 q'.2.1) -
          ψ (wPost q'.1.1 q'.1.2 q'.2.1) = 0 := by linarith
      dsimp only
      rw [this, mul_zero, zero_mul]
      rfl
    rw [hzero, mul_zero]
    rfl
  have hRHS_zero : (∫ z : NearPhase, ∫ s in Ioc (0 : ℝ) T, ψ z.2 * v_nearSource f z s) = 0 := by
    rw [hswap]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hslice_zero s hs
  have hf0_int : Integrable (fun z : NearPhase => ψ z.2 * f 0 z) := by
    obtain ⟨hWi, _⟩ := near_lift_integral nearWeight
      (by unfold nearWeight; fun_prop) nearWeight_integrable
    refine (hWi.const_mul C).mono'
      ((hψm.comp measurable_snd).mul
        (hfm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hψb z.2) (abs_nonneg _)).trans
      (near_perturbation_weight hq hC z.2 (f 0 z) (hfbd 0 ⟨le_rfl, hT.le⟩ z))
  have hshiftT : (∫ z : NearPhase, ψ z.2 * f T z) =
      ∫ z : NearPhase, ψ z.2 * f T (v_shift3D T z) :=
    ((v_near_shift_mp T).integral_comp (v_near_shift_equiv T).measurableEmbedding
      (fun z : NearPhase => ψ z.2 * f T z)).symm
  rw [hshiftT]
  have hpt_eq (z : NearPhase) :
      ψ z.2 * f T (v_shift3D T z) =
        ψ z.2 * f 0 z + ∫ s in Ioc (0 : ℝ) T, ψ z.2 * v_nearSource f z s := by
    have hc := (hchar z T ⟨hT.le, le_rfl⟩).2
    rw [hc, mul_add, intervalIntegral.integral_of_le hT.le, integral_const_mul]
  simp_rw [hpt_eq]
  rw [integral_add hf0_int hF_int.integral_prod_left, hRHS_zero, add_zero]

private lemma v_near_bounded_window
    (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp)
    (T : ℝ) (hT : 0 < T) :
    let M := maxwellian m0 u temp
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ [sv : Stretch],
      ∀ (m : ℝ) (b : Vec3) (θ : ℝ), 0 < m → 0 < θ →
        (∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r) →
        ∀ d ∈ Ioc (0 : ℝ) r, ∀ a : NearPhase → ℝ,
          Measurable a → NearZeroMoments a →
          (∀ z, ang z.2 ^ q * |a z| ≤ 1) →
          (∀ z, 0 ≤ nearState (maxwellian m b θ) d a z) →
          ∃ h : ℝ → NearPhase → ℝ,
            v_NearBoundedProfile q T B d (maxwellian m b θ) a h := by
  intro M
  obtain ⟨D, L, α, ρ, hL, hα, hα1, hρ, hD, hDm, hDpos, hDlip⟩ :=
    near_rate_exists hZ4 hZ5 q m0 temp u hq hm0 htemp
  let B := Real.exp (L * T)
  have hB : 1 ≤ B := Real.one_le_exp (mul_nonneg hL.le hT.le)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let r := ρ / (2 * B)
  have hr : 0 < r := by unfold r; positivity
  have hr_sum : r * B + r ≤ ρ := by
    have h1 : 2 * B * r = ρ := mul_div_cancel₀ ρ (by positivity)
    nlinarith
  refine ⟨B, r, hB, hr, ?_⟩
  intro sv m b θ hm hθ hclose d hd a ha haz hab han
  let N := maxwellian m b θ
  have hd0 : 0 < d := hd.1
  have hdr : d ≤ r := hd.2
  have hNm : Measurable N := by unfold N maxwellian; fun_prop
  have hNnn (v : Vec3) : 0 ≤ N v := (maxwellian_pos hm hθ b v).le
  let f0 : NearPhase → ℝ := nearState N d a
  have hf0m : Measurable f0 := (hNm.comp measurable_snd).add (measurable_const.mul ha)
  have hf0_dist (z : NearPhase) : ang z.2 ^ q * |f0 z - N z.2| ≤ d := by
    have he : f0 z - N z.2 = d * a z := by unfold f0 nearState; ring
    rw [he, abs_mul, abs_of_pos hd0, mul_left_comm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hab z) hd0.le
  have hN_close : NearVBound q ρ (fun v => N v - M v) := by
    refine ⟨hNm.sub (by unfold M maxwellian; fun_prop), fun v => (hclose v).trans ?_⟩
    nlinarith [mul_nonneg hr.le hB0.le]
  have hN_drive (v : Vec3) : nearDrive D N v = D v * N v := by
    unfold nearDrive
    rw [Q_maxwellian_eq_zero m θ b v, zero_add]
  have htube_close {f : ℝ → NearPhase → ℝ} (hf : NearTube q L d N f)
      {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x : Torus3) :
      NearVBound q ρ (fun w => f s (x, w) - M w) := by
    have hfm : Measurable (fun w : Vec3 => f s (x, w)) :=
      hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine ⟨hfm.sub (by unfold M maxwellian; fun_prop), fun w => ?_⟩
    have h1 : ang w ^ q * |f s (x, w) - N w| ≤ r * B := by
      calc ang w ^ q * |f s (x, w) - N w|
          ≤ d * Real.exp (L * s) := hf.2.2 s (x, w)
        _ ≤ r * B := mul_le_mul hdr
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL.le))
            (Real.exp_pos _).le hr.le
    have htri : |f s (x, w) - M w| ≤ |f s (x, w) - N w| + |N w - M w| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (f s (x, w) - N w) (N w - M w)
    calc ang w ^ q * |f s (x, w) - M w|
        ≤ ang w ^ q * (|f s (x, w) - N w| + |N w - M w|) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (ang_pos w).le _)
      _ = ang w ^ q * |f s (x, w) - N w| + ang w ^ q * |N w - M w| := mul_add _ _ _
      _ ≤ r * B + r := add_le_add h1 (hclose w)
      _ ≤ ρ := hr_sum
  let Φ (f : ℝ → NearPhase → ℝ) (t : ℝ) (z : NearPhase) : ℝ :=
    if t ∈ Icc (0 : ℝ) T then
      nearDuh (D z.2) (f0 (v_shift3D (-t) z))
        (fun s => nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2) t
    else N z.2
  have hdrive_meas {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f)) :
      Measurable (fun p : ℝ × NearPhase =>
        nearDrive D (fun w => f p.1 (p.2.1, w)) p.2.2) := by
    exact (near_Q_meas hf).add ((hDm.comp measurable_snd.snd).mul hf)
  have haccum_int {f : ℝ → NearPhase → ℝ} (hf : NearTube q L d N f)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : NearPhase) :
      IntegrableOn
        (nearAccum (D z.2)
          (fun s => nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2))
        (Ioc 0 t) volume := by
    have hPm : Measurable (fun s : ℝ =>
        nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2) := by
      have hcomp : Measurable (fun s : ℝ => (s, v_shift3D (s - t) z)) :=
        measurable_id.prodMk (v_near_shift3D_meas.comp
          ((measurable_id.sub measurable_const).prodMk measurable_const))
      have hEq : (fun s : ℝ => nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2) =
          (fun p : ℝ × NearPhase => nearDrive D (fun w => f p.1 (p.2.1, w)) p.2.2) ∘
            (fun s : ℝ => (s, v_shift3D (s - t) z)) := by
        funext s; rfl
      rw [hEq]
      exact (hdrive_meas hf.1).comp hcomp
    have hAm : Measurable (nearAccum (D z.2)
        (fun s => nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2)) :=
      ((measurable_const.mul measurable_id).exp).mul hPm
    let M0 := Real.exp (D z.2 * T) *
      (|D z.2 * N z.2| + ang z.2 ^ (-q) * (α * (d * B) * (D z.2 + L)))
    refine (integrableOn_const (C := M0) (by simp)).mono' hAm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hdiff : NearVBound q (d * Real.exp (L * s))
        (fun w => f s ((v_shift3D (s - t) z).1, w) - N w) :=
      ⟨(hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub hNm,
        fun w => hf.2.2 s ((v_shift3D (s - t) z).1, w)⟩
    have hlip := hDlip (fun w => f s ((v_shift3D (s - t) z).1, w)) N (d * Real.exp (L * s))
      (mul_nonneg hd0.le (Real.exp_pos _).le)
      (htube_close hf hsT _) hN_close hdiff z.2
    rw [hN_drive] at hlip
    have ha := ang_pos z.2
    have hsub_le : |nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2 - D z.2 * N z.2| ≤
        ang z.2 ^ (-q) * (α * (d * B) * (D z.2 + L)) := by
      have hle1 : α * (d * Real.exp (L * s)) * (D z.2 + L) ≤ α * (d * B) * (D z.2 + L) := by
        have h1 : Real.exp (L * s) ≤ B :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT.2 hL.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hd0.le) hα)
          (add_nonneg (hD z.2) hL.le)
      calc |nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2 - D z.2 * N z.2|
          = ang z.2 ^ (-q) * (ang z.2 ^ q *
              |nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2 - D z.2 * N z.2|) := by
            rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ ang z.2 ^ (-q) * (α * (d * B) * (D z.2 + L)) :=
            mul_le_mul_of_nonneg_left (hlip.trans hle1) (Real.rpow_nonneg ha.le _)
    have hPabs : |nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2| ≤
        |D z.2 * N z.2| + ang z.2 ^ (-q) * (α * (d * B) * (D z.2 + L)) := by
      have htri := abs_add_le
        (nearDrive D (fun w => f s ((v_shift3D (s - t) z).1, w)) z.2 - D z.2 * N z.2)
        (D z.2 * N z.2)
      rw [sub_add_cancel] at htri
      linarith
    unfold nearAccum
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT.2 (hD z.2)))
      hPabs (abs_nonneg _) (Real.exp_pos _).le
  have hΦ_meas {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f)) :
      Measurable (Function.uncurry (Φ f)) := by
    let G (p : (ℝ × NearPhase) × ℝ) : ℝ :=
      if 0 < p.2 ∧ p.2 ≤ p.1.1 then
        Real.exp (D p.1.2.2 * p.2) *
          nearDrive D (fun w => f p.2 ((v_shift3D (p.2 - p.1.1) p.1.2).1, w)) p.1.2.2
      else 0
    have hGm : Measurable G := by
      have hset : MeasurableSet {p : (ℝ × NearPhase) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
      have hcomp : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
          (p.2, v_shift3D (p.2 - p.1.1) p.1.2)) :=
        measurable_snd.prodMk (v_near_shift3D_meas.comp
          ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))
      have hval : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
          Real.exp (D p.1.2.2 * p.2) *
            nearDrive D (fun w => f p.2 ((v_shift3D (p.2 - p.1.1) p.1.2).1, w)) p.1.2.2) := by
        have hEq : (fun p : (ℝ × NearPhase) × ℝ =>
            nearDrive D (fun w => f p.2 ((v_shift3D (p.2 - p.1.1) p.1.2).1, w)) p.1.2.2) =
            (fun q : ℝ × NearPhase => nearDrive D (fun w => f q.1 (q.2.1, w)) q.2.2) ∘
              (fun p : (ℝ × NearPhase) × ℝ => (p.2, v_shift3D (p.2 - p.1.1) p.1.2)) := by
          funext p; rfl
        have h1 : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
            nearDrive D (fun w => f p.2 ((v_shift3D (p.2 - p.1.1) p.1.2).1, w)) p.1.2.2) := by
          rw [hEq]; exact (hdrive_meas hf).comp hcomp
        exact (((hDm.comp measurable_fst.snd.snd).mul measurable_snd).exp).mul h1
      exact Measurable.ite hset hval measurable_const
    have hIm : Measurable (fun p : ℝ × NearPhase => ∫ s : ℝ, G (p, s)) :=
      (hGm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have hIeq (p : ℝ × NearPhase) :
        (∫ s in Ioc (0 : ℝ) p.1,
          nearAccum (D p.2.2)
            (fun s => nearDrive D (fun w => f s ((v_shift3D (s - p.1) p.2).1, w)) p.2.2) s) =
        ∫ s : ℝ, G (p, s) := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; funext s
      by_cases hs : s ∈ Ioc (0 : ℝ) p.1
      · simp [Set.indicator_of_mem hs, G, hs.1, hs.2, nearAccum]
      · simp only [Set.indicator_of_notMem hs, G]
        rw [if_neg]; exact fun h => hs ⟨h.1, h.2⟩
    have hmain : Measurable (fun p : ℝ × NearPhase =>
        nearDuh (D p.2.2) (f0 (v_shift3D (-p.1) p.2))
          (fun s => nearDrive D (fun w => f s ((v_shift3D (s - p.1) p.2).1, w)) p.2.2) p.1) := by
      unfold nearDuh
      simp_rw [hIeq]
      exact ((((hDm.comp measurable_snd.snd).neg).mul measurable_fst).exp).mul
        ((hf0m.comp (v_near_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd))).add hIm)
    have hcond : MeasurableSet {p : ℝ × NearPhase | p.1 ∈ Icc (0 : ℝ) T} :=
      measurableSet_Icc.preimage measurable_fst
    exact Measurable.ite hcond hmain (hNm.comp measurable_snd.snd)
  have hΦ_map (f : ℝ → NearPhase → ℝ) (hf : NearTube q L d N f) :
      NearTube q L d N (Φ f) := by
    refine ⟨hΦ_meas hf.1, ?_, ?_⟩
    · intro t z
      unfold Φ
      split_ifs with ht
      · unfold nearDuh
        refine mul_nonneg (Real.exp_pos _).le (add_nonneg (han _) ?_)
        refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact mul_nonneg (Real.exp_pos _).le
          (hDpos _ (htube_close hf hsT _) (fun w => hf.2.1 s _) z.2)
      · exact hNnn z.2
    · intro t z
      unfold Φ
      split_ifs with ht
      · dsimp only
        have hNconst := near_duh_const (D z.2) (N z.2) t ht.1
        rw [← hNconst]
        have hi := haccum_int hf ht z
        have hj : IntegrableOn (nearAccum (D z.2) (fun _ => D z.2 * N z.2)) (Ioc 0 t) volume :=
          (show Continuous (nearAccum (D z.2) (fun _ => D z.2 * N z.2)) by
            unfold nearAccum; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        refine near_duh_estimate ht.1 (Real.rpow_nonneg (ang_pos z.2).le _) hi hj
          (hf0_dist (v_shift3D (-t) z)) ?_
        intro s hs
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hdiff : NearVBound q (d * Real.exp (L * s))
            (fun w => f s ((v_shift3D (s - t) z).1, w) - N w) :=
          ⟨(hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub hNm,
            fun w => hf.2.2 s ((v_shift3D (s - t) z).1, w)⟩
        have hlip := hDlip (fun w => f s ((v_shift3D (s - t) z).1, w)) N (d * Real.exp (L * s))
          (mul_nonneg hd0.le (Real.exp_pos _).le)
          (htube_close hf hsT _) hN_close hdiff z.2
        rw [hN_drive] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (mul_nonneg hd0.le (Real.exp_pos _).le) hα1.le)
          (add_nonneg (hD z.2) hL.le))
      · rw [sub_self, abs_zero, mul_zero]
        exact mul_nonneg hd0.le (Real.exp_pos _).le
  have hΦ_contract (f g : ℝ → NearPhase → ℝ) (hf : NearTube q L d N f)
      (hg : NearTube q L d N g) (A : ℝ) (hA : 0 ≤ A) (hfg : NearDistance q L A f g) :
      NearDistance q L (α * A) (Φ f) (Φ g) := by
    intro t z
    unfold Φ
    split_ifs with ht
    · refine near_duh_estimate ht.1 (Real.rpow_nonneg (ang_pos z.2).le _)
        (haccum_int hf ht z) (haccum_int hg ht z)
        (by rw [sub_self, abs_zero, mul_zero]; exact mul_nonneg hα hA) ?_
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have hdiff : NearVBound q (A * Real.exp (L * s))
          (fun w => f s ((v_shift3D (s - t) z).1, w) - g s ((v_shift3D (s - t) z).1, w)) :=
        ⟨(hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
            (hg.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))),
          fun w => hfg s ((v_shift3D (s - t) z).1, w)⟩
      have hlip := hDlip (fun w => f s ((v_shift3D (s - t) z).1, w))
        (fun w => g s ((v_shift3D (s - t) z).1, w)) (A * Real.exp (L * s))
        (mul_nonneg hA (Real.exp_pos _).le)
        (htube_close hf hsT _) (htube_close hg hsT _) hdiff z.2
      calc ang z.2 ^ q * _
          ≤ α * (A * Real.exp (L * s)) * (D z.2 + L) := hlip
        _ = α * A * Real.exp (L * s) * (D z.2 + L) := by ring
    · rw [sub_self, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hα hA) (Real.exp_pos _).le
  obtain ⟨f, hft, hfix⟩ := near_tube_fixed hd0.le hα hα1 N hNm hNnn Φ hΦ_map hΦ_contract
  let h : ℝ → NearPhase → ℝ := fun t z => (f t z - N z.2) / d
  have hhm : Measurable (Function.uncurry h) :=
    (hft.1.sub (hNm.comp measurable_snd.snd)).div_const d
  have hstate (t : ℝ) (z : NearPhase) : nearState N d (h t) z = f t z := by
    unfold nearState h
    rw [mul_div_cancel₀ _ hd0.ne']
    ring
  have hf0_eq : f 0 = f0 := by
    funext z
    have h1 : f 0 z = Φ f 0 z := (congrFun (congrFun hfix 0) z).symm
    rw [h1]
    unfold Φ
    rw [if_pos ⟨le_rfl, hT.le⟩]
    unfold nearDuh
    simp [v_near_shift_zero]
  have hh0 : h 0 = a := by
    funext z
    unfold h
    rw [hf0_eq]
    unfold f0 nearState
    field_simp [hd0.ne']
    ring
  have hhb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z : NearPhase) :
      ang z.2 ^ q * |h s z| ≤ B := by
    unfold h
    rw [abs_div, abs_of_pos hd0, ← mul_div_assoc, div_le_iff₀ hd0]
    calc ang z.2 ^ q * |f s z - N z.2|
        ≤ d * Real.exp (L * s) := hft.2.2 s z
      _ ≤ d * B := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL.le)) hd0.le
      _ = B * d := by ring
  have hfchar (z : NearPhase) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : v_NearChar f z s := by
    let P : ℝ → ℝ := fun r => nearDrive D (fun w => f r ((v_shift3D r z).1, w)) z.2
    have hshift_eq (r : ℝ) : v_shift3D (r - s) (v_shift3D s z) = v_shift3D r z := by
      rw [v_near_shift_add, show s + (r - s) = r by ring]
    have hshift0 : v_shift3D (-s) (v_shift3D s z) = z := by
      rw [v_near_shift_add, add_neg_cancel, v_near_shift_zero]
    have hP_int : IntervalIntegrable (nearAccum (D z.2) P) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      have h1 : IntegrableOn
          (nearAccum (D z.2)
            (fun r => nearDrive D (fun w => f r ((v_shift3D (r - s) (v_shift3D s z)).1, w)) z.2))
          (Ioc 0 s) volume := haccum_int hft hs (v_shift3D s z)
      have hPeq : (fun r => nearDrive D (fun w => f r ((v_shift3D (r - s) (v_shift3D s z)).1, w))
          z.2) = P := by
        funext r; unfold P; rw [hshift_eq]
      rwa [hPeq] at h1
    have hduh_eq (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) s) :
        nearDuh (D z.2) (f0 z) P r = f r (v_shift3D r z) := by
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr'.1, hr'.2.trans hs.2⟩
      have h1 : f r (v_shift3D r z) = Φ f r (v_shift3D r z) :=
        (congrFun (congrFun hfix r) (v_shift3D r z)).symm
      rw [h1]
      unfold Φ
      rw [if_pos hrT]
      have h0' : v_shift3D (-r) (v_shift3D r z) = z := by
        rw [v_near_shift_add, add_neg_cancel, v_near_shift_zero]
      have hsub' (u' : ℝ) : v_shift3D (u' - r) (v_shift3D r z) = v_shift3D u' z := by
        rw [v_near_shift_add, show r + (u' - r) = u' by ring]
      simp only [h0', hsub']
      rfl
    have hac := near_duh_ac (a := f0 z) hs.1 hP_int
    rw [hduh_eq s ⟨hs.1, le_rfl⟩] at hac
    have hsrc_eq (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) s) :
        P r - D z.2 * nearDuh (D z.2) (f0 z) P r = v_nearSource f z r := by
      rw [hduh_eq r hr']
      have hpair : ((v_shift3D r z).1, z.2) = v_shift3D r z := Prod.ext rfl rfl
      unfold P nearDrive v_nearSource
      dsimp only
      rw [hpair]
      ring
    have hS_int : IntervalIntegrable (v_nearSource f z) volume 0 s := by
      have hP_int0 : IntervalIntegrable P volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
        have h1 := hP_int.1
        have hcont : Continuous (fun r : ℝ => Real.exp (-D z.2 * r)) := by fun_prop
        have h2 : IntegrableOn (fun r => Real.exp (-D z.2 * r) * nearAccum (D z.2) P r)
            (Ioc 0 s) volume := by
          refine h1.norm.mono' (hcont.aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp (-D z.2 * r) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [hD z.2, hr.1]
          exact mul_le_of_le_one_left (norm_nonneg (nearAccum (D z.2) P r)) hexp
        have h3 : (fun r => Real.exp (-D z.2 * r) * nearAccum (D z.2) P r) = P := by
          funext r; unfold nearAccum
          rw [← mul_assoc, ← Real.exp_add, show -D z.2 * r + D z.2 * r = 0 by ring,
            Real.exp_zero, one_mul]
        rwa [h3] at h2
      have hf_int0 : IntervalIntegrable (fun r => D z.2 * f r (v_shift3D r z)) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
        have hfm_r : Measurable (fun r : ℝ => D z.2 * f r (v_shift3D r z)) :=
          measurable_const.mul (hft.1.comp (measurable_id.prodMk
            (v_near_shift3D_meas.comp (measurable_id.prodMk measurable_const))))
        let M1 := |D z.2| * (N z.2 + ang z.2 ^ (-q) * (d * B))
        refine (integrableOn_const (C := M1) (by simp)).mono' hfm_r.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr'.1.le, hr'.2.trans hs.2⟩
        have hfb := hft.2.2 r (v_shift3D r z)
        have ha := ang_pos z.2
        have hfr : |f r (v_shift3D r z)| ≤ N z.2 + ang z.2 ^ (-q) * (d * B) := by
          have htri := abs_add_le (f r (v_shift3D r z) - N z.2) (N z.2)
          rw [sub_add_cancel, abs_of_nonneg (hNnn z.2)] at htri
          have hle1 : |f r (v_shift3D r z) - N z.2| ≤ ang z.2 ^ (-q) * (d * B) := by
            calc |f r (v_shift3D r z) - N z.2|
                = ang z.2 ^ (-q) * (ang z.2 ^ q * |f r (v_shift3D r z) - N z.2|) := by
                  rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
              _ ≤ ang z.2 ^ (-q) * (d * Real.exp (L * r)) :=
                  mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg ha.le _)
              _ ≤ ang z.2 ^ (-q) * (d * B) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrT.2 hL.le)) hd0.le)
                    (Real.rpow_nonneg ha.le _)
          linarith
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hfr (abs_nonneg _)
      have hsub := hP_int0.sub hf_int0
      refine hsub.congr fun r _ => ?_
      have hpair : ((v_shift3D r z).1, z.2) = v_shift3D r z := Prod.ext rfl rfl
      unfold P nearDrive v_nearSource
      dsimp only
      rw [hpair]
      ring
    refine ⟨hS_int, ?_⟩
    have hcongr : (∫ r in (0 : ℝ)..s, (P r - D z.2 * nearDuh (D z.2) (f0 z) P r)) =
        ∫ r in (0 : ℝ)..s, v_nearSource f z r := by
      refine intervalIntegral.integral_congr fun r hr' => ?_
      rw [Set.uIcc_of_le hs.1] at hr'
      exact hsrc_eq r hr'
    rw [hcongr, ← hf0_eq] at hac
    exact hac
  have hKN : 0 ≤ nearEnvelope q (m, b, θ) :=
    (mul_pos (nearPref_pos (p := (m, b, θ)) hm hθ) (Real.exp_pos _)).le
  let Cf := nearEnvelope q (m, b, θ) + d * B
  have hCf : 0 ≤ Cf := add_nonneg hKN (mul_nonneg hd0.le hB0.le)
  have hfbd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z : NearPhase) :
      ang z.2 ^ q * |f s z| ≤ Cf := by
    have htri : |f s z| ≤ |f s z - N z.2| + |N z.2| := by
      simpa only [sub_add_cancel] using abs_add_le (f s z - N z.2) (N z.2)
    have hNbd : ang z.2 ^ q * |N z.2| ≤ nearEnvelope q (m, b, θ) := by
      rw [abs_of_pos (maxwellian_pos hm hθ b z.2)]
      exact near_envelope_bound (by linarith : 0 ≤ q) (p := (m, b, θ)) hm hθ z.2
    have hdist : ang z.2 ^ q * |f s z - N z.2| ≤ d * B :=
      (hft.2.2 s z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL.le)) hd0.le)
    calc ang z.2 ^ q * |f s z|
        ≤ ang z.2 ^ q * (|f s z - N z.2| + |N z.2|) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (ang_pos z.2).le _)
      _ = ang z.2 ^ q * |f s z - N z.2| + ang z.2 ^ q * |N z.2| := mul_add _ _ _
      _ ≤ d * B + nearEnvelope q (m, b, θ) := add_le_add hdist hNbd
      _ = Cf := by unfold Cf; ring
  have hmom0 : HasMoments3D (f 0) m b θ :=
    (near_state_moments hq (by norm_num : (0 : ℝ) ≤ 1) hm hθ d (h 0)
      (by rw [hh0]; exact ha) (by rw [hh0]; exact hab) (f 0)
      (Eventually.of_forall fun z => (hstate 0 z).symm)).mpr (Or.inr (by rw [hh0]; exact haz))
  have hmomT : HasMoments3D (f T) m b θ := by
    refine ⟨hm, hθ, ?_, ?_, ?_⟩
    · have h1 := v_near_moment_conserved hq hT hCf hZ4 hft.1
        (fun s _ z => hft.2.1 s z) hfbd hfchar
        (fun _ => (1 : ℝ)) measurable_const
        (fun v => by rw [abs_one]; exact one_le_pow₀ (one_le_ang v))
        (fun _ _ _ => by ring)
      simp only [one_mul] at h1
      exact h1.trans hmom0.eq_mass
    · have hcoord (i : Fin 3) :
          (∫ z : NearPhase, z.2 i * f T z) = ∫ z : NearPhase, z.2 i * f 0 z :=
        v_near_moment_conserved hq hT hCf hZ4 hft.1
          (fun s _ z => hft.2.1 s z) hfbd hfchar
          (fun v => v i) (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
          (fun v => by
            have h1 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
            have h2 : ‖v‖ ≤ ang v := norm_le_ang v
            have h3 : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
            linarith)
          (fun v w σ => by
            have hv : (vPost v w σ.1 + wPost v w σ.1) i = (v + w) i := by
              unfold vPost wPost
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            simpa only [PiLp.add_apply] using hv.symm)
      have hm_int (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
          Integrable (fun z : NearPhase => f t z • z.2) := by
        obtain ⟨hWi, _⟩ := near_lift_integral nearWeight
          (by unfold nearWeight; fun_prop) nearWeight_integrable
        refine (hWi.const_mul Cf).mono'
          ((hft.1.comp (measurable_const.prodMk measurable_id)).smul measurable_snd).aestronglyMeasurable ?_
        filter_upwards with z
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖z.2‖ ≤ ang z.2 ^ 2 := by nlinarith [norm_le_ang z.2, one_le_ang z.2]
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
          (near_perturbation_weight hq hCf z.2 (f t z) (hfbd t ht z))
      have heq : momentum3D (f T) = momentum3D (f 0) := by
        ext i
        unfold momentum3D
        let L_i : Vec3 →L[ℝ] ℝ := innerSL ℝ (stdBasis i)
        have hL_eval (w : Vec3) : L_i w = w i := inner_stdBasis_left i w
        rw [← hL_eval, ← hL_eval,
            ← L_i.integral_comp_comm (hm_int T ⟨hT.le, le_rfl⟩),
            ← L_i.integral_comp_comm (hm_int 0 ⟨le_rfl, hT.le⟩)]
        have hrew (t : ℝ) : (fun z : NearPhase => L_i (f t z • z.2)) =
            fun z => z.2 i * f t z := by
          funext z; rw [map_smul, smul_eq_mul, hL_eval, mul_comm]
        rw [hrew T, hrew 0]
        exact hcoord i
      exact heq.trans hmom0.eq_momentum
    · have h1 := v_near_moment_conserved hq hT hCf hZ4 hft.1
        (fun s _ z => hft.2.1 s z) hfbd hfchar
        (fun v => ‖v‖ ^ 2) (continuous_norm.pow 2).measurable
        (fun v => by rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith)
        (fun v w σ => (norm_sq_vPost_add_wPost v w σ).symm)
      exact h1.trans hmom0.eq_energy
  have hhT : NearZeroMoments (h T) := by
    have hiff := (near_state_moments hq hB0.le hm hθ d (h T)
      (hhm.comp (measurable_const.prodMk measurable_id)) (hhb T ⟨hT.le, le_rfl⟩)
      (f T) (Eventually.of_forall fun z => (hstate T z).symm)).mp hmomT
    exact hiff.resolve_left hd0.ne'
  refine ⟨h, hhm, hh0, hhT, hhb, fun s _ z => by rw [hstate]; exact hft.2.1 s z, ?_⟩
  intro z s hs
  have heq : (fun r => nearState N d (h r)) = f := by
    funext r y; exact hstate r y
  rw [heq]
  exact hfchar z s hs

private lemma v_near_profile_linearize
    {q T B K C r d m θ : ℝ} {b : Vec3}
    (hq : 6 < q) (hB : 1 ≤ B) (hK : 0 ≤ K) (hr : 0 < r)
    (hd : d ∈ Ioc (0 : ℝ) r)
    {M : Vec3 → ℝ} (hM : NearVBound q K M)
    (hcoeff : ∀ v : Vec3,
      ang v ^ q * (Qplus (nearTail q) (nearTail q) v +
        nearTail q v * nu (nearTail q) v) ≤ C * ang v)
    (hclose : ∀ v, ang v ^ q * |maxwellian m b θ v - M v| ≤ r)
    {a : NearPhase → ℝ} {h : ℝ → NearPhase → ℝ}
    (hp : v_NearBoundedProfile q T B d (maxwellian m b θ) a h)
    (z : NearPhase) :
    ∃ S : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) T,
        IntervalIntegrable S volume 0 s ∧
        h s (v_shift3D s z) = h 0 z + ∫ t in (0 : ℝ)..s, S t) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        ang z.2 ^ q *
          |S s - 2 * Qbilin M (fun w => h s ((v_shift3D s z).1, w)) z.2| ≤
          (2 * B * ((1 + B) * r) * C) * ang z.2) := by
  let N := maxwellian m b θ
  let g : ℝ → NearPhase → ℝ := fun s => nearState N d (h s)
  let S : ℝ → ℝ := fun t => v_nearSource g z t / d
  have hd0 : 0 < d := hd.1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hNm : Measurable N := by unfold N maxwellian; fun_prop
  have hMm := hM.1
  have hhm := hp.1
  have hhb := hp.2.2.2.1
  have hchar : ∀ s ∈ Icc (0 : ℝ) T, v_NearChar g z s := hp.2.2.2.2.2 z
  refine ⟨S, ?_, ?_⟩
  · intro s hs
    obtain ⟨hi, he⟩ := hchar s hs
    refine ⟨hi.div_const d, ?_⟩
    have he' : N z.2 + d * h s (v_shift3D s z) =
        N z.2 + d * h 0 z + ∫ t in (0 : ℝ)..s, v_nearSource g z t := he
    have hi' : (∫ t in (0 : ℝ)..s, S t) =
        (∫ t in (0 : ℝ)..s, v_nearSource g z t) / d := by
      unfold S
      rw [intervalIntegral.integral_div]
    rw [hi']
    apply mul_left_cancel₀ hd0.ne'
    rw [mul_add, mul_div_cancel₀ _ hd0.ne']
    linarith only [he']
  · intro s hs
    let x := (v_shift3D s z).1
    let H : Vec3 → ℝ := fun w => h s (x, w)
    let F : Vec3 → ℝ := fun w => g s (x, w)
    let D := (1 + B) * r
    have hD : 0 ≤ D := mul_nonneg (add_nonneg zero_le_one hB0) hr.le
    have hH : NearVBound q B H := by
      refine ⟨?_, fun w => hhb s hs (x, w)⟩
      exact hhm.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have he (w : Vec3) : F w = N w + d * H w := rfl
    have hG : NearVBound q D (fun w => N w - M w) := by
      refine ⟨hNm.sub hMm, fun w => (hclose w).trans ?_⟩
      exact le_mul_of_one_le_left hr.le (le_add_of_nonneg_right hB0)
    have hF : NearVBound q D (fun w => F w - M w) := by
      have hFm : Measurable F := hNm.add (measurable_const.mul hH.1)
      refine ⟨hFm.sub hMm, fun w => ?_⟩
      have hw := Real.rpow_nonneg (ang_pos w).le q
      have htri : |F w - M w| ≤ |N w - M w| + d * |H w| := by
        have ht := abs_add_le (N w - M w) (d * H w)
        rw [abs_mul, abs_of_pos hd0] at ht
        rw [he, add_sub_right_comm]
        exact ht
      calc
        _ ≤ ang w ^ q * (|N w - M w| + d * |H w|) :=
          mul_le_mul_of_nonneg_left htri hw
        _ = ang w ^ q * |N w - M w| + d * (ang w ^ q * |H w|) := by ring
        _ ≤ r + r * B := add_le_add (hclose w)
          (mul_le_mul hd.2 (hH.2 w) (mul_nonneg hw (abs_nonneg _)) hr.le)
        _ = D := by unfold D; ring
    have hres := near_residual_bound hq hB0 hD hK hd0 hM hF hG hH he hcoeff z.2
    have hzero : Q N z.2 = 0 := Q_maxwellian_eq_zero m θ b z.2
    rw [hzero, sub_zero] at hres
    exact hres

end BoltzmannRelaxation.PartII
