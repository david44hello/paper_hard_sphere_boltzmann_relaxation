-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.StretchBase
import all BoltzmannRelaxation.Proofs.StretchBase
import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

private def stretchShift (c : Stretch) (s : ℝ) (q : ℝ × Torus3 × Vec3) :
    ℝ × Torus3 × Vec3 :=
  (q.1 - s, @v_shift3D c (-s) q.2)

private lemma stretchShift_mp (c : Stretch) (s : ℝ) :
    MeasurePreserving (stretchShift c s)
      (volume : Measure (ℝ × Torus3 × Vec3)) volume :=
  (measurePreserving_sub_right (volume : Measure ℝ) s).prod (@v_core_shift3D_mp c (-s))

private lemma stretchShift_cont (c : Stretch) (s : ℝ) :
    Continuous (stretchShift c s) :=
  (continuous_fst.sub continuous_const).prodMk
    ((@v_c_shift_cont c).comp (continuous_const.prodMk continuous_snd))

private lemma stretch_test_compact {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun k => (a k).factor) atTop (𝓝 b.factor))
    (s : ℝ) {g : ℝ × Torus3 × Vec3 → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun k => eLpNorm
      (fun q : ℝ × Torus3 × Vec3 =>
        g (stretchShift (a k) s q) - g (stretchShift b s q))
      2 volume) atTop (𝓝 0) := by
  have hK : IsCompact (tsupport g) := hg_supp
  let Kt : Set ℝ := (fun t => t + s) '' (Prod.fst '' tsupport g)
  let Kv : Set Vec3 := (fun q : ℝ × Torus3 × Vec3 => q.2.2) '' tsupport g
  let S : Set (ℝ × Torus3 × Vec3) := Kt ×ˢ ((Set.univ : Set Torus3) ×ˢ Kv)
  have hKt : IsCompact Kt :=
    (hK.image continuous_fst).image (continuous_id.add continuous_const)
  have hKv : IsCompact Kv :=
    hK.image (continuous_snd.comp continuous_snd)
  have hS : IsCompact S := hKt.prod (isCompact_univ.prod hKv)
  have hzero : ∀ (c : Stretch) (q : ℝ × Torus3 × Vec3),
      q ∉ S → g (stretchShift c s q) = 0 := by
    intro c q hq
    by_contra hne
    apply hq
    have hmem : stretchShift c s q ∈ tsupport g := subset_tsupport g hne
    refine ⟨?_, ⟨mem_univ _, ?_⟩⟩
    · exact ⟨q.1 - s, ⟨stretchShift c s q, hmem, rfl⟩, sub_add_cancel q.1 s⟩
    · exact ⟨stretchShift c s q, hmem, rfl⟩
  let F : ℝ × (ℝ × Torus3 × Vec3) → ℝ := fun p =>
    g (p.2.1 - s,
      (fun i => p.2.2.1 i + (((-s) * ((if i = 0 then (1 : ℝ) else p.1) * p.2.2.2 i) : ℝ) : Torus1),
       p.2.2.2)) -
    g (stretchShift b s p.2)
  have hF_cont : Continuous F := by
    dsimp only [F]
    refine (hg_cont.comp ?_).sub (hg_cont.comp ((stretchShift_cont b s).comp continuous_snd))
    refine ((continuous_fst.comp continuous_snd).sub continuous_const).prodMk ?_
    refine (continuous_pi fun i => ?_).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hmi : Continuous (fun p : ℝ × (ℝ × Torus3 × Vec3) => if i = 0 then (1 : ℝ) else p.1) := by
      split_ifs
      · exact continuous_const
      · exact continuous_fst
    have hcoord_v : Continuous (fun v : Vec3 => v i) := by
      have h := Continuous.inner (𝕜 := ℝ) (f := fun _ : Vec3 => stdBasis i) (g := id)
        continuous_const continuous_id
      simpa only [id_eq, inner_stdBasis_left] using h
    have hcoord : Continuous (fun p : ℝ × (ℝ × Torus3 × Vec3) => p.2.2.2 i) :=
      hcoord_v.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have htor : Continuous (fun p : ℝ × (ℝ × Torus3 × Vec3) => p.2.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact htor.add ((AddCircle.continuous_mk' (1:ℝ)).comp
      (continuous_const.mul (hmi.mul hcoord)))
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let C : ℝ≥0∞ := (volume : Measure (ℝ × Torus3 × Vec3)) S ^ (1 / (2 : ℝ≥0∞).toReal)
  have hpow_nonneg : (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal :=
    div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hC_ne_top : C ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hpow_nonneg hS.measure_lt_top.ne).ne
  let d : ℝ := if δ = ⊤ then 1 else δ.toReal
  have hd_pos : 0 < d := by
    dsimp [d]
    split_ifs with h
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hδ.ne' h
  have hd_le : ENNReal.ofReal d ≤ δ := by
    dsimp [d]
    split_ifs with h
    · subst h; exact le_top
    · rw [ENNReal.ofReal_toReal h]
  let ε : ℝ := d / (C.toReal + 1)
  have hC_nonneg : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hε : 0 < ε := div_pos hd_pos (by linarith)
  have hεC_le : ENNReal.ofReal ε * C ≤ δ := by
    rw [← ENNReal.ofReal_toReal hC_ne_top, ← ENNReal.ofReal_mul hε.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hd_le
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < C.toReal + 1)]
    nlinarith
  have hsub : ({b.factor} : Set ℝ) ×ˢ S ⊆ {p | |F p| < ε} := by
    rintro ⟨r, q⟩ ⟨hr, _⟩
    simp only [mem_singleton_iff] at hr
    subst hr
    have hzeroF : F (b.factor, q) = 0 := by
      simp [F, stretchShift, v_shift3D, multiplier]
    simpa [hzeroF] using hε
  obtain ⟨U, V, hU, _hV, hbU, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS (isOpen_lt hF_cont.abs continuous_const) hsub
  have hev : ∀ᶠ k in atTop, (a k).factor ∈ U :=
    ha.eventually (hU.mem_nhds (hbU (mem_singleton b.factor)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk => ?_⟩
  have hbound : ∀ q : ℝ × Torus3 × Vec3,
      ‖g (stretchShift (a k) s q) - g (stretchShift b s q)‖ ≤
        S.indicator (fun _ => ε) q := by
    intro q
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs]
      have hmem : ((a k).factor, q) ∈ U ×ˢ V := ⟨hN k hk, hSV hq⟩
      have hlt : |F ((a k).factor, q)| < ε := hUV hmem
      have hFeq : F ((a k).factor, q) =
          g (stretchShift (a k) s q) - g (stretchShift b s q) := by
        simp [F, stretchShift, v_shift3D, multiplier]
      rw [hFeq] at hlt
      exact hlt.le
    · simp [hq, hzero (a k) q hq, hzero b q hq]
  have hind_le :
      eLpNorm (S.indicator (fun _ => ε)) 2 volume ≤ ENNReal.ofReal ε * C := by
    have h1 : eLpNorm (S.indicator (fun _ => ε)) 2 volume ≤ ‖ε‖ₑ * C := by
      dsimp [C]
      exact eLpNorm_indicator_const_le ε _ hS.measurableSet.nullMeasurableSet
    have h2 : ‖ε‖ₑ = ENNReal.ofReal ε := by
      exact Real.enorm_of_nonneg hε.le
    rwa [h2] at h1
  have hm : Continuous (fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) :=
    (hg_cont.comp (stretchShift_cont (a k) s)).sub (hg_cont.comp (stretchShift_cont b s))
  exact ((eLpNorm_mono_real hm.aestronglyMeasurable hbound).trans hind_le).trans hεC_le

lemma stretch_test {a : ℕ → Stretch} {b : Stretch}
    (ha : Tendsto (fun k => (a k).factor) atTop (𝓝 b.factor))
    (s : ℝ) (ψ : ℝ × Torus3 × Vec3 → ℝ) (hψ : MemLp ψ 2 (volume : Measure (ℝ × Torus3 × Vec3))) :
    Tendsto (fun k => eLpNorm
      (fun q : ℝ × Torus3 × Vec3 =>
        ψ (q.1 - s,@v_shift3D (a k) (-s) q.2) - ψ (q.1 - s,@v_shift3D b (-s) q.2))
      2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let d : ℝ := if δ = ⊤ then 1 else δ.toReal
  have hd_pos : 0 < d := by
    dsimp [d]
    split_ifs with h
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hδ.ne' h
  have hd_le : ENNReal.ofReal d ≤ δ := by
    dsimp [d]
    split_ifs with h
    · subst h; exact le_top
    · rw [ENNReal.ofReal_toReal h]
  let ε : ℝ := d / 3
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos hd_pos (by norm_num)
  have h3ε : ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε ≤ δ := by
    have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add hε.le hε.le,
        ← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le]
      congr 1
      dsimp [ε]
      ring
    rw [hsum]
    exact hd_le
  letI : Measure.Regular (volume : Measure (ℝ × Torus3 × Vec3)) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    hψ.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ENNReal.ofReal_pos.mpr hε).ne'
  have hg_tendsto := stretch_test_compact ha s hg_cont hg_supp
  rw [ENNReal.tendsto_atTop_zero] at hg_tendsto
  obtain ⟨N, hN⟩ := hg_tendsto (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have hψg_meas : AEStronglyMeasurable (ψ - g) volume :=
    hψ.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable
  refine ⟨N, fun k hk => ?_⟩
  have hdecomp :
      (fun q : ℝ × Torus3 × Vec3 =>
        ψ (q.1 - s, @v_shift3D (a k) (-s) q.2) - ψ (q.1 - s, @v_shift3D b (-s) q.2)) =
      ((ψ - g) ∘ stretchShift (a k) s +
        fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) -
      (ψ - g) ∘ stretchShift b s := by
    ext q
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, stretchShift]
    ring
  have h1 :
      eLpNorm (((ψ - g) ∘ stretchShift (a k) s +
        fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) -
        (ψ - g) ∘ stretchShift b s) 2 volume ≤
      eLpNorm ((ψ - g) ∘ stretchShift (a k) s +
        fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) 2 volume +
      eLpNorm ((ψ - g) ∘ stretchShift b s) 2 volume :=
    eLpNorm_sub_le (by norm_num)
  have h2 :
      eLpNorm ((ψ - g) ∘ stretchShift (a k) s +
        fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) 2 volume ≤
      eLpNorm ((ψ - g) ∘ stretchShift (a k) s) 2 volume +
      eLpNorm (fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) 2 volume :=
    eLpNorm_add_le (by norm_num)
  have heq_ak :
      eLpNorm ((ψ - g) ∘ stretchShift (a k) s) 2 volume = eLpNorm (ψ - g) 2 volume :=
    eLpNorm_comp_measurePreserving hψg_meas (stretchShift_mp (a k) s)
  have heq_b :
      eLpNorm ((ψ - g) ∘ stretchShift b s) 2 volume = eLpNorm (ψ - g) 2 volume :=
    eLpNorm_comp_measurePreserving hψg_meas (stretchShift_mp b s)
  calc eLpNorm (fun q : ℝ × Torus3 × Vec3 =>
        ψ (q.1 - s, @v_shift3D (a k) (-s) q.2) - ψ (q.1 - s, @v_shift3D b (-s) q.2)) 2 volume
      = eLpNorm (((ψ - g) ∘ stretchShift (a k) s +
          fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) -
          (ψ - g) ∘ stretchShift b s) 2 volume := by rw [hdecomp]
    _ ≤ eLpNorm ((ψ - g) ∘ stretchShift (a k) s) 2 volume +
          eLpNorm (fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) 2 volume +
          eLpNorm ((ψ - g) ∘ stretchShift b s) 2 volume :=
        h1.trans (add_le_add h2 le_rfl)
    _ = eLpNorm (ψ - g) 2 volume +
          eLpNorm (fun q => g (stretchShift (a k) s q) - g (stretchShift b s q)) 2 volume +
          eLpNorm (ψ - g) 2 volume := by rw [heq_ak, heq_b]
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε :=
        add_le_add (add_le_add hg_dist (hN k hk)) hg_dist
    _ ≤ δ := h3ε

end BoltzmannRelaxation.PartII
