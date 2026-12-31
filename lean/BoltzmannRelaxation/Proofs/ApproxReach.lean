-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.DefectFlux
public import BoltzmannRelaxation.Proofs.Defect
public import BoltzmannRelaxation.Proofs.SourcePaths

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology

lemma ApproxOn.restrict {p T S B : ℝ} {k : ℝ → Torus3 × Vec3 → ℝ}
    {N : ℝ × Torus3 × Vec3 → ℝ} (hk : ApproxOn p T B k N) (h : S ≤ T) :
    ApproxOn p S B k N := by
  have hs : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc le_rfl h
  refine ⟨hk.meas, fun t ht => hk.nonneg t (hs ht), hk.measN,
    fun t ht => hk.boundN t (hs ht), ?_⟩
  filter_upwards [hk.mild_eq] with z hz
  exact fun t ht => hz t (hs ht)

noncomputable def defectMass (T : ℝ) (N : ℝ × Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ang z.2.2 ^ 2 * |N z|)
    ∂(volume.restrict (Ioo (0:ℝ) T)).prod volume

/-- A weighted defect bound controls approximation error for every shorter time. -/
lemma defect_control (hZ4 : ZhuGainLossZ4) {p T P B : ℝ}
    (hp : 6 < p) (hT : 0 < T) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
      ApproxOn p T B k N → defectMass T N < ⊤ →
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k t) ≤ ENNReal.ofReal P) →
      ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSolOn p S h → h 0 = k 0 →
      (∀ t ∈ Icc (0 : ℝ) S, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) →
      ∀ t ∈ Icc (0 : ℝ) S, (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤
        R * (defectMass T N).toReal := by
  obtain ⟨C, hC, hstab⟩ := defect_stability hZ4 p hp
  refine ⟨Real.exp (C * P * T), Real.exp_pos _, ?_⟩
  intro k N hk hfin hb S hS hST h hh he hc
  let μ := (volume.restrict (Ioo (0:ℝ) T)).prod (volume : Measure (Torus3 × Vec3))
  let f := fun z : ℝ × Torus3 × Vec3 => ang z.2.2 ^ 2 * |N z|
  have hfn : ∀ᵐ z ∂μ, 0 ≤ f z :=
    ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hfm : Measurable f := by
    simp only [f, ← Real.norm_eq_abs]
    exact ((c_ang_meas.comp measurable_snd.snd).pow_const (2 : ℕ)).mul hk.measN.norm
  have hfi : Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hchange : (∫⁻ z, ‖f z‖ₑ ∂μ) = defectMass T N := by
      apply lintegral_congr_ae
      filter_upwards [hfn] with z hz
      rw [Real.enorm_eq_ofReal hz]
    exact hchange ▸ hfin
  have hn : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ z ∂volume, |N (t, z)| ≤ B := by
    intro t ht
    filter_upwards [hk.boundN t ht] with z hz
    exact hz.trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang _) (by linarith)))
  obtain ⟨J, hJ, heq, hj⟩ := source_paths hT.le hB hk.measN hn hfi
  have hJmass : (∫ z, J z) = (defectMass T N).toReal := by
    rw [heq]
    exact integral_eq_lintegral_of_nonneg_ae hfn hfi.aestronglyMeasurable
  have hsub : Icc (0 : ℝ) S ⊆ Icc 0 T := Icc_subset_Icc le_rfl hST
  have hstep := hstab S P hS.le hP h k hh.meas hk.meas
    (fun t ht z => ⟨hh.nonneg t ht z, hk.nonneg t (hsub ht) z⟩)
    (fun t ht => ⟨hc t ht, hb t (hsub ht)⟩) N J B hk.measN hJ hB
  have hje : ∀ᵐ z ∂volume,
      (∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) S), |N (s, shift3D s z)| ≤ B) ∧
      ∀ t ∈ Icc (0 : ℝ) S, ang z.2 ^ 2 * (∫ s in (0 : ℝ)..t, |N (s, shift3D s z)|) ≤ J z := by
    filter_upwards [hj] with z hz
    exact ⟨ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hST) le_rfl) hz.1,
      fun t ht => hz.2 t (hsub ht)⟩
  intro t ht
  refine (hstep hje ?_ t ht).trans ?_
  · filter_upwards [hh.mild_eq, hk.mild_eq] with z hz hz'
    exact fun r hr => ⟨(hz r hr).2, (hz' r (hsub hr)).2⟩
  · simp only [he, sub_self, abs_zero, mul_zero, integral_zero, zero_add, hJmass]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) (by positivity)))
      ENNReal.toReal_nonneg

/-- A finite-time a priori estimate, uniform in all profiles with the indicated
bounds, once the residual has sufficiently small weighted mass. -/
theorem reach_approximation (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    {p T A B : ℝ} (hp : 6 < p) (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ P R δ : ℝ, A ≤ P ∧ 0 < R ∧ 0 < δ ∧
      ∀ (k : ℝ → Torus3 × Vec3 → ℝ) (N : ℝ × Torus3 × Vec3 → ℝ),
      ApproxOn p T B k N →
      (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (k t) ≤ ENNReal.ofReal A) →
      defectMass T N ≤ ENNReal.ofReal δ →
      ∃ h : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSolOn p T h ∧ h 0 = k 0 ∧
        (∀ t ∈ Icc (0 : ℝ) T, weightedSupENN3D p (h t) ≤ ENNReal.ofReal P) ∧
        ∀ t ∈ Icc (0 : ℝ) T, (∫ z, ang z.2 ^ 2 * |h t z - k t z|) ≤
          R * (defectMass T N).toReal := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨L, hL, hflux⟩ := defect_flux hZ5 hp hA' hB hT
  obtain ⟨P, hP, hreach⟩ := flux_reach hZ4 hp hT hA hL
  have hP' := hA'.trans hP
  obtain ⟨D, hD, hd⟩ := hflux P hP'
  obtain ⟨R, hR, hr⟩ := defect_control hZ4 hp hT hP' hB
  refine ⟨P, R, D/R, hP, hR, div_pos hD hR, ?_⟩
  intro k N hk hb he
  have hfin := lt_of_le_of_lt he ENNReal.ofReal_lt_top
  have hcontrol := hr k N hk hfin (fun t ht =>
    (hb t ht).trans (ENNReal.ofReal_le_ofReal hP))
  have hsmall : R * (defectMass T N).toReal ≤ D := by
    rw [mul_comm, ← le_div_iff₀ hR]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (le_of_eq (ENNReal.toReal_ofReal (div_pos hD hR).le))
  have hz : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,hT.le⟩
  have hstart := hreach (k 0) (c_slice_meas hk.meas 0) (hk.nonneg 0 hz) (hb 0 hz)
  have hs : ∀ S : ℝ, 0 < S → S ≤ T →
      ∀ h : ℝ → Torus3 × Vec3 → ℝ, IsMild3DSolOn p S h → h 0 = k 0 →
        (∀ t ∈ Icc (0 : ℝ) S, weightedNorm3D p (h t) ≤ P) →
        ∀ t ∈ Icc (0 : ℝ) S, fluxNorm3D (h t) ≤ ENNReal.ofReal L := by
    intro S hS hST h hh heq hbounds
    have hsup := fun t (ht : t ∈ Icc (0 : ℝ) S) =>
      c_sup_le (c_finite hh ht) (hbounds t ht)
    apply hd S hS hST h k N hh (hk.restrict hST) heq hsup
      (fun t ht => hb t ⟨ht.1, ht.2.trans hST⟩)
    exact fun t ht => (hcontrol S hS hST h hh heq hsup t ht).trans hsmall
  obtain ⟨h, hh, heq, hbounds⟩ := hstart hs
  have hsup := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    c_sup_le (c_finite hh ht) (hbounds t ht)
  exact ⟨h, hh, heq, hsup, hcontrol T hT le_rfl h hh heq hsup⟩

end BoltzmannRelaxation.PartII
