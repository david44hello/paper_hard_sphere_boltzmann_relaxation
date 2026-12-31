-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartC
import all BoltzmannRelaxation.Proofs.PartB_Core
public import BoltzmannRelaxation.Proofs.LateStage
public import BoltzmannRelaxation.Proofs.LateFlux
public import BoltzmannRelaxation.Proofs.NearFinish
public import BoltzmannRelaxation.Proofs.FluxUpgrade
public import BoltzmannRelaxation.Proofs.WeakReach
public import BoltzmannRelaxation.Proofs.FiniteTests
public import BoltzmannRelaxation.Proofs.TestDensity

@[expose] public section

namespace BoltzmannRelaxation.PartII

open MeasureTheory Filter Set
open scoped ENNReal Topology


private lemma flux_triangle {ε : ℝ} (hε : 0 < ε)
    {f k g : Torus3 × Vec3 → ℝ} (hf : Measurable f) (hk : Measurable k)
    (hfk : fluxNorm3D (fun z => f z - k z) ≤ ENNReal.ofReal (ε/2))
    (hkg : fluxNorm3D (fun z => k z - g z) ≤ ENNReal.ofReal (ε/2)) :
    fluxNorm3D (fun z => f z - g z) ≤ ENNReal.ofReal ε := by
  have hd : ∀ᵐ z ∂volume, |f z - g z| ≤ |f z - k z| + |k z - g z| := by
    filter_upwards with z
    simpa only [sub_add_sub_cancel] using abs_add_le (f z - k z) (k z - g z)
  refine (c_flux_dom (b := fun z => k z - g z) (hf.sub hk) hd).trans
    ((add_le_add hfk hkg).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

set_option maxHeartbeats 1800000 in
/-- Sequential form of weak stability. The bound up to a determines L,
the bound up to a+L determines T, and only then do we choose the accuracy
of the comparison on the full interval [0,a+L+T]. -/
lemma stabilizes_of_weak (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p M : ℝ} {g : Torus3 × Vec3 → ℝ}
    (hp : 6 < p) (hg : Good p g)
    (h : ℕ → Torus3 × Vec3 → ℝ)
    (hd : ∀ n, Datum p (h n)) (hb : ∀ n, weightedSupENN3D p (h n) ≤ ENNReal.ofReal M)
    (hw : WeakTo h g) : Stabilizes p h := by
  obtain ⟨_,f,m,u,θ,hf,hf0,hmom,hconv⟩ := hg
  have hm := hmom.hm0
  have hθ := hmom.htemp
  rw [← hf0] at hw
  obtain ⟨A,hA,hMA,hfA⟩ := uniform_envelope (M := M) hp hm hθ hf hconv
  have hA0 := zero_le_one.trans hA
  have hmh := fun n => (hd n).meas
  have hnh := fun n => (hd n).nonneg
  have hbh := fun n => (hb n).trans (ENNReal.ofReal_le_ofReal hMA)
  let W := A + (A+A)
  have hW : 0 ≤ W := add_nonneg hA0 (add_nonneg hA0 hA0)
  let k := fun n => comparison f (h n)
  let N := fun n => residual (k n) f
  have hk (n) (t) (ht : 0 ≤ t) : weightedSupENN3D p (k n t) ≤ ENNReal.ofReal W :=
    comparison_bound (c_global_on hf ht) ⟨ht,le_rfl⟩ hA0 (hbh n) (fun s hs => hfA s hs.1)
  have hr : Reached p W k N := weak_reached hZ4 hZ5 hBD hGLPS hp hA hf hmh hnh hbh hfA hw
  obtain ⟨r,hr0,hfinish⟩ := near_finish hZ4 hZ5 hCIP hGLPS3 u hp hm hθ
  obtain ⟨ε,hε,hup⟩ := flux_upgrade hZ4 hZ5 u hp hm hθ hr0
  obtain ⟨ρ,c,hρ,hc,hν⟩ := decay_frequency hp u hm hθ
  let q := (p+4)/2
  have hq : 5 < q := by unfold q; linarith
  have hqp : q < p-1 := by unfold q; linarith
  obtain ⟨b,hb0,hwait⟩ := late_flux hZ5 hp hq (by linarith : q ≤ p) (half_pos hε) hc
  obtain ⟨a,ha,hlate⟩ := late_stage hZ4 hZ5 hp hq hqp hm hθ hA0 (half_pos hε)
    hc hρ hb0 hν hf hconv hfA hmh hnh hbh
  obtain ⟨U,hU,hUa⟩ := hr.early hZ4 hp ha
  have hU0 := hW.trans hU
  obtain ⟨L,hL,hacc⟩ := hwait (U+W) (add_nonneg hU0 hW)
  obtain ⟨V,hV,hVa⟩ := hr.early hZ4 hp (add_pos ha hL)
  obtain ⟨T,hT,hup'⟩ := hup V (hW.trans hV)
  let H := a+L+T
  have hH : 0 < H := add_pos (add_pos ha hL) hT
  obtain ⟨P,hP,hreach⟩ := hr H hH
  have hP0 := hW.trans hP
  obtain ⟨D,hD,hfl⟩ := hacc H P hH hP0
  obtain ⟨C,rate,hC,hrate,hfinal⟩ := hfinish H P hH hP0
  refine ⟨C,rate,hC,hrate,?_⟩
  filter_upwards [hUa,hVa,hreach D hD] with n hu hv hn
  obtain ⟨B,w,hk',hw',he,hb',hi⟩ := hn
  have hu' := hu H (by unfold H; linarith) w hw' he
  have hv' := hv H (le_add_of_nonneg_right hT.le) w hw' he
  have hflux := hfl a B w (k n) (N n) ha.le hw' hk'
    (fun s hs => ⟨hb' s hs,(hk n s hs.1).trans (ENNReal.ofReal_le_ofReal hP)⟩)
    (c_sub_bound hU0 hW hu' (hk n a ha.le)) (fun s hs => (hlate n s hs.1).2) hi
  rw [← comparison_initial f (hnh n)]
  change Relaxes p C rate (k n 0)
  rw [← he]
  refine hfinal w hw' hb' (hup' (a+L) (add_pos ha hL).le w hw' hv' ?_)
  intro t ht
  exact flux_triangle hε (c_slice_meas hw'.meas t) (c_slice_meas hk'.meas t)
    (hflux t ht) (hlate n t ((le_add_of_nonneg_right hL.le).trans ht.1)).1

/-- Theorem 2.6. Weak perturbations of globally relaxing data. -/
theorem thm_weak_proof (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5)
    (hBD : BDGainCompactness) (hGLPS : GLPSLocalBounded)
    (hCIP : CIPChapter3) (hGLPS3 : GLPS3DL2)
    {p M : ℝ} {g : Torus3 × Vec3 → ℝ} (hp : 6 < p) (hM : 0 < M)
    (hg : Good p g) : TestNeighborhood p M g :=
  finite_tests hp hM hg.1 determining_tests
    (stabilizes_of_weak hZ4 hZ5 hBD hGLPS hCIP hGLPS3 hp hg)

end BoltzmannRelaxation.PartII
