import ThermalCrystals.FixedTargetCoolingMoment
import ThermalCrystals.NearbySpectralCutoff
import ThermalCrystals.BottomLower.Energy
import ThermalCrystals.FixedTargetCoolingConcentration

/-! Spectral weight of a real Γ orbital in a fixed physical energy window.
The width is independent of temperature, including when it is smaller than one.
The normalized-cell orbitals use the same spin-two occupations as the
continuum diagonal. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.FixedTargetCooling
open Uniqueness

/-- Markov's inequality on the exact spectral measure of the real Γ trial.
Outside the energy window its mass costs the physical twist energy divided
by the width. The estimate holds for every fibre and all orders of the bands. -/
theorem gamma_window_tail {L : Lattice} {v g : Cell → ℝ} {e δ : ℝ} (hδ : 0 < δ)
    (he : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hn : (∫ x, g x ^ 2 ∂μcell) = 1)
    {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ) (bottom : ∀ i, e ≤ E.ε i) :
    (∑' i : {i // e + δ < E.ε i}, ‖inner2 (E.φ i.val) (fun x => (g x : ℂ))‖ ^ 2)
      ≤ L.kin κ 0 / δ := by
  let u (i : ℕ) := ‖inner2 (E.φ i) (fun x => (g x : ℂ))‖ ^ 2
  let J := {i : ℕ | e + δ < E.ε i}
  have mass := canonical_parseval E he.1.1.1
  have hmass : Summable u := mass.summable
  have henergy := GridMinimizer.real_gamma_gap_hasSum E he hn
  let cost (i : ℕ) := (E.ε i-e)*u i
  have hsum : HasSum cost (L.kin κ 0) := henergy
  have hcost i : 0 ≤ cost i := mul_nonneg (sub_nonneg.mpr (bottom i)) (sq_nonneg _)
  have htail : (∑' i : J, cost i.val) ≤ L.kin κ 0 :=
    (tsum_comp_le_tsum_of_inj hsum.summable hcost (show Function.Injective (fun i : J => i.val) from Subtype.val_injective)).trans_eq hsum.tsum_eq
  apply (le_div_iff₀ hδ).mpr
  rw [← tsum_mul_right]
  apply le_trans _ htail
  apply ((hmass.subtype (· ∈ J)).mul_right δ).tsum_le_tsum _ (hsum.summable.subtype (· ∈ J))
  intro i
  have hi : e + δ < E.ε i.val := i.property
  exact (mul_comm _ δ).le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- The finite projection used in the pointwise density inequality retains
exactly the indicated coefficients, including at band crossings. -/
private theorem projection_error {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (I : Finset ℕ) {g : Cell → ℂ} (hg : MemLp g 2 μcell) :
    (∫ x, ‖g x - NearbyCutoff.project E I g x‖^2 ∂μcell) =
      ∑' i : {i // i ∉ I}, ‖inner2 (E.φ i.val) g‖^2 := by
  classical
  let p := NearbyCutoff.project E I g
  have hp : MemLp p 2 μcell := NearbyCutoff.project_memLp E I g
  have hs := canonical_parseval E (hg.sub hp)
  rw [inner2_self_re (hg.sub hp)] at hs
  change (∫ x, ‖(g-p) x‖^2 ∂μcell) = _
  rw [← hs.tsum_eq]
  refine Eq.trans ?_ (tsum_subtype {i : ℕ | i ∉ I} (fun i => ‖inner2 (E.φ i) g‖^2)).symm
  apply tsum_congr
  intro i
  have hd : inner2 (E.φ i) (g-p) = inner2 (E.φ i) g - inner2 (E.φ i) p := by
    unfold inner2
    simp only [Pi.sub_apply,mul_sub]
    exact integral_sub (inner2_pair_integrable (E.memL2 i) hg) (inner2_pair_integrable (E.memL2 i) hp)
  rw [hd,show inner2 (E.φ i) p = _ from NearbyCutoff.inner_project E I g i]
  by_cases hi : i ∈ I <;> simp [hi,Set.indicator]

/-- Setwise concentration estimate for the occupied window of the same
continuum Bloch representation. The error is the physical twist energy
divided by the actual window width, uniformly in inverse temperature. -/
theorem gamma_set_mass_of_occupation_ae {L : Lattice} {v g d : Cell → ℝ} {e δ β η : ℝ}
    (B : BlochFDRep L β 0 v d) (hβ : 0 < β) (hδ : 0 < δ) (hη : 0 < η)
    (occ : η ≤ fd β 0 (e+δ))
    (he : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hn : (∫ x, g x ^ 2 ∂μcell) = 1)
    (bottom : ∀ κ ∈ BZ, ∀ i, e ≤ (B.E κ).ε i) (A : Set Cell) :
    ∀ᵐ κ ∂volume.restrict BZ, (∫ x in A, g x ^ 2 ∂μcell) ≤
      (2/η) * (∫ x in A, fibreDensity β 0 (B.E κ) x ∂μcell) + 2 * (L.kin κ 0 / δ) := by
  have hBZ : MeasurableSet BZ := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  filter_upwards [bloch_fd_trace_ae B,ae_restrict_mem hBZ,B.integrable.prod_right_ae] with κ hs hk hd
  let t := e+δ-1
  have ht : t+1 = e+δ := by dsimp only [t]; ring
  let I := NearbyCutoff.lowModes (B.E κ) β 0 t hβ hs
  have hI i : i ∈ I ↔ (B.E κ).ε i ≤ e+δ := by
    simpa only [ht] using NearbyCutoff.mem_lowModes (B.E κ) β 0 t hβ hs i
  let u := fun x => (g x : ℂ)
  let p := NearbyCutoff.project (B.E κ) I u
  have hu : MemLp u 2 μcell := he.1.1.1
  have hp : MemLp p 2 μcell := NearbyCutoff.project_memLp (B.E κ) I u
  have hn' : (inner2 u u).re = 1 := by
    rw [inner2_self_re hu]
    simpa only [u,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hn
  have hden x : ‖p x‖^2 ≤ fibreDensity β 0 (B.E κ) x / η := by
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    have w := NearbyCutoff.fd_projection_le (B.E κ) β 0 t hβ hs hu hn' x (B.summable κ hk x)
    rw [ht] at w
    exact (mul_le_mul_of_nonneg_right occ (sq_nonneg _)).trans w
  have hr := (hu.sub hp).integrable_norm_pow (by decide : 2 ≠ 0)
  have her : (∫ x in A, ‖(u-p) x‖^2 ∂μcell) ≤ L.kin κ 0 / δ := by
    apply (setIntegral_le_integral hr (.of_forall fun x => sq_nonneg _)).trans
    rw [show (∫ x, ‖(u-p) x‖^2 ∂μcell) = _ from projection_error (B.E κ) I hu]
    have hJ : {i | i ∉ I} = {i | e+δ < (B.E κ).ε i} := by ext i; simp [hI]
    change (∑' i : {i | i ∉ I}, ‖inner2 ((B.E κ).φ i.val) u‖^2) ≤ _
    rw [hJ]
    exact gamma_window_tail hδ he hn _ (bottom κ hk)
  have hi := integral_mono (μ := μcell.restrict A) (hu.integrable_norm_pow (by decide : 2 ≠ 0)).integrableOn
    (((hd.const_mul (2/η)).add (hr.const_mul 2)).integrableOn) (fun x => by
      have ht := norm_sub_le (u x-p x) (-(p x))
      simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at ht
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      change ‖u x‖^2 ≤ (2/η) * fibreDensity β 0 (B.E κ) x + 2 * ‖u x-p x‖^2
      rw [show (2/η)*fibreDensity β 0 (B.E κ) x = 2*(fibreDensity β 0 (B.E κ) x/η) by ring]
      nlinarith only [hden x, hs, sq_nonneg (‖u x-p x‖-‖p x‖)])
  simp only [Pi.add_apply, u,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
  rw [integral_add (hd.const_mul (2/η)).integrableOn (hr.const_mul 2).integrableOn,
    integral_const_mul,integral_const_mul] at hi
  linarith

/-- A continuum window with positive occupation controls the squared Γ
orbital in strong L^(8/5), with the endpoint set-concentration estimate.
At fixed β one may take η = fd β 0 (e+δ), or any common positive lower
bound at the tops of the windows. Cooling may use η = 1. -/
theorem gamma_weight_of_occupied_window (L : Lattice) {δ η M : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ D ≥ (0:ℝ), ∀ {v d g : Cell → ℝ} {e β : ℝ} (B : BlochFDRep L β 0 v d),
      0 < β → η ≤ fd β 0 (e+δ) → IsWeakEigen L v 0 (fun x => (g x:ℂ)) e →
      (∫ x, g x^2 ∂μcell) = 1 → (∀ κ ∈ BZ, ∀ i, e ≤ (B.E κ).ε i) →
      Integrable d μcell → (∀ᵐ x ∂μcell, d x ≤ M) →
      (∀ A : Set Cell, (∫ x in A, g x^2 ∂μcell)^(5/2:ℝ) ≤ D*μcell.real A) ∧
      MemLp (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ∧
      lpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ (1+24*D^(2/3:ℝ))^(5/8:ℝ) := by
  obtain ⟨D,hD,avg⟩ := ground_weight_of_window L hδ hη hM
  refine ⟨D,hD,?_⟩
  intro v d g e β B hβ occ he hn bottom hd ceil
  exact avg B (by simpa using he.1.1.1.re) hn hd ceil
    (gamma_set_mass_of_occupation_ae B hβ hδ hη occ he hn bottom)

end ThermalCrystals.FixedTargetCooling
