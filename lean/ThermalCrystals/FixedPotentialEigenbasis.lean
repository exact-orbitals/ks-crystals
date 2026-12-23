module

public import ThermalCrystals.InverseVariationalSpectrum
public import ThermalCrystals.CoerciveCellSolver
public import ThermalCrystals.BlochFormLowerBound
public import ThermalCrystals.FourierShiftedForm
public import ThermalCrystals.InverseCompactProducts
public import ThermalCrystals.MeasurableEigen

/-! Every Bloch fibre with a potential in `Lᵖ`, `p > 3/2`, has a complete orthonormal basis of
weak eigenfunctions. The shifted form is coercive on `H¹`, so its inverse is compact on `L²`, and
the spectral theorem applies. -/

open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.SpectralLimit
local notation "H" => Lp ℂ 2 μcell

/-- If the shifted form is coercive on `H¹`, there is a compact operator `R` on `L²` such that `R
f` solves the weak equation `(h(κ) + S) R f = f`. -/
theorem exists_cell_variational_inverse (L : Lattice) {p : ℝ} (hp : 3/2 < p)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal p) μcell) (κ : Fin 3 → ℝ)
    (S : ℝ) {a : ℝ} (ha : 0 < a)
    (hdom : ∀ g, MemH1 g → FormDom v g)
    (hco : ∀ g, MemH1 g → a * fourierEnergy g ≤
      (form L v κ g g).re + S * (inner2 g g).re) :
    ∃ R : H →L[ℂ] H, IsCompactOperator R ∧ (∀ f, FormDom v (R f)) ∧
      ∀ f, ∀ g : Cell → ℂ, FormDom v g →
        form L v κ (R f) g + (S : ℂ) * inner2 (R f) g = inner2 f g := by
  obtain ⟨B, hB, hpos⟩ := exists_bounded_shifted_form L v (κ := κ) hp hv ha hco
  obtain ⟨T, hcompact, hT⟩ :=
    exists_compact_variational_solver B ha hpos h1Synthesis h1Synthesis_compact
  let R := h1Synthesis.comp T
  refine ⟨R, hcompact, fun f => hdom _ (h1Synthesis_memH1 (T f)), ?_⟩
  intro f g hg
  obtain ⟨z, hz⟩ := exists_h1Synthesis hg.1
  have he : (h1Synthesis z : H) =ᵐ[μcell] g := by rw [hz]; exact hg.1.1.coeFn_toLp
  have hin (u : H) : inner ℂ u (h1Synthesis z) = inner2 u g := by
    rw [hz]
    simpa only [cellToLp, Lp.toLp_coeFn] using MeasurableEigen.inner_toLp_eq_inner2 (Lp.memLp u) hg.1.1
  have h := hT f z
  rw [hB, form_ae_right L v κ _ he, hin, hin] at h
  exact h

/-- For a potential in `Lᵖ` with `p > 3/2`, every shifted fibre Hamiltonian `h(κ) + c` with `c`
large has an inverse on `L²` that is compact, symmetric and injective. -/
theorem exists_variational_inverse_of_memLp (L : Lattice) {p : ℝ} (hp : 3/2 < p)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal p) μcell) (κ : Fin 3 → ℝ) :
    ∃ (c : ℝ) (R : H →L[ℂ] H), IsCompactOperator R ∧ R.IsSymmetric ∧ Function.Injective R ∧
      (∀ f, FormDom v (R f)) ∧
      ∀ f, ∀ g : Cell → ℂ, FormDom v g →
        form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g := by
  let W := lpNorm v (ENNReal.ofReal p) μcell
  have hW : 0 ≤ W := lpNorm_nonneg
  have hn : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W :=
    (ofReal_lpNorm hv).ge
  obtain ⟨D, _, hD⟩ := lp_ball_shift_all_momenta L hp hW
  let S := D + L.kin κ 0
  let a := kinCoercConst L / 4
  have ha : 0 < a := div_pos (kinCoercConst_pos L) (by norm_num)
  have h (g : Cell → ℂ) (hg : MemH1 g) := hD κ v hn g hg
  have hlo (g : Cell → ℂ) (hg : MemH1 g) :
      a * fourierEnergy g ≤ (form L v κ g g).re + S * (inner2 g g).re := by
    have hnon : 0 ≤ (inner2 g g).re := by
      rw [Uniqueness.inner2_self_re hg.1]
      exact integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right hnon).trans (h g hg).2
  obtain ⟨R, hc, hd, hR⟩ := exists_cell_variational_inverse L hp hv κ S ha
    (fun g hg => (h g hg).1) hlo
  have hv1 : Integrable v μcell := hv.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  exact ⟨S, R, hc, isSymmetric_of_variational_inverse L v κ S R hd hR,
    injective_of_variational_inverse L hv1 κ S R hR, hd, hR⟩

/-- For a potential in `Lᵖ` with `p > 3/2`, every Bloch fibre has a complete orthonormal basis of
weak eigenfunctions. -/
theorem exists_eigenbasis_of_memLp (L : Lattice) {p : ℝ} (hp : 3/2 < p)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal p) μcell) (κ : Fin 3 → ℝ) :
    Nonempty (Eigenbasis L v κ) := by
  obtain ⟨c, R, hc, hs, hi, hd, hR⟩ := exists_variational_inverse_of_memLp L hp hv κ
  exact eigenbasis_of_variational_inverse L v κ c R hc hs hi hd hR

end ThermalCrystals.SpectralLimit
