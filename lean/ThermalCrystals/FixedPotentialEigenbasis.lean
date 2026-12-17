import ThermalCrystals.InverseVariationalSpectrum
import ThermalCrystals.CoerciveCellSolver
import ThermalCrystals.PassageAllMomentum
import ThermalCrystals.FourierShiftedForm

/-!
# The fixed-potential weak eigenbasis for every cell fibre

For an Lᵖ potential above the three-dimensional threshold, the all-momentum
shift bounds the actual form from below. Its Fourier H¹ realization gives
a compact variational inverse on the physical L² cell, whose spectral
decomposition supplies the raw weak eigenbasis.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Passage
local notation "H" => Lp ℂ 2 μcell

/-- The shifted compact solution operator satisfies the actual weak equation on
all physical test representatives. The shift and coercivity bound can be fixed externally. -/
theorem exists_cell_variational_inverse (L : Lattice) {p : ℝ} (hp : 3/2 < p)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal p) μcell) (κ : Fin 3 → ℝ)
    (S : ℝ) {a : ℝ} (ha : 0 < a)
    (hdom : ∀ g, MemH1 g → FormDom v g)
    (hco : ∀ g, MemH1 g → a * cellEnergy g ≤
      (form L v κ g g).re + S * (inner2 g g).re) :
    ∃ R : H →L[ℂ] H, IsCompactOperator R ∧ (∀ f, FormDom v (R f)) ∧
      ∀ f, ∀ g : Cell → ℂ, FormDom v g →
        form L v κ (R f) g + (S : ℂ) * inner2 (R f) g = inner2 f g := by
  obtain ⟨B, hB, _, hpos⟩ := exists_bounded_shifted_form L v (κ := κ) hp hv ha hco
  obtain ⟨T, hcompact, hT⟩ :=
    exists_compact_variational_solver B ha hpos h1Synthesis h1Synthesis_compact
  let R := h1Synthesis.comp T
  refine ⟨R, hcompact, fun f => hdom _ (h1Synthesis_memH1 (T f)), ?_⟩
  intro f g hg
  obtain ⟨z, hz⟩ := exists_h1Synthesis hg.1
  have he : (h1Synthesis z : H) =ᵐ[μcell] g := by rw [hz]; exact hg.1.1.coeFn_toLp
  have hin (u : H) : inner ℂ u (h1Synthesis z) = inner2 u g := by
    rw [hz]
    simpa only [cellToLp, Lp.toLp_coeFn] using Uniqueness.raw_inner_toLp (Lp.memLp u) hg.1.1
  have h := hT f z
  rw [hB, form_ae_right L v κ _ he, hin, hin] at h
  exact h

/-- Every finite real Lᵖ exponent p>3/2 supplies a complete weak eigenbasis of
the unshifted Bloch form, at each reduced quasi-momentum. -/
theorem exists_eigenbasis_of_memLp (L : Lattice) {p : ℝ} (hp : 3/2 < p)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal p) μcell) (κ : Fin 3 → ℝ) :
    Nonempty (Eigenbasis L v κ) := by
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
      a * cellEnergy g ≤ (form L v κ g g).re + S * (inner2 g g).re := by
    have hnon : 0 ≤ (inner2 g g).re := by
      rw [Uniqueness.inner2_self_re hg.1]
      exact integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right hnon).trans (h g hg).2
  obtain ⟨R, hc, hd, hR⟩ := exists_cell_variational_inverse L hp hv κ S ha
    (fun g hg => (h g hg).1) hlo
  have hv1 : Integrable v μcell := hv.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  exact eigenbasis_of_variational_inverse L v κ S R hc
    (isSymmetric_of_variational_inverse L v κ S R hd hR)
    (injective_of_variational_inverse L hv1 κ S R hR) hd hR

end ThermalCrystals.Passage
