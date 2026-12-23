module

public import ThermalCrystals.Ground.TwoHoleMask

/-!
# Multiplication by bounded functions of the spectators

The multiplication by a bounded measurable real function of the spectators is additive in the
function, and it is a symmetric operator.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

section
variable {S : Lattice} {n : ℕ}

/-- A bounded measurable real function of the two spins and the spectators. -/
structure BddSymbol (f : TwoColumnIndex n → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ B, ∀ p, |f p| ≤ B

namespace BddSymbol

variable {f g : TwoColumnIndex n → ℝ}

theorem add (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol (f + g) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨B, hB⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, A + B, fun p => (abs_add_le _ _).trans (add_le_add (hA p) (hB p))⟩

theorem const_mul (hf : BddSymbol f) (c : ℝ) : BddSymbol (fun p => c * f p) := by
  obtain ⟨A, hA⟩ := hf.bdd
  refine ⟨measurable_const.mul hf.meas, |c| * A, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA p) (abs_nonneg _)

theorem coe (hf : BddSymbol f) (u : ColumnSpace' S n) :
    spectatorMul' S n f u =ᵐ[twoTagColumnMeasure S n] fun p => (f p : ℂ) * u p := by
  obtain ⟨A, hA⟩ := hf.bdd
  exact spectatorMul'_coe hf.meas hA u

end BddSymbol

variable {f g : TwoColumnIndex n → ℝ}

theorem spectatorMul'_add (hf : BddSymbol f) (hg : BddSymbol g) :
    spectatorMul' S n (f + g) = spectatorMul' S n f + spectatorMul' S n g := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(hf.add hg).coe (S := S) u, hf.coe (S := S) u, hg.coe (S := S) u,
    Lp.coeFn_add (spectatorMul' S n f u) (spectatorMul' S n g u)] with p h h1 h2 h3
  rw [add_apply, h3, Pi.add_apply, h, h1, h2, Pi.add_apply]
  push_cast; ring

theorem inner_spectatorMul'_left (hf : BddSymbol f) (Θ v : ColumnSpace' S n) :
    inner ℂ Θ (spectatorMul' S n f v) = inner ℂ (spectatorMul' S n f Θ) v := by
  obtain ⟨A, hA⟩ := hf.bdd
  exact ((isSelfAdjoint_spectatorMul' hf.meas hA).isSymmetric Θ v).symm

end

end ThermalCrystals.Ground
