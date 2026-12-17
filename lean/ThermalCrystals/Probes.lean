import ThermalCrystals.Defs

/-!
# Thermal crystals: non-vacuity probes for the definitions

Cheap checks that the definitions are not empty or trivially satisfied. The zero-function probes
only show that `MemH1`, `IsLaplacian` and `InW2p` are not `False`. The substantive probe, that the
zero potential represents the constant free-electron density with the Fourier basis as
`Eigenbasis` (so `Eigenbasis`, `IsWeakEigen`, `BlochFDRep` and `GridFDRep` are satisfiable), is
in `ProbeFree`.
-/

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace ThermalCrystals

/-- `IsSmoothCell` uses the smooth index `(⊤ : ℕ∞)`, i.e. `∞` and not `ω`. Both `ContDiff` and
`ENNReal` define the notation `∞`; this probe pins the index by its definition. -/
example {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : Cell → β) :
    IsSmoothCell f ↔
      ContDiff ℝ (((⊤ : ℕ∞)) : WithTop ℕ∞) (fun y : Fin 3 → ℝ => f fun i => (y i : UnitAddCircle)) :=
  Iff.rfl

/-- Constants are smooth cell functions. -/
theorem isSmoothCell_const (c : ℝ) : IsSmoothCell fun _ : Cell => c := by
  unfold IsSmoothCell
  exact contDiff_const

theorem coeff_zero (n : Fin 3 → ℤ) : coeff (fun _ => 0) n = 0 := by simp [coeff]

theorem memH1_zero : MemH1 fun _ => (0 : ℂ) := by
  refine ⟨MemLp.zero' , ?_⟩
  simp only [coeff_zero, norm_zero]
  simpa using (summable_zero : Summable fun _ : Fin 3 → ℤ => (0 : ℝ))

/-- Fermi–Dirac occupations lie strictly between `0` and the Pauli cap `2`. -/
theorem fd_pos (β μ ε : ℝ) : 0 < fd β μ ε := by
  unfold fd; positivity

theorem fd_lt_two (β μ ε : ℝ) : fd β μ ε < 2 := by
  unfold fd
  have h : 1 < 1 + Real.exp (β * (ε - μ)) := by linarith [Real.exp_pos (β * (ε - μ))]
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The Haar measure on the cell is a probability measure. -/
instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

/-- The cell measure is the measure of Mathlib's multivariate Fourier basis, so its Hilbert basis
theorems apply to `μcell` without conversion. -/
example : HilbertBasis (Fin 3 → ℤ) ℂ (Lp ℂ 2 μcell) := UnitAddTorus.mFourierBasis

end ThermalCrystals
