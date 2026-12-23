module

public import ThermalCrystals.DensityMatrixTrace
public import ThermalCrystals.Rellich

/-! The kinetic energy of a density matrix is the sum of the kinetic energies of the plane waves,
weighted by their occupations. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ThermalCrystals.DensityMatrix
local instance kineticOperatorNormedGroup : NormedAddCommGroup (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance kineticOperatorNormedSpace : NormedSpace ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedSpace

lemma coeff_eq_inner_vector (γ : DensityMatrix) (i : ℕ) (m : Fin 3 → ℤ) :
    coeff (γ.φ i) m = inner ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)) m) (γ.vector i) := by
  have h := coeff_eq_repr (γ.memL2 i) m
  exact h.trans ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr_apply_apply (cellToLp (γ.memL2 i)) m)

lemma coeff_vector_norm_le (γ : DensityMatrix) (i : ℕ) (m : Fin 3 → ℤ) :
    ‖coeff (γ.φ i) m‖ ≤ 1 := by
  rw [γ.coeff_eq_inner_vector]
  have h := norm_inner_le_norm (𝕜 := ℂ) ((UnitAddTorus.mFourierBasis (d := Fin 3)) m) (γ.vector i)
  simpa only [(UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one,
    γ.vector_norm, mul_one] using h

lemma mode_summable (γ : DensityMatrix) (m : Fin 3 → ℤ) :
    Summable (fun i => γ.n i * ‖coeff (γ.φ i) m‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) _ γ.trace_summable
  intro i
  have hi := γ.coeff_vector_norm_le i m
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hi) (γ.occ_nonneg i)).trans_eq (mul_one _)

/-- The occupation of the plane wave `m`: the diagonal matrix element of the operator. -/
def modeOccupation (γ : DensityMatrix) (m : Fin 3 → ℤ) : ℝ :=
  (γ.traceFunctional (rankOne ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)) m)
    ((UnitAddTorus.mFourierBasis (d := Fin 3)) m))).re

theorem modeOccupation_eq (γ : DensityMatrix) (m : Fin 3 → ℤ) :
    γ.modeOccupation m = ∑' i, γ.n i * ‖coeff (γ.φ i) m‖ ^ 2 := by
  let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
  have hr := γ.traceFunctional_rankOne e e
  have hq := γ.operator_quadratic e
  have hx : γ.modeOccupation m = ∑' i, γ.n i * ‖inner ℂ (γ.vector i) e‖ ^ 2 :=
    (congrArg Complex.re hr).trans hq
  exact hx.trans (tsum_congr (fun i => by
    rw [γ.coeff_eq_inner_vector, norm_inner_symm]))

lemma modeOccupation_nonneg (γ : DensityMatrix) (m : Fin 3 → ℤ) : 0 ≤ γ.modeOccupation m := by
  rw [γ.modeOccupation_eq]
  exact tsum_nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)

/-- The kinetic energy is the sum over the plane waves of their kinetic energy times their
occupation. It depends only on the operator. -/
theorem kineticENN_eq_modes (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) :
    γ.kineticENN L κ = ∑' m, ENNReal.ofReal (L.kin κ m * γ.modeOccupation m) := by
  unfold kineticENN
  rw [tsum_prod', tsum_comm]
  apply tsum_congr
  intro m
  rw [γ.modeOccupation_eq, ← tsum_mul_left]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (kin_nonneg L κ m) (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)))
    ((γ.mode_summable m).mul_left (L.kin κ m))]
  apply tsum_congr
  intro i
  congr 1
  ring

end ThermalCrystals.DensityMatrix
