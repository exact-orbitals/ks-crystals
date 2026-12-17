import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import ThermalCrystals.Ground.GenericConormalFormSource
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the scalar matrix row of a physical spectator multiplier -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground
open ColumnEngine

variable {S : Lattice} {n : ℕ}

/-- Only a scalar integral has to be differentiated for the conormal
product. This identifies the actual matrix entry of the bounded real
spectator multiplier before differentiating it. -/
private theorem g1_spectator_matrix_eq_integral {m : ColumnIndex' n → ℝ}
    (hm : BddSymbol m) (a b : ColumnSpace' S n) :
    (⟪a, spectatorMul' S n m b⟫_ℂ).re =
      ∫ p, m p * (⟪a p, b p⟫_ℂ).re ∂columnMeasure' S n := by
  rw [L2.inner_def]
  change Complex.reCLM (∫ p, ⟪a p, (spectatorMul' S n m b) p⟫_ℂ ∂columnMeasure' S n) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner a (spectatorMul' S n m b))]
  apply integral_congr_ae
  obtain ⟨C,hC⟩ := hm.bdd
  filter_upwards [spectatorMul'_coe hm.meas hC b] with p hp
  rw [hp]
  change (⟪a p, (m p : ℂ) • b p⟫_ℂ).re = _
  rw [inner_smul_right, Complex.mul_re]
  simp

end ThermalCrystals.Ground
