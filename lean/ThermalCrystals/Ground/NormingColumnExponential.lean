module

public import ThermalCrystals.Ground.NormingColumnWeight

/-! # Exponential separation on the spectator configurations -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier
variable {S : Lattice} {n : ℕ}

/-- The continuous spectator exponential used on both sides of the resolvent. -/
def normingColumnExponential (φ : Rep n) (α : ℝ) : Rep n :=
  ⟨fun q => Real.exp (α*φ q),Real.continuous_exp.comp (continuous_const.mul φ.continuous)⟩

/-- Differentiate the exponential along every periodic Cartesian flow. -/
def normingColumnExponentialDerivatives {φ : Rep n} (D : FirstDerivatives S φ) (α : ℝ) :
    FirstDerivatives S (normingColumnExponential φ α) where
  d i j := ⟨fun q => normingColumnExponential φ α q * (α * D.d i j q),
    (normingColumnExponential φ α).continuous.mul (continuous_const.mul (D.d i j).continuous)⟩
  first i j q t := ((D.first i j q t).const_mul α).exp

/-- The squared exponential-weight gradient is bounded by the square of the exponential times the
squared exponent. -/
theorem normingColumnExponential_gradient {φ : Rep n} (D : FirstDerivatives S φ) (α : ℝ)
    (unit : ∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ 1) (q : SectorConfig n) :
    (∑ i, ∑ j, ((normingColumnExponentialDerivatives D α).d i j q)^2) ≤
      α^2*(normingColumnExponential φ α q)^2 := by
  let g := normingColumnExponential φ α q
  change (∑ i, ∑ j, (g*(α*D.d i j q))^2) ≤ α^2*g^2
  simp only [mul_pow,← Finset.mul_sum]
  calc _ = (α^2*g^2)*(∑ i, ∑ j, (D.d i j q)^2) := by
             simp only [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro i _
             apply Finset.sum_congr rfl
             intro j _
             ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) (unit q)

end ThermalCrystals.Ground
