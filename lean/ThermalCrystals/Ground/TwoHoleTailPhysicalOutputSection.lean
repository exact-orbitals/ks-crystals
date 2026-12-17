import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementBare
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau

/-! The output rung at width δ / 2^i gives exactly depth i of the
statement. Only that rung is transferred to the statement carrier. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

theorem physical_output_symbol (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p q δ : ℝ) (i : ℕ) :
    Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q + ((0:ℕ):ℝ)/2) (δ / (2:ℝ)^i) 0 =
      Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δ i := by
  have scale : 8 * (δ / (2:ℝ)^i) / (2:ℝ)^0 = 8 * δ / (2:ℝ)^i := by
    rw [pow_zero, div_one, mul_div_assoc]
  unfold twoHoleGateRep
  rw [scale, Nat.cast_zero, zero_div, add_zero]

private theorem output_radial_one {h₀ : ℝ} (hh₀ : 0 < h₀) {y : Phys}
    (hy : y ∈ ball (0:Phys) h₀) : rootRadialCut h₀ 0 y = 1 := by
  apply variableRadialCut_core
  · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    linarith
  · simpa only [Nat.cast_zero, mul_zero, zero_add, one_mul] using (mem_ball_zero_iff.mp hy).le

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section outputRead

variable {n : ℕ}

local notation "K₀" => ColumnSpace' S n

end outputRead

end ThermalCrystals.Ground.GroundCell
