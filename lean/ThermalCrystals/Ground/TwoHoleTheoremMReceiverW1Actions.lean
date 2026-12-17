import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Symbol
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! # The two physical multiplier identities used by both receiver arguments -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport
attribute [local instance] physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "H" => ColumnSpace' S n

/-- At depth two the inner multiplier is exactly J₁ W. Even when W
is a field weight the comparison observation is J(δ)(W+S). -/
theorem m1_gate_actions (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (w : TwoHoleWeightW1) :
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2)
    let N := twoHoleColumnMult S (E.m1WideRep μ hμ c R Z ζ o δ w)
    let K := E.twoHolePhysicalSmoothMask c R (2*δ)
    let W := fun a => (E.twoHolePhysicalSmoothMask c R δ).comp (E.twoHoleWeightW1Mul μ c R Z ζ o a)
    (∀ z : H, P z = K (W w z)) ∧ (∀ z : H, N z = W w z + W .countOne z) := by
  intro P N K W
  constructor
  · intro z
    have e : P = K.comp (E.twoHoleWeightW1Mul μ c R Z ζ o w) := by
      have eq := E.twoHoleDepthMask_comp_weight μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2
      rw [twoHoleDepthSmoothMask, show 8*δ/(2:ℝ)^2 = 2*δ by ring] at eq
      exact eq.symm
    rw [e]
    exact (twoHoleSmoothMask_comp_of_two_le S n (cellPoint S c) (cellPoint S R)
      (show 0 < δ / (l:ℝ) by positivity)
      (show 2 * (δ / (l:ℝ)) ≤ 2 * δ / (l:ℝ) by rw [mul_div_assoc]) _).symm
  · intro z
    let f := E.twoHoleWeightRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2
    let t := E.twoHoleWeightRep μ hμ c R Z ζ o 0 1
    have add : twoHoleColumnMult S (f+t) z = twoHoleColumnMult S f z + twoHoleColumnMult S t z := by
      apply Lp.ext
      filter_upwards [twoHoleColumnMult_ae (f+t) z,
        twoHoleColumnMult_ae f z, twoHoleColumnMult_ae t z,
        Lp.coeFn_add (twoHoleColumnMult S f z) (twoHoleColumnMult S t z)] with p h a b e
      rw [e, Pi.add_apply, h, a, b, ContinuousMap.add_apply, Complex.ofReal_add, add_mul]
    change twoHoleColumnMult S (twoHoleMaskRep (M := M) (hl := hl) c R δ * (f+t)) z = _
    rw [twoHoleColumnMult_mul, ContinuousLinearMap.comp_apply, add, map_add,
      ← E.twoHolePhysicalSmoothMask_eq_columnMult]
    <;> rfl

end ThermalCrystals.Ground.GroundCell
