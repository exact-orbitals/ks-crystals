import ThermalCrystals.Ground.ColdCountData
import ThermalCrystals.Ground.PhysicalSecondTagValue
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.ColdRootForm

/-! # The physical gate for each first-level weight

Choose one loss bound before the cell and the weight. For full count
the two terms of the wider multiplier agree.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic LiftRegularity GroundCell

attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

/-- Package the localization inequality before specializing the two operator spaces. -/
private theorem gateFromEstimate {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : F →L[ℝ] H) (P V : H →L[ℝ] H)
    (bound : ∃ A : F →L[ℝ] F, X.comp A = P.comp X ∧ Function.Injective X ∧
      P.toLinearMap.IsSymmetric ∧ ∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖V (X z)‖^2) :
    ∃ gate : Gate X, Function.Injective X ∧ gate.observe = P ∧ gate.loss = V := by
  obtain ⟨A, cmp, inj, sym, ims⟩ := bound
  exact ⟨⟨A, P, V, cmp, sym, ims⟩, inj, rfl, rfl⟩

/-- The two observation maps for every admissible weight in a single cell. -/
def PhysicalGateAt {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o δ r : ℝ)
    (E : GroundCell M l hl) : Prop :=
    ∀ (c R : Phys) (Z ζ : ℝ) (wt : TwoHoleWeightW1),
    let S := Λ.supercell l hl
    let n := M.q*l^3-2
    ∀ {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative S E.cell.green}
      {C a D : ℝ} {B : ℕ → ℝ}
      {Q : E.NormingExteriorForm hn g (cellPoint S c) (cellPoint S R) (maskCellRadius l (δ/2)) C}
      (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D),
    let X := F.varyingValue ha hD
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o
      wt.exponents.1 wt.exponents.2 δ 2)).restrictScalars ℝ
    let V := (twoHoleColumnMult S (E.m1WideRep μ hμ c R Z ζ o δ wt)).restrictScalars ℝ
    ∃ gate : Gate X, Function.Injective X ∧
      gate.observe = P.compLpL 2 volume ∧ gate.loss = (Real.sqrt r • V).compLpL 2 volume

/-- The observation and the loss are the maps on the measured seed rows.
The squared derivative bound r applies to every subsequent choice of wt. -/
theorem physicalWeightGate {Λ : Lattice} (M : NeutralMotif Λ)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (o : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
      PhysicalGateAt μ hμ o δ r E := by
  obtain ⟨r, hr, N, cost⟩ := m1_gate_first_sq_le M μ hμ o δ hδ
  refine ⟨r, hr, N, ?_⟩
  intro l large hl E c R Z ζ wt S n hn g C a D B Q F ha hD X P V
  exact gateFromEstimate X (P.compLpL 2 volume) ((Real.sqrt r • V).compLpL 2 volume)
    (F.m1_weighted_gate ha hD
      (h := E.m1WideRep μ hμ c R Z ζ o δ wt)
      (E.twoHoleGateFirst μ hμ c R Z ζ o wt.exponents.1 wt.exponents.2 δ 2)
      (E.twoHoleGateRep_perm μ hμ c R Z ζ o wt.exponents.1 wt.exponents.2 δ 2)
      hr (cost l large hl E c R Z ζ wt))

end ThermalCrystals.Ground.ColdGain
