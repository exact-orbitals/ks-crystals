import ThermalCrystals.Ground.TwoHoleTailPhysicalJointSelected
import ThermalCrystals.Ground.TwoHoleTailPhysicalJointExport
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootMeasurable

/-! Give the physical inputs of the projected T1/T2 consumer at a
common radius and price. Use the retained profiles for the five
depths and one statement form throughout. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

def PhysicalJointOutput {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (ev : Q →L[ℂ] K) (root : ℕ → ℕ → ℝ → ℝ → Phys × Phys → K)
    (m₀ j₀ : ℕ) (qmax ε r s price : ℝ) : Prop :=
  ∀ k ≤ m₀ + 1, ∀ i : ℕ, i ≤ 4 → ∀ p q : ℝ, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
    ∃ c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ,
      PhysicalJointSlots ev (root k i p q) c j₀ r s (angularExponent k ε) price

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "volX" => (volume : Measure Phys)

set_option maxSynthPendingDepth 2 in
theorem physical_joint_payment (hn : 2 ≤ M.q*l^3)
    (green : GreenLocalRepresentative L Γ.cell.green) (c R : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (obs : ℝ)
    {qmax δ Cs : ℝ} (hδ : 0 < δ) (hs : 0 ≤ Cs)
    (Qs : Γ.NormingExteriorForm (Nat.sub_add_cancel hn).symm green (greenProjection L c)
      (greenProjection L R) ((δ/2)/(l:ℝ)) Cs)
    {top j₀ m₀ Ls Nlate : ℕ} (late : Nlate ≤ l)
    {r ε Eroot Emax Cmax Amax : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (allDepths : ∀ i : ℕ, i ≤ 4 → ∃ P : PhysicalPairProfile top, ∃ Li : ℕ, ∃ E₀ E₁ Csecond : ℝ,
      Ls ≤ P.L ∧ P.L ≤ Li ∧ Li ≤ Nlate ∧
      r ≤ P.t/(2*((top:ℝ)+2)) ∧ r ≤ P.scales.h₀ ∧
      0 ≤ E₀ ∧ E₀ ≤ Eroot ∧ 0 ≤ E₁ ∧ E₁ ≤ Emax ∧ 0 ≤ Csecond ∧ Csecond ≤ Cmax ∧ (1+Cs)*(2*P.D) ≤ Amax ∧
      PhysicalRetainedSections M c R η hη obs qmax (δ/(2:ℝ)^i) P j₀ m₀ ε E₀ E₁ Csecond Li) :
    let Z := twoHoleSiteCharge M l hl (greenProjection L c)
    let ζ := twoHoleSiteCharge M l hl (greenProjection L R)
    PhysicalJointOutput Qs.evaluation (fun k i p q z => Γ.twoHoleDepthSmoothMask c R δ i
      (Γ.twoHoleWeightMul η c R Z ζ obs p q (Γ.twoHoleGaugedAngularTail hn c R ζ k z)))
      m₀ j₀ qmax ε r r (max 1 Amax * physicalOutputCap Eroot Emax Cmax) := by
  intro Z ζ k hk i hi p q hp hp₂ hq hqm
  obtain ⟨P, Li, E₀, E₁, C, _, _, hlLi, core, sy, e₀, h₀, _, h₁, _, hc, hA, family⟩ :=
    allDepths i hi
  refine (Γ.physical_joint_of_retained hn green c R η hη obs hδ i hi hs Qs
    (hlLi.trans late) P hε he core sy family).elim fun Qf pick => ?_
  refine (pick p q hp hp₂ hq hqm).elim fun Cr atColumns => ?_
  let E := conormalEvaluation Qf (2*P.D)
  let G := conormalTransverseChart Qf (conormalAlpha_pos P.hD) (mYb P.b)
  let δg := δ/(2:ℝ)^i
  let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ obs p (q+(j:ℝ)/2) δg j
  let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ obs p (q+(j:ℝ)/2) δg j
  let J := fun j => conormalDriftRadialGate Qf (conormalAlpha_pos P.hD) (mYb P.b)
    (d j) (sg j) P.scales.pos j
  let W := twoHoleColumnMult L (Γ.twoHoleWeightRep η hη c R Z ζ obs (-p) (-(q+1/2)))
  let root := fun n z => Γ.twoHoleDepthSmoothMask c R δ i
    (Γ.twoHoleWeightMul η c R Z ζ obs p q (Γ.twoHoleGaugedAngularTail hn c R ζ n z))
  have price := physical_output_price_le e₀ h₀ h₁ hc hA
  exact physical_joint_export (ipF := physicalGraphIP E (mYb P.b)) G J P.scales.χ
    (W.compLpL 2 volX) Cr.column Qs.evaluation root price
    (Γ.physical_root_measurable hn η c R Z ζ obs p q δ i) atColumns.1 atColumns.2.2 k hk

end ThermalCrystals.Ground.GroundCell
