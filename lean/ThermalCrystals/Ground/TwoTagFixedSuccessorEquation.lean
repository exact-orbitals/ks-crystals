module

public import ThermalCrystals.Ground.TwoTagJointCoreEquation
public import ThermalCrystals.Ground.TwoTagSquaredSuccessorCore

/-! The two-tag equation in the second-tag cusp gauge against compact energy tests fixed by the
successor mask. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace ThermalCrystals.Ground.GroundCell
open ColumnRegularity Interacting LiftRegularity Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "C6" => Euclid 6
local notation "μP" => (volume : Measure P)
local notation "μ6" => (volume : Measure C6)

variable (Γ : GroundCell M l hl) {c R : Phys} {δ C : ℝ} {last : ℕ}
variable {hN : M.q*l^3 = (M.q*l^3-2)+2}
variable {green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
variable (Q₀ : Γ.NormingExteriorForm (n := M.q*l^3-2) hN green
  (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
  (((8 * δ) / (2 : ℝ)^last) / (l : ℝ)) C)

local instance coreEquationReal : InnerProductSpace ℝ Q₀.Carrier := by
  letI : NormedAddCommGroup Q₀.Carrier := Q₀.normed
  letI : InnerProductSpace ℂ Q₀.Carrier := Q₀.hilbert
  exact InnerProductSpace.rclikeToReal ℂ Q₀.Carrier
local instance coreEquationKineticReal : InnerProductSpace ℝ K :=
  InnerProductSpace.rclikeToReal ℂ K

set_option maxHeartbeats 4800000 in
/-- The two-tag equation with the second-tag cusp gauge, tested on a compact
energy graph whose values are fixed by the mask of depth `i + 1`. The
column is masked at depth at least `i + 2`. -/
theorem twoTag_yGauge_fixedSuccessor_equation (hn : 2 ≤ N) (Z ζ : ℝ)
    (hδ : 0 < δ) (i : ℕ) (depth : i+2 ≤ last)
    (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c ∈ tsupport cut.χ → x ∈ ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R ∈ tsupport cut.η → y ∈ ball 0 (greenInjectivityRadius S))
    {U : Set C6} (openU : IsOpen U)
    (pt : ∀ z ∈ U, (cut.χ =ᶠ[𝓝 ((jointTagCoords z).1+c)] fun _ => 1) ∧
      (cut.η =ᶠ[𝓝 ((jointTagCoords z).2+R)] fun _ => 1))
    (t : energyGraph 6 (Q₀.evaluation.restrictScalars ℝ))
    (inside : InteriorEnergyTest (Q₀.evaluation.restrictScalars ℝ) U t)
    (fixed : ∀ᵐ z : C6 ∂μ6, Γ.twoHoleDepthSmoothMask c R δ (i+1)
      (energyValue (Q₀.evaluation.restrictScalars ℝ) t z) =
        energyValue (Q₀.evaluation.restrictScalars ℝ) t z) :
    let p := twoTagCoreRows Q₀.evaluation t
    let X := reducePosition S c
    let Y := reducePosition S R
    let T := Γ.twoHoleDepthSmoothMask c R δ last
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun x y => Γ.twoColumn hn (X+greenProjection S x,Y+greenProjection S y)
    let dF := fun x (i : Fin 3) y => Γ.twoColumnGradSecond hn i (X+greenProjection S x,Y+greenProjection S y)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let ux := fun (i : Fin 3) (z : P) =>
      cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let u := Fin.addCases (motive := fun _ => P → K) ux uy
    let w := fun z : P => Q₀.evaluation (p.1 (jointTagCoords.symm z))
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n := ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z.1 z.2)) (w z))
    let dr := fun z : P => m z • T (ζ • ∑ i : Fin 3, cuspDirection i z.2 • cuspGaugeD ζ (F z.1) (dF z.1) i z.2)
    let po := fun z : P => m z • T (cuspGauge ζ z.2 • ((Z/‖z.1‖) • F z.1 z.2))
    let ma := fun z : P => m z • T (cuspGauge ζ z.2 • ((ζ^2/2) • F z.1 z.2))
    Integrable q μP ∧ Integrable (fun z => ⟪w z, dr z⟫_ℂ) μP ∧
      Integrable (fun z => ⟪w z, po z⟫_ℂ) μP ∧ Integrable (fun z => ⟪w z, ma z⟫_ℂ) μP ∧
      (2:ℂ)⁻¹ * (∑ j : Fin 6, ∫ z : C6, ⟪(p.2 j) z,u j (jointTagCoords z)⟫_ℂ) +
        (∫ z, q z) + (∫ z, ⟪w z,dr z⟫_ℂ) - (∫ z, ⟪w z,po z⟫_ℂ) - (∫ z, ⟪w z,ma z⟫_ℂ) = 0 := by
  classical
  intro p X Y T m F dF f dy ux uy u w q dr po ma
  let ρ : ℝ := ((8 * δ) / (2 : ℝ)^last) / (l : ℝ)
  let σ : ℝ := ((8 * δ) / (2 : ℝ)^(i+1)) / (l : ℝ)
  let A : Q₀.Carrier →L[ℂ] K := Q₀.evaluation
  let I : Q₀.Carrier →L[ℝ] K := A.restrictScalars ℝ
  let b := twoHoleSmoothRep ns X Y σ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have widths : 2*ρ ≤ σ := by
    have expord : (2 : ℝ)^(i+2) ≤ (2 : ℝ)^last := pow_le_pow_right₀ (by norm_num) depth
    have le₀ : ρ ≤ ((8 * δ) / (2 : ℝ)^(i+2)) / (l : ℝ) := by
      apply div_le_div_of_nonneg_right _ hl0.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) expord
    have eq : 2 * (((8 * δ) / (2 : ℝ)^(i+2)) / (l : ℝ)) = σ := by
      dsimp [σ]
      rw [show i+2=(i+1)+1 by omega, pow_succ (2:ℝ) (i+1)]
      field_simp
    rw [←eq]
    exact mul_le_mul_of_nonneg_left le₀ (by norm_num)
  have pad (v : SectorConfig ns) : twoHoleSmoothRep ns X Y ρ v * b v = b v := by
    rw [mul_comm]
    exact twoHoleSmooth_mul_of_two_le hr widths (0,0,0,v)
  obtain ⟨L, _, hp⟩ := Γ.twoTag_squaredSuccessor_test_core Q₀ i openU t inside fixed
  have read : ⇑(energyValue I t) =ᵐ[μ6] fun z : C6 => A (p.1 z) :=
    I.coeFn_compLpL (energyTransverse I t)
  have fixFlat : ∀ᵐ z : C6 ∂μ6,
      twoHoleColumnMult S b (A (p.1 z)) = A (p.1 z) := by
    filter_upwards [read, fixed] with z h hz
    have e := twoHoleColumnMult_smoothRep S ns X Y σ (A (p.1 z))
    exact e.trans ((congrArg (Γ.twoHoleDepthSmoothMask c R δ (i+1)) h.symm).trans (hz.trans h))
  have preserve : MeasurePreserving (⇑jointTagCoords.symm) μP μ6 :=
    MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving
  have fix : ∀ᵐ z : P ∂μP, twoHoleColumnMult S b (w z) = w z :=
    preserve.quasiMeasurePreserving.ae fixFlat
  have dom : ∀ᵐ z : P ∂μP, TwoHoleFormDomain X Y ρ (w z) :=
    .of_forall fun z => (Q₀.mem_domain_iff _).mpr ⟨p.1 (jointTagCoords.symm z), rfl⟩
  exact Γ.twoColumn_yGauge_closedCore_equation hn c R Z ζ ρ green cut ix iy
    (twoHoleSmoothFirstDerivatives S ns X Y σ) (twoHoleSmoothRep_perm ns X Y σ)
    pad Q₀.evaluation pt p hp dom fix

end ThermalCrystals.Ground.GroundCell
