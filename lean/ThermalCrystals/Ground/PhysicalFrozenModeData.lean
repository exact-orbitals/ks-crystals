import ThermalCrystals.Ground.PhysicalRealProductTests
import ThermalCrystals.Ground.PhysicalFrozenToMode

/-! # The fields used by both sides of the physical mode equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine LiftRegularity GroundCell PhysicalBoundary GateKinetic
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)

/-- Joint real-Hilbert representatives before mode projection. The commutator
remains in the ambient column and the x-dependent potential remains in the
spectator form dual. -/
structure FrozenModeData (Q H : Type*) where
  value : P → H
  dx : Fin 3 → P → H
  dy : Fin 3 → P → H
  frozen : P → Q
  remainder : P → Q
  drift : P → H
  pole : P → H
  mass : P → H
  commutator : P → H

def FrozenModeData.ambient {Q H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : FrozenModeData Q H) (C : ℝ) (z : P) : H :=
  D.pole z+D.mass z+C • D.value z-D.drift z+D.commutator z

def FrozenModeData.realTest {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (D : FrozenModeData Q H) (C : ℝ)
    (φ : Phys → ℝ) (v : Phys → H) (dv : Fin 3 → Phys → H) (q : Phys → Q) : Prop :=
  let kx := fun i (z : P) => inner ℝ (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2) (D.dx i z)
  let ky := fun i (z : P) => inner ℝ (φ z.1 • dv i z.2) (D.dy i z)
  let f := fun z : P => inner ℝ (φ z.1 • q z.2) (D.frozen z)
  let a := fun z : P => inner ℝ (φ z.1 • v z.2) (D.ambient C z)
  let r := fun z : P => inner ℝ (φ z.1 • q z.2) (D.remainder z)
  (∀ i, Integrable (kx i) μ ∧ Integrable (ky i) μ) ∧ Integrable f μ ∧ Integrable a μ ∧ Integrable r μ ∧
    (1/2:ℝ)*(∑ i, ∫ z, kx i z)+(1/2:ℝ)*(∑ i, ∫ z, ky i z)+(∫ z, f z)=(∫ z, a z)-(∫ z, r z)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
variable (hn : 2≤M.q*l^3) {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
variable {hN : M.q*l^3=M.q*l^3-2+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δ C}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "Kₛ" => ColumnSpace' S ns
variable (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (cut : FieldTagCutoffs (Λ.supercell l hl))

def physicalFrozenModeData (U : Lp Q.Carrier 2 μ) : FrozenModeData Q.Carrier Kₛ :=
  let X := greenProjection S c
  let Y := greenProjection S R
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let T := twoHoleSmoothMask S ns X Y δ
  let D₀ := twoHoleSmoothDerivatives S ns X Y δ
  let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
  let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
  let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
  let uy := fun i (z : P) => cuspGaugeD ζ (f (z.1+c)) (d (z.1+c)) i z.2
  { value := u
    dx := fun i z => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    dy := uy
    frozen := fun z => F.op 0 Fin.elim0 z.2 (U z)
    remainder := fun z => G.remainder 0 Fin.elim0 z (U z)
    drift := fun z => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    pole := fun z => (Z/‖z.1‖) • u z
    mass := fun z => (ζ^2/2) • u z
    commutator := fun z => (cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge ζ z.2) • spectatorCommutator D₀
      (Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2)) }

theorem physicalFrozenModeData_inputs (U : Lp Q.Carrier 2 μ) :
    let data := Γ.physicalFrozenModeData hn F G cut U
    MemLp data.value 2 μ ∧ MemLp data.pole 2 μ ∧ MemLp data.mass 2 μ ∧ MemLp data.drift 2 μ ∧
    MemLp data.commutator 2 μ ∧ MemLp (data.ambient C) 2 μ := by
  intro data
  let X := greenProjection S c
  let Y := greenProjection S R
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let T := twoHoleSmoothMask S ns X Y δ
  have h := Γ.twoColumn_frozen_ambient_source hn c R C Z ζ cut T
  have u := (Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut).1
  have k := Γ.twoColumn_gauged_spectator_source_memLp hn (twoHoleSmoothDerivatives S ns X Y δ) cut c R ζ
  exact ⟨u,h.1,h.2.2.1,h.2.1,k,h.2.2.2.1.add k⟩

theorem physicalFrozenModeData_value (U : Lp Q.Carrier 2 μ)
    (rep : (fun z => Q.evaluation (U z)) =ᵐ[μ] fun z =>
      (cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge (twoHoleSiteCharge M l hl (greenProjection S R)) z.2) •
        twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ
          (Γ.twoColumn hn (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2))) :
    (fun z => Q.evaluation (U z)) =ᵐ[μ] (Γ.physicalFrozenModeData hn F G cut U).value := by
  refine rep.trans (.of_forall fun z => ?_)
  change _ = _ • Γ.chartYSlice hn _ R cut.χ cut.η Γ.cell.ψ (z.1+c) z.2
  rw [Γ.chartYSlice_physical_ground hn c R cut _ z,smul_smul]
  exact congrArg (fun t : ℝ => t • _) (mul_comm (cut.χ (z.1+c)*cut.η (z.2+R)) _)

end GroundCell
end ThermalCrystals.Ground
