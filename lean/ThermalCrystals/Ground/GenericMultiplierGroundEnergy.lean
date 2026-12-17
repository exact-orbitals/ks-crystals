import ThermalCrystals.Ground.GenericMultiplierGroundKinetic
import ThermalCrystals.Ground.GenericMultiplierGroundPoleEnergy
import ThermalCrystals.Ground.GenericTwoTagExteriorGate

/-! # Shifted form energy of an actual localized two-tag ground column -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine SharedWard
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "tags" => (volume : Measure (Phys × Phys))

/-- The original tested ground equation evaluated on a symmetric spectator gate.
The two physical Coulomb poles are absorbed into the same six-dimensional kinetic
energy, leaving one quarter of that kinetic energy on the left. The two losses
are the spectator and tag derivatives of the localization. -/
theorem twoColumn_shifted_gate_energy (Γ : GroundCell M l hl) (hn : 2≤N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (Z ζ : ℝ) (hZ : 0≤Z) (hζ : 0≤ζ)
    (g : GateKinetic.Rep (N-2)) (G : GateKinetic.FirstDerivatives S g)
    (sym : ∀ (π : Equiv.Perm (Fin (N-2))) q, g (q ∘ π) = g q)
    (cut : FieldTagCutoffs S)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S))
    (σ : ℝ) :
    let J := twoHoleColumnMult S g
    let F := fun z : Phys × Phys => Γ.twoColumn hn (greenProjection S z.1, greenProjection S z.2)
    let m := fun z : Phys × Phys => cut.χ z.1*cut.η z.2
    let mass := fun z => ‖J (m z • F z)‖^2
    let q := fun z => (m z)^2*Γ.twoHoleRegularForm (n:=N-2) (by omega) green
      (greenProjection S c) (greenProjection S R) Z ζ (z.1-c) (z.2-R) (J (F z)) + σ*mass z
    let kin := ∑ j, ‖(Γ.fieldChartJet hn cut J Γ.cell.ψ).2 j‖^2
    let tagLoss := ∑ j, ‖Γ.fieldChartMaskD hn cut J j Γ.cell.ψ‖^2
    let loss := fun z => (1/2:ℝ)*∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) (m z • F z)‖^2
    let pole := fun z => Z*(mass z/‖z.1-c‖)+ζ*(mass z/‖z.2-R‖)
    Integrable q tags ∧ Integrable mass tags ∧ Integrable loss tags ∧ Integrable pole tags ∧
    ((∫ z, q z ∂tags)+kin/2 = (∫ z, loss z ∂tags)+tagLoss/2+(∫ z, pole z ∂tags)+σ*(∫ z, mass z ∂tags)) ∧
    ((∫ z, q z ∂tags)+kin/4 ≤ (∫ z, loss z ∂tags)+tagLoss/2+((2*(Z+ζ))^2+σ)*(∫ z, mass z ∂tags)) := by
  intro J F m mass q kin tagLoss loss pole
  let reg := fun z : Phys × Phys => (m z)^2*Γ.twoHoleRegularForm (n:=N-2) (by omega) green
    (greenProjection S c) (greenProjection S R) Z ζ (z.1-c) (z.2-R) (J (F z))
  have src := twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy
    cut.ix cut.iy (Γ.twoColumn_memLp hn)
  have im : Integrable mass tags := (memLp_two_iff_integrable_sq_norm
    (J.comp_memLp' src).aestronglyMeasurable).mp (J.comp_memLp' src)
  have gap : ‖Γ.fieldChartValue hn cut J Γ.cell.ψ‖^2 = ∫ z, mass z ∂tags := Γ.fieldChart_mass_eq hn cut J
  have kinEq := Γ.twoColumn_masked_tag_kinetic hn cut J
  dsimp only at kinEq
  rw [show J.adjoint = J from (isSelfAdjoint_twoHoleColumnMult S g).adjoint_eq] at kinEq
  obtain ⟨_,_,ir,ip,il,bal⟩ := Γ.twoColumn_tested_gate_energy hn green c R Z ζ hZ hζ g G sym cut.b cut.d
    cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy gx gy
  change _ + _ + (∫ z, reg z ∂tags) = (∫ z, pole z ∂tags)+(∫ z, loss z ∂tags) at bal
  rw [kinEq] at bal
  change (1/2:ℝ)*(kin-tagLoss)+(∫ z, reg z ∂tags) = _ at bal
  have hq : ∫ z, q z ∂tags = (∫ z, reg z ∂tags)+σ*(∫ z, mass z ∂tags) := by
    rw [←integral_const_mul σ,←integral_add (f:=reg) (g:=fun z => σ*mass z) ir (im.const_mul σ)]
  have exactEq : (∫ z, q z ∂tags)+kin/2 =
      (∫ z, loss z ∂tags)+tagLoss/2+(∫ z, pole z ∂tags)+σ*(∫ z, mass z ∂tags) := by linarith
  refine ⟨ir.add (im.const_mul σ),im,il,ip,exactEq,?_⟩
  have hp := Γ.twoColumn_chart_pole_energy hn cut J c R Z ζ hZ hζ
  change (∫ z, pole z ∂tags) ≤ 2*(Z+ζ)*Real.sqrt kin*Real.sqrt (‖Γ.fieldChartValue hn cut J Γ.cell.ψ‖^2) at hp
  rw [gap] at hp
  have hk : 0 ≤ kin := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let a := 2*(Z+ζ)
  let b := ∫ z, mass z ∂tags
  have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have yh : a*Real.sqrt kin*Real.sqrt b ≤ kin/4+a^2*b := by
    have e := sq_nonneg (Real.sqrt kin/2-a*Real.sqrt b)
    nlinarith only [e,Real.sq_sqrt hk,congrArg (a^2*·) (Real.sq_sqrt hb)]
  change _ ≤ (∫ z, loss z ∂tags)+tagLoss/2+(a^2+σ)*b
  change _ ≤ a*Real.sqrt kin*Real.sqrt b at hp
  change _ = (∫ z, loss z ∂tags)+tagLoss/2+(∫ z, pole z ∂tags)+σ*b at exactEq
  linarith only [exactEq,hp.trans yh]

end GroundCell
end ThermalCrystals.Ground
