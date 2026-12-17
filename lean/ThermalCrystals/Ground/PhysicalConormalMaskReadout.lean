import ThermalCrystals.Ground.PhysicalConormalColumn
import ThermalCrystals.Ground.GenericAngularGroundGraphTest
/-! # The physical squared transverse mask and radial drift in the conormal graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private map_scaled from ThermalCrystals.Ground.PhysicalConormalGate
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C α : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C) (ha : 0<α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n
local notation "μ" => (volume : Measure Phys)
local notation "E" => conormalEvaluation Q α
local notation "G" => conormalTransverseChart Q ha mY


/-- The squared spectral test at a normalized ground-chart graph vector has the
literal test and three differentiated test functions in the native Γ tensor law. -/
theorem conormal_gate_squared_readout {g : Rep n} (d : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) (v : graph (embed E mY)) :
    let J := conormalGate Q ha mY d sg η sm comp
    let F := twoHoleColumnMult S g
    let e := embed E mY v.val.fst
    let V := fun y : Phys => (η y)^2 • e y
    let V' := fun (i : Fin 3) (y : Phys) => cutoffPartial (fun y => (η y)^2) i y • e y + (η y)^2 • (v.val.snd i : Lp K 2 μ) y
    let W := J.full (J.full v)
    (⇑((G).kinetic W) =ᵐ[μ] fun y => F (F (V y))) ∧
      ∀ i, ⇑((G).dy i W) =ᵐ[μ] fun y => F (F (V' i y)) := by
  have dom (q : Q.Carrier) := (conormalEvaluation_domain Q ha _).2 ⟨q,rfl⟩
  exact transverseGraph_squared_tensor_ae E (conormalEvaluation_injective Q ha) dom mY
    (conormalSpectatorMap Q d sg) (twoHoleColumnMult S g) (map_scaled Q d sg)
    (isSelfAdjoint_twoHoleColumnMult S g).adjoint_eq sm comp v

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask.Velocity
open TransverseDomain
variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 (volume : Measure Phys)

omit [CompleteSpace F] [CompleteSpace Q] in
/-- Reading the zero-centred native velocity gives exactly the Cartesian
three-component cusp drift of the corresponding Hilbert graph vector. -/
theorem at_cusp {G : AngularChartDomain F Q H 3} {J : G.Mask} (V : J.Velocity) (radial : V.row=radialVelocity 0) (w : F) :
    ⇑(V.derivative w) =ᵐ[volume] fun y : Phys => ∑ i : Fin 3, cuspDirection i y • (G.dy i w) y := by
  have read : V.derivative w=radialVelocity 0 (fun i => G.dy i w) :=
    congrArg (fun T => T (fun i => G.dy i w)) radial
  rw [read]
  exact (radialVelocity_ae 0 (fun i => G.dy i w)).mono fun y hy => hy.trans
    (Finset.sum_congr rfl fun i _ => by rw [radialComponent,sub_zero]; rfl)
end ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask.Velocity
