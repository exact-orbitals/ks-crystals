import ThermalCrystals.Ground.PhysicalConormalJointJets
import ThermalCrystals.Ground.PhysicalConormalIntegrateJets

/-! # The true frozen spectator chart integrated over the second tag -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity ColumnEngine

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "V" => Lp Q.Carrier 2 volY

/-- Each integrated matrix element has all x derivatives on the physical ball.
The operator-norm majorant keeps exactly the supplied order-dependent constants
and the two transverse column norms. -/
theorem PhysicalSecondTagFields.integrated_form_jets (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ba : b≤a) (nn : ∀ i, 0≤K i)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀ ⊆ ball 0 b)
    (u v : V) :
    let H := fun x : Phys => ∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)
    ContDiffOn ℝ ∞ H (ball 0 b) ∧ ∀ i x, ‖x‖<b →
      ‖iteratedFDeriv ℝ i H x‖ ≤ K i*(‖u‖*‖v‖) := by
  apply integrate_transverse_jets nn mY cap u v (fun y => referenceChartPair Q (u y) (v y))
  · intro y _ z hz
    exact (F.chart.regular _ _ z ((mem_ball_zero_iff.mp hz).le.trans ba)).contDiffWithinAt
  · intro y _ i z hz
    exact F.chart.jets i _ _ z ((mem_ball_zero_iff.mp hz).le.trans ba)
  · intro i x hx
    exact F.jointJets_measurable G ba i hx.le mY (fun y hy => (mem_ball_zero_iff.mp (cap hy)).le) u v

end ThermalCrystals.Ground.GroundCell
