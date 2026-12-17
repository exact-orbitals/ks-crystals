import ThermalCrystals.Ground.PhysicalGroundModeEntry
import ThermalCrystals.Ground.PhysicalOriginalModeProjection
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier
import ThermalCrystals.Ground.PhysicalFrozenCuspModes

/-! # The doubly gauged mixed-energy equation of the actual two-site ground column -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
local notation "volP" => (volume : Measure (Phys × Phys))
local notation "volY" => (volume : Measure Phys)
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "Kₛ" => ColumnSpace' S ns

/-- For every mode of the original two-column ground state, remove the first-site
Coulomb pole with its actual charge. The remaining ambient source is the
projection of the physical mass, shift, signed drift and spectator commutator.
The form-dual remainder is the frozen second-tag remainder on the same graph.
Every supported mixed test in the chart can see the first nucleus. -/
theorem twoColumn_gauged_mode_equation (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (ha : 0<a) (hD : 1≤D)
    (hb : 0<b) (small : b≤a) (width : 0<δ) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    (px : ∀ x∈ball (0:Phys) b, cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y∈ball (0:Phys) b, cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    ∃ U : Lp Q.Carrier 2 volP,
      ((fun z => Q.evaluation (U z)) =ᵐ[volP] (Γ.physicalFrozenModeData hn F G cut U).value) ∧
      GaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) (F.varyingDomain ha hD) (measurableSet_ball (x:=(0:Phys)) (ε:=b)) b C
      (twoHoleSiteCharge M l hl (greenProjection S c)) (Γ.physicalFrozenModeData hn F G cut U) := by
  obtain ⟨U,rep,orig⟩ := Γ.twoColumn_original_frozen_chart hn F G ha hD small width cut ix iy
  let mV := measurableSet_ball (x:=(0:Phys)) (ε:=b)
  have chart := orig mV ball_subset_closedBall (isCompact_closedBall (0:Phys) b) Subset.rfl px py
  refine ⟨U,rep,PhysicalFrozenChartLaw.gauged_modes Q.evaluation (physicalEvaluation_injective Q) (F.lp 0 Fin.elim0)
    (F.varyingDomain ha hD) mV hb (Γ.physicalFrozenModeData hn F G cut U) chart ?_⟩
  exact Γ.physicalFrozenModeData_project_source hn F G cut U

end GroundCell
end ThermalCrystals.Ground
