module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import ThermalCrystals.Ground.TwoHoleCoulombChart
public import ThermalCrystals.TagFibreChart

/-! # The two-tag product-test equation on displacement charts -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting ForceBalance

/-- Pull both physical displacement variables back simultaneously. A countable family of
translated fundamental charts covers every pair, so both centres and the chart
radii can be chosen independently. -/
theorem ae_twoHoleChart (S : Lattice) (c R : Cell) {P : Cell × Cell → Prop}
    (h : ∀ᵐ xy ∂(cellMeasure S).prod (cellMeasure S), P xy) :
    ∀ᵐ z : Phys × Phys ∂volume, P (c+greenProjection S z.1, R+greenProjection S z.2) := by
  let region (i : Fin 3 → ℤ) := hardyChartRegion S (fun k => (i k:ℝ))
  have meas (i : Fin 3 → ℤ) : MeasurableSet (region i) :=
    (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have cover (z : Phys) : ∃ i, z ∈ region i := by
    refine ⟨fun k => ⌈toCoord S z k⌉-1, toCoord S z, ?_, fromCoord_toCoord S z⟩
    intro k
    change toCoord S z k ∈ Ioc (((⌈toCoord S z k⌉-1:ℤ):ℝ)) ((((⌈toCoord S z k⌉-1:ℤ):ℝ))+1)
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one (toCoord S z k)], by linarith [Int.le_ceil (toCoord S z k)]⟩
  let : (cellMeasure S).IsAddLeftInvariant := by unfold cellMeasure; infer_instance
  have chart (i j : Fin 3 → ℤ) : ∀ᵐ z : Phys × Phys ∂volume, z ∈ region i ×ˢ region j →
      P (c+greenProjection S z.1, R+greenProjection S z.2) := by
    apply (ae_restrict_iff' ((meas i).prod (meas j))).mp
    change ∀ᵐ z ∂((volume : Measure Phys).prod volume).restrict (region i ×ˢ region j), _
    rw [← Measure.prod_restrict]
    have L := (measurePreserving_add_left (cellMeasure S) c).comp
      (project_chart_preserving S (fun k => (i k:ℝ)))
    have K := (measurePreserving_add_left (cellMeasure S) R).comp
      (project_chart_preserving S (fun k => (j k:ℝ)))
    exact (L.prod K).quasiMeasurePreserving.ae h
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr (chart i)
  filter_upwards [hall] with z hz
  obtain ⟨i,hi⟩ := cover z.1
  obtain ⟨j,hj⟩ := cover z.2
  exact hz i j ⟨hi,hj⟩

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The two tag Laplacians with the two bare Coulomb attractions separated. -/
def twoHoleTagGraph (hN : 2 ≤ N) (c R : Cell) (Z ζ : ℝ) (z : Phys × Phys) : ColumnSpace' S (N-2) :=
  let xy := (c+greenProjection S z.1,R+greenProjection S z.2)
  let F := E.twoColumn hN xy
  (E.twoTagKinFirst hN xy - ((Z/‖z.1‖ : ℝ):ℂ) • F) +
    (E.twoTagKinSecond hN xy - ((ζ/‖z.2‖ : ℝ):ℂ) • F)

/-- The regular spectator graph from `twoColumn_graph`, with the ground energy removed.
The potential part is the held multiplier by `ae_twoHoleRegularPotential_column`. -/
def twoHoleRestGraph (hN : 2 ≤ N) (c R : Cell) (Z ζ : ℝ) (z : Phys × Phys) : ColumnSpace' S (N-2) :=
  let xy := (c+greenProjection S z.1,R+greenProjection S z.2)
  let F := E.twoColumn hN xy
  E.twoRestKinColumn hN xy + E.twoPotentialColumn hN xy - (E.groundEnergy : ℂ) • F +
    (((Z/‖z.1‖ : ℝ):ℂ) + ((ζ/‖z.2‖ : ℝ):ℂ)) • F

/-- The strong graph holds almost everywhere in the physical `(x,y)` coordinates.
The exceptional set is independent of the charges and exterior test vectors. -/
theorem ae_twoHoleGraph (hN : 2 ≤ N) (c R : Cell) :
    ∀ᵐ z : Phys × Phys ∂volume, ∀ Z ζ : ℝ,
      E.twoHoleTagGraph hN c R Z ζ z = -E.twoHoleRestGraph hN c R Z ζ z := by
  filter_upwards [ae_twoHoleChart S c R (E.ae_twoColumn_graph_regular hN)] with z hz
  intro Z ζ
  exact eq_neg_of_add_eq_zero_left (hz Z ζ z.1 z.2)

end GroundCell
end ThermalCrystals.Ground
