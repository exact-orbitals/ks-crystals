import ThermalCrystals.Ground.GenericMultiplierTagChart
import ThermalCrystals.Ground.GenericMultiplierTagTrace
import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles

/-! # Masked Cartesian jets of the physical two-tag column and its first derivatives -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier

/-- Two independent smooth compact tag cutoffs, each within a fundamental chart. -/
structure FieldTagCutoffs (S : Lattice) where
  (b d : Fin 3 → ℝ) (χ η : Phys → ℝ)
  (sx : ContDiff ℝ ∞ χ) (sy : ContDiff ℝ ∞ η)
  (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
  (ix : tsupport χ ⊆ hardyChartRegion S b) (iy : tsupport η ⊆ hardyChartRegion S d)

namespace FieldTagCutoffs
variable {S : Lattice}
local notation "X" => ProductChartSpace 6

/-- The coordinate derivative of the product cutoff in the two-tag Cartesian order. -/
def delta (c : FieldTagCutoffs S) (j : Fin 6) (z : X) : ℝ :=
  Fin.addCases (fun a : Fin 3 => gradient c.χ (jointTagCoords z).1 a*c.η (jointTagCoords z).2)
    (fun a : Fin 3 => c.χ (jointTagCoords z).1*gradient c.η (jointTagCoords z).2 a) j

/-- The cell positions of both tags in the original absolute chart. -/
def pair (S : Lattice) (z : X) : Cell × Cell := (greenProjection S (jointTagCoords z).1, greenProjection S (jointTagCoords z).2)

theorem mem_factor {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (c : FieldTagCutoffs S)
    {F : Cell × Cell → K} (h : MemLp F 2 ((cellMeasure S).prod (cellMeasure S))) :
    MemLp (fun z => jointTagCutoff c.χ c.η z • F (pair S z)) 2 (volume : Measure X) :=
  (twoTagChartLift_memLp S c.b c.d c.sx.continuous c.sy.continuous c.cx c.cy c.ix c.iy h).comp_measurePreserving jointTagCoords_preserving

theorem mem_delta {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (c : FieldTagCutoffs S)
    {F : Cell × Cell → K} (h : MemLp F 2 ((cellMeasure S).prod (cellMeasure S))) (j : Fin 6) :
    MemLp (fun z => c.delta j z • F (pair S z)) 2 (volume : Measure X) := by
  refine Fin.addCases (m:=3) (n:=3) (fun a => ?_) (fun a => ?_) j
  · simpa only [delta,Fin.addCases_left,Function.comp_def,twoTagChartLift,pair,greenProjection] using
      (twoTagChartLift_memLp S c.b c.d (twoTag_cutoff_gradient c.sx c.cx a).1 c.sy.continuous
        (twoTag_cutoff_gradient c.sx c.cx a).2.1 c.cy ((twoTag_cutoff_gradient c.sx c.cx a).2.2.trans c.ix) c.iy h).comp_measurePreserving jointTagCoords_preserving
  · simpa only [delta,Fin.addCases_right,Function.comp_def,twoTagChartLift,pair,greenProjection] using
      (twoTagChartLift_memLp S c.b c.d c.sx.continuous (twoTag_cutoff_gradient c.sy c.cy a).1
        c.cx (twoTag_cutoff_gradient c.sy c.cy a).2.1 c.ix ((twoTag_cutoff_gradient c.sy c.cy a).2.2.trans c.iy) h).comp_measurePreserving jointTagCoords_preserving

end FieldTagCutoffs

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => ProductChartSpace 6
local notation "μ" => (volume : Measure X)

/-- The sector derivative in the physical ordered two-tag coordinate. -/
def tagFamilyD (hN : 2 ≤ N) (j : Fin 6) (u : ℕ → SpaceSpinL2 S N) : ℕ → SpaceSpinL2 S N :=
  Fin.addCases (fun (i : Fin 3) k => hardySectorGradient S (u k) (tagSlotFirst (n := N-2) (by omega)) i)
    (fun (i : Fin 3) k => hardySectorGradient S (u k) (tagSlotSecond (n := N-2) (by omega)) i) j

theorem tagFamilyD_ground_h1 (Γ : GroundCell M l hl) (hN : 2 ≤ N) (j : Fin 6) (k : ℕ) :
    sectorMemH1 S (tagFamilyD hN j Γ.cell.ψ k) := by
  refine Fin.addCases (m:=3) (n:=3) (fun a => ?_) (fun a => ?_) j <;>
    simpa only [tagFamilyD,Fin.addCases_left,Fin.addCases_right] using
      graph_gradient_memH1 S (Γ.cell.ψ k) (Γ.cell.graph k) _ a

/-- A bounded spectator operator acts on every row after the physical partial derivative.
The input may be the original ground column or any of its six first derivative families. -/
theorem twoFamily_operator_jet (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (u : ℕ → SpaceSpinL2 S N) (hu : ∀ k, sectorMemH1 S (u k)) :
    let F := fun z => Γ.twoLevelColumn hN u (FieldTagCutoffs.pair S z)
    let dF := fun j z => Γ.twoLevelColumn hN (tagFamilyD hN j u) (FieldTagCutoffs.pair S z)
    let f := fun z => J (jointTagCutoff c.χ c.η z • F z)
    let g := fun j z => J (c.delta j z • F z+jointTagCutoff c.χ c.η z • dF j z)
    MemLp f 2 μ ∧ (∀ j, MemLp (g j) 2 μ) ∧ HasHilbertWeakGradientN f g := by
  intro F dF f g
  have mv := c.mem_factor (Γ.twoLevelColumn_memLp hN u)
  have der (j : Fin 6) : MemLp (fun z => c.delta j z • F z+jointTagCutoff c.χ c.η z • dF j z) 2 μ :=
    (c.mem_delta (Γ.twoLevelColumn_memLp hN u) j).add (c.mem_factor (Γ.twoLevelColumn_memLp hN (tagFamilyD hN j u)))
  obtain ⟨_,_,w⟩ := Γ.twoFamily_jointChart_H1 hN u hu c.b c.d c.sx c.sy c.cx c.cy c.ix c.iy
  refine ⟨J.comp_memLp' mv,fun j => J.comp_memLp' (der j),chartWeak_map J mv der ?_⟩
  apply chartWeakGradient_congr_ae w (.of_forall fun _ => rfl)
  intro j
  refine Fin.addCases (m:=3) (n:=3) (fun a => ?_) (fun a => ?_) j <;>
    apply Filter.Eventually.of_forall <;> intro z <;>
    simp only [dF,F,FieldTagCutoffs.delta,tagFamilyD,Fin.addCases_left,Fin.addCases_right] <;> rfl

end GroundCell
end ThermalCrystals.Ground
