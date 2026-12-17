import ThermalCrystals.Ground.GenericMultiplierTagDerivatives
import ThermalCrystals.Ground.GenericTwoTagChartColumn

/-! # Joint physical chart gradients of ground-weighted sector families -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard ColumnEngine
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "NN" => M.q*l^3

/-- Joint six-dimensional H¹ chart derivatives for an arbitrary family of sector H¹ states,
including the three derivatives of either original tag. -/
theorem twoFamily_jointChart_H1 (Γ : GroundCell M l hl) (hN : 2 ≤ M.q*l^3) (u : ℕ → SpaceSpinL2 S NN) (hu : ∀ k, sectorMemH1 S (u k)) (b b' : Fin 3 → ℝ)
    {χ η : Phys → ℝ} (sχ : ContDiff ℝ ∞ χ) (sη : ContDiff ℝ ∞ η) (cχ : HasCompactSupport χ)
    (cη : HasCompactSupport η) (iχ : tsupport χ ⊆ hardyChartRegion S b) (iη : tsupport η ⊆ hardyChartRegion S b') :
    let f := twoTagChartLift S χ η (Γ.twoLevelColumn hN u)
    let dx := fun j z => twoTagChartLift S (fun x => gradient χ x j) η (Γ.twoLevelColumn hN u) z +
      twoTagChartLift S χ η (Γ.twoLevelColumn hN (fun k => hardySectorGradient S (u k) (tagSlotFirst (n := NN-2) (by omega)) j)) z
    let dy := fun j z => twoTagChartLift S χ (fun y => gradient η y j) (Γ.twoLevelColumn hN u) z +
      twoTagChartLift S χ η (Γ.twoLevelColumn hN (fun k => hardySectorGradient S (u k) (tagSlotSecond (n := NN-2) (by omega)) j)) z
    MemLp (fun z => f (jointTagCoords z)) 2 volume ∧
      (∀ j : Fin 6, MemLp (fun z => Fin.addCases (motive := fun _ => Phys × Phys → ColumnSpace' S (M.q*l^3-2)) dx dy j (jointTagCoords z)) 2 volume) ∧
      HasHilbertWeakGradientN (fun z => f (jointTagCoords z)) (fun j z => Fin.addCases dx dy j (jointTagCoords z)) := by
  dsimp only
  have f := twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoLevelColumn_memLp hN u)
  have dx (j : Fin 3) := ((twoTagChartLift_memLp S b b' (twoTag_cutoff_gradient sχ cχ j).1 sη.continuous
    (twoTag_cutoff_gradient sχ cχ j).2.1 cη ((twoTag_cutoff_gradient sχ cχ j).2.2.trans iχ) iη (Γ.twoLevelColumn_memLp hN u))).add
    (twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoLevelColumn_memLp hN (fun k => hardySectorGradient S (u k) (tagSlotFirst (n := NN-2) (by omega)) j)))
  have dy (j : Fin 3) := ((twoTagChartLift_memLp S b b' sχ.continuous (twoTag_cutoff_gradient sη cη j).1 cχ
    (twoTag_cutoff_gradient sη cη j).2.1 iχ ((twoTag_cutoff_gradient sη cη j).2.2.trans iη) (Γ.twoLevelColumn_memLp hN u))).add
    (twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoLevelColumn_memLp hN (fun k => hardySectorGradient S (u k) (tagSlotSecond (n := NN-2) (by omega)) j)))
  refine ⟨f.comp_measurePreserving jointTagCoords_preserving,?_,?_⟩
  · intro j
    refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.addCases_left,Function.comp_def,Pi.add_apply] using (dx j).comp_measurePreserving jointTagCoords_preserving
    · simpa only [Fin.addCases_right,Function.comp_def,Pi.add_apply] using (dy j).comp_measurePreserving jointTagCoords_preserving
  · exact jointTag_weakGradient_of_slices (f.locallyIntegrable (by norm_num))
      (fun j => (dx j).locallyIntegrable (by norm_num)) (fun j => (dy j).locallyIntegrable (by norm_num))
      (Γ.family_productChart_first hN u hu b b' χ η sχ cχ iχ iη)
      (Γ.family_productChart_second hN u hu b b' χ η sη cη iχ iη)

end GroundCell
end ThermalCrystals.Ground
