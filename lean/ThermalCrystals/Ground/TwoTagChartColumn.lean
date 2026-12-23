module

public import ThermalCrystals.Ground.TwoTagChartGradient
public import ThermalCrystals.Ground.TwoColumnChartGradient

/-! # Full six-dimensional chart gradient of the two-annihilation column -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground
open Interacting ForceBalance ColumnRegularity

/-- Product-chart lift of a column on the two periodic tag positions. -/
def twoTagChartLift {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (S : Lattice)
    (χ η : Phys → ℝ) (F : Cell × Cell → K) (z : Phys × Phys) : K :=
  (χ z.1 * η z.2) • F (S.lift id z.1, S.lift id z.2)

theorem twoTagChartLift_memLp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : Lattice) (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ} (sχ : Continuous χ) (sη : Continuous η)
    (cχ : HasCompactSupport χ) (cη : HasCompactSupport η) (iχ : tsupport χ ⊆ hardyChartRegion S b)
    (iη : tsupport η ⊆ hardyChartRegion S b') {F : Cell × Cell → K}
    (mf : MemLp F 2 ((cellMeasure S).prod (cellMeasure S))) : MemLp (twoTagChartLift S χ η F) 2 volume := by
  let U := hardyChartRegion S b ×ˢ hardyChartRegion S b'
  have hm (t : Fin 3 → ℝ) : MeasurableSet (hardyChartRegion S t) :=
    (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have mr := mf.comp_measurePreserving ((project_chart_preserving S b).prod (project_chart_preserving S b'))
  rw [Measure.prod_restrict] at mr
  let a := fun z : Phys × Phys => χ z.1 * η z.2
  have ma : MemLp a ∞ (volume.restrict U) := by
    obtain ⟨C,hC⟩ := cχ.exists_bound_of_continuous sχ
    obtain ⟨D,hD⟩ := cη.exists_bound_of_continuous sη
    apply memLp_top_of_bound ((sχ.comp continuous_fst).mul (sη.comp continuous_snd)).aestronglyMeasurable (C*D)
    exact .of_forall fun z => (norm_mul (χ z.1) (η z.2)).le.trans (mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg (χ z.1)).trans (hC z.1)))
  have mul : MemLp (twoTagChartLift S χ η F) 2 (volume.restrict U) := ma.smul mr
  have cut : U.indicator (twoTagChartLift S χ η F) = twoTagChartLift S χ η F := by
    funext z
    by_cases hz : z ∈ U
    · exact indicator_of_mem hz _
    rw [indicator_of_notMem hz]
    by_cases h : z.1 ∈ hardyChartRegion S b
    · have h₂ : z.2 ∉ hardyChartRegion S b' := fun h₂ => hz ⟨h,h₂⟩
      simp [twoTagChartLift,image_eq_zero_of_notMem_tsupport (fun hs => h₂ (iη hs))]
    · simp [twoTagChartLift,image_eq_zero_of_notMem_tsupport (fun hs => h (iχ hs))]
  rw [←cut,memLp_indicator_iff_restrict ((hm b).prod (hm b')).nullMeasurableSet]
  exact mul

theorem twoTag_cutoff_gradient {χ : Phys → ℝ} (sm : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (j : Fin 3) : Continuous (fun x => gradient χ x j) ∧ HasCompactSupport (fun x => gradient χ x j) ∧
      tsupport (fun x => gradient χ x j) ⊆ tsupport χ := by
  have hs : ContDiff ℝ ∞ (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.contDiff.comp (sm.fderiv_right (by simp))
  refine ⟨((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Phys →L[ℝ] ℝ).contDiff.comp hs).continuous,?_,?_⟩
  · exact ((hc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Phys).symm)).comp_left
      (g := fun v : Phys => v j) (by simp)
  · exact (tsupport_comp_subset (g := fun v : Phys => v j) (by simp) _).trans
      ((tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ Phys).symm) (map_zero _) _).trans (tsupport_fderiv_subset ℝ))

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- Both tagged weak derivatives of the two-column belong to the joint Cartesian
H¹ graph after interior localization. The six ordered components include the corresponding
chart-cutoff derivative and the original sector-gradient column, including the cutoff overlap. -/
theorem twoColumn_jointChart_H1 (Γ : GroundCell M l hl) (hN : 2 ≤ M.q*l^3) (b b' : Fin 3 → ℝ)
    {χ η : Phys → ℝ} (sχ : ContDiff ℝ ∞ χ) (sη : ContDiff ℝ ∞ η) (cχ : HasCompactSupport χ)
    (cη : HasCompactSupport η) (iχ : tsupport χ ⊆ hardyChartRegion S b) (iη : tsupport η ⊆ hardyChartRegion S b') :
    let f := twoTagChartLift S χ η (Γ.twoColumn hN)
    let dx := fun j z => twoTagChartLift S (fun x => gradient χ x j) η (Γ.twoColumn hN) z +
      twoTagChartLift S χ η (Γ.twoColumnGradFirst hN j) z
    let dy := fun j z => twoTagChartLift S χ (fun y => gradient η y j) (Γ.twoColumn hN) z +
      twoTagChartLift S χ η (Γ.twoColumnGradSecond hN j) z
    MemLp (fun z => f (jointTagCoords z)) 2 volume ∧
      (∀ j : Fin 6, MemLp (fun z => Fin.addCases (motive := fun _ => Phys × Phys → ColumnSpace' S (M.q*l^3-2)) dx dy j (jointTagCoords z)) 2 volume) ∧
      HasHilbertWeakGradientN (fun z => f (jointTagCoords z)) (fun j z => Fin.addCases dx dy j (jointTagCoords z)) := by
  dsimp only
  have f := twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoColumn_memLp hN)
  have dx (j : Fin 3) := ((twoTagChartLift_memLp S b b' (twoTag_cutoff_gradient sχ cχ j).1 sη.continuous
    (twoTag_cutoff_gradient sχ cχ j).2.1 cη ((twoTag_cutoff_gradient sχ cχ j).2.2.trans iχ) iη (Γ.twoColumn_memLp hN))).add
    (twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoColumnGradFirst_memLp hN j))
  have dy (j : Fin 3) := ((twoTagChartLift_memLp S b b' sχ.continuous (twoTag_cutoff_gradient sη cη j).1 cχ
    (twoTag_cutoff_gradient sη cη j).2.1 iχ ((twoTag_cutoff_gradient sη cη j).2.2.trans iη) (Γ.twoColumn_memLp hN))).add
    (twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη iχ iη (Γ.twoColumnGradSecond_memLp hN j))
  refine ⟨f.comp_measurePreserving jointTagCoords_preserving,?_,?_⟩
  · intro j
    refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.addCases_left,Function.comp_def,Pi.add_apply] using (dx j).comp_measurePreserving jointTagCoords_preserving
    · simpa only [Fin.addCases_right,Function.comp_def,Pi.add_apply] using (dy j).comp_measurePreserving jointTagCoords_preserving
  · exact jointTag_weakGradient_of_slices (f.locallyIntegrable (by norm_num))
      (fun j => (dx j).locallyIntegrable (by norm_num)) (fun j => (dy j).locallyIntegrable (by norm_num))
      (Γ.twoColumn_productChart_weakGradient_first hN b b' χ η sχ cχ iχ iη)
      (Γ.twoColumn_productChart_weakGradient_second hN b b' χ η sη cη iχ iη)

end GroundCell
end ThermalCrystals.Ground
