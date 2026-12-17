import ThermalCrystals.Ground.GenericMultiplierTwoPole
import ThermalCrystals.Ground.GenericTwoTagChartColumn
import ThermalCrystals.Ground.GenericConormalTagFormEquation

/-! # Both bare attractions of a bounded localization of the actual ground column -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
open private tag_right_mem from ThermalCrystals.Ground.GenericMultiplierTwoPole

/-- The physical two-tag column is a separable Hilbert space, including at zero
spectator number. Its index consists of two finite spin indices and a countable level. -/
instance twoColumnSpace_separable (S : Lattice) (n : ℕ) : TopologicalSpace.SeparableSpace (ColumnSpace' S n) := by
  have : MeasurableSpace.CountablyGenerated (ColumnIndex' n) := inferInstance
  have : SFinite (columnMeasure' S n) := inferInstance
  have : IsSeparable (columnMeasure' S n) := inferInstance
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "tags" => (volume : Measure (Phys × Phys))

/-- Derivatives of the actual two-tag column on a product cutoff. The spectator
operator is an arbitrary fixed bounded operator and can be the two-hole multiplier
of a bounded field test. Coordinates are absolute; the pole centres are independent. -/
theorem twoColumn_masked_tag_poles (Γ : GroundCell M l hl) (hN : 2 ≤ N)
    (J : K →L[ℂ] K) (c R : Phys) (Z ζ : ℝ) (hZ : 0 ≤ Z) (hζ : 0 ≤ ζ)
    (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ} (sx : ContDiff ℝ ∞ χ) (sy : ContDiff ℝ ∞ η)
    (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
    (ix : tsupport χ ⊆ hardyChartRegion S b) (iy : tsupport η ⊆ hardyChartRegion S b') :
    let f := fun z => J (twoTagChartLift S χ η (Γ.twoColumn hN) z)
    let dx := fun j z => J (twoTagChartLift S (fun x => gradient χ x j) η (Γ.twoColumn hN) z+
      twoTagChartLift S χ η (Γ.twoColumnGradFirst hN j) z)
    let dy := fun j z => J (twoTagChartLift S χ (fun y => gradient η y j) (Γ.twoColumn hN) z+
      twoTagChartLift S χ η (Γ.twoColumnGradSecond hN j) z)
    let P := fun z : Phys × Phys => Z*(‖f z‖^2/‖z.1-c‖)+ζ*(‖f z‖^2/‖z.2-R‖)
    Integrable P tags ∧ (∫ z, P z ∂tags) ≤ 2*(Z+ζ)*
      Real.sqrt ((∫ z, ∑ j, ‖dx j z‖^2 ∂tags)+(∫ z, ∑ j, ‖dy j z‖^2 ∂tags))*Real.sqrt (∫ z, ‖f z‖^2 ∂tags) := by
  let u := twoTagChartLift S χ η (Γ.twoColumn hN)
  let dx := fun j z => twoTagChartLift S (fun x => gradient χ x j) η (Γ.twoColumn hN) z+
    twoTagChartLift S χ η (Γ.twoColumnGradFirst hN j) z
  let dy := fun j z => twoTagChartLift S χ (fun y => gradient η y j) (Γ.twoColumn hN) z+
    twoTagChartLift S χ η (Γ.twoColumnGradSecond hN j) z
  have hf : MemLp u 2 tags := twoTagChartLift_memLp S b b' sx.continuous sy.continuous cx cy ix iy (Γ.twoColumn_memLp hN)
  have hx (j : Fin 3) : MemLp (dx j) 2 tags :=
    (twoTagChartLift_memLp S b b' (twoTag_cutoff_gradient sx cx j).1 sy.continuous
      (twoTag_cutoff_gradient sx cx j).2.1 cy ((twoTag_cutoff_gradient sx cx j).2.2.trans ix) iy (Γ.twoColumn_memLp hN)).add
    (twoTagChartLift_memLp S b b' sx.continuous sy.continuous cx cy ix iy (Γ.twoColumnGradFirst_memLp hN j))
  have hy (j : Fin 3) : MemLp (dy j) 2 tags :=
    (twoTagChartLift_memLp S b b' sx.continuous (twoTag_cutoff_gradient sy cy j).1
      cx (twoTag_cutoff_gradient sy cy j).2.1 ix ((twoTag_cutoff_gradient sy cy j).2.2.trans iy) (Γ.twoColumn_memLp hN)).add
    (twoTagChartLift_memLp S b b' sx.continuous sy.continuous cx cy ix iy (Γ.twoColumnGradSecond_memLp hN j))
  apply joint_tag_poleAt c R (J.comp_memLp' hf) (fun j => J.comp_memLp' (hx j)) (fun j => J.comp_memLp' (hy j)) _ _ hZ hζ
  · have hm := tag_right_mem (hf.comp_measurePreserving Measure.measurePreserving_swap)
    have hd := ae_all_iff.mpr fun j => tag_right_mem ((hx j).comp_measurePreserving Measure.measurePreserving_swap)
    filter_upwards [hm,hd,Γ.twoColumn_productChart_weakGradient_first hN b b' χ η sx cx ix iy] with y m d w
    exact weakGradient_comp J m d w
  · filter_upwards [tag_right_mem hf,ae_all_iff.mpr (fun j => tag_right_mem (hy j)),
      Γ.twoColumn_productChart_weakGradient_second hN b b' χ η sy cy ix iy] with x m d w
    exact weakGradient_comp J m d w

end GroundCell
end ThermalCrystals.Ground
