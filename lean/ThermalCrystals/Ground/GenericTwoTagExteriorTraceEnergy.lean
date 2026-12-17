import ThermalCrystals.Ground.GenericTwoTagExteriorTraceCost

/-! # Shifted frozen energy and the full configuration-space IMS trace -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine SharedWard
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "tags" => (volume : Measure (Phys × Phys))

/-- The shifted regular form in the two original tags and one quarter of the
kinetic energy of their localized column. -/
def fieldChartShiftedEnergy (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (Z ζ σ : ℝ)
    (cut : FieldTagCutoffs S) (g : GateKinetic.Rep (N-2)) : ℝ :=
  let J := twoHoleColumnMult S g
  let F := fun z : Phys × Phys => Γ.twoColumn hn (greenProjection S z.1, greenProjection S z.2)
  let m := fun z : Phys × Phys => cut.χ z.1*cut.η z.2
  (∫ z, (m z)^2*Γ.twoHoleRegularForm (n:=N-2) (by omega) green (greenProjection S c)
    (greenProjection S R) Z ζ (z.1-c) (z.2-R) (J (F z)) + σ*‖J (m z • F z)‖^2 ∂tags) +
    (∑ j, ‖(Γ.fieldChartJet hn cut J Γ.cell.ψ).2 j‖^2)/4

/-- The configuration trace pays both half-losses and the physical mass term
in the signed or unsigned ground equation with the same constant. -/
theorem twoColumn_shifted_energy_le_cost (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (Z ζ : ℝ)
    (hZ : 0≤Z) (hζ : 0≤ζ) (g : GateKinetic.Rep (N-2)) (G : GateKinetic.FirstDerivatives S g)
    (sym : ∀ (π : Equiv.Perm (Fin (N-2))) q, g (q ∘ π) = g q) (cut : FieldTagCutoffs S)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S)) (σ : ℝ) :
    Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut g ≤
      max (1/2 : ℝ) ((2*(Z+ζ))^2+σ)*Γ.fieldChartIMSCost hn cut g G := by
  let F := twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn)
  let d i j := twoHoleColumnMult S (G.d i j)
  let J := twoHoleColumnMult S g
  let sp := ∑ i, ∑ j, ‖Γ.fieldChartValue hn cut (d i j) Γ.cell.ψ‖^2
  let tag := ∑ j, ‖Γ.fieldChartMaskD hn cut J j Γ.cell.ψ‖^2
  let mass := ‖Γ.fieldChartValue hn cut J Γ.cell.ψ‖^2
  have src : MemLp F 2 tags := twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous
    cut.cx cut.cy cut.ix cut.iy (Γ.twoColumn_memLp hn)
  have mem i j := (d i j).comp_memLp' src
  have hi i j : Integrable (fun z => ‖d i j (F z)‖^2) tags :=
    (memLp_two_iff_integrable_sq_norm (mem i j).aestronglyMeasurable).mp (mem i j)
  have spec : (∫ z, (1/2:ℝ)*∑ i, ∑ j, ‖d i j (F z)‖^2 ∂tags) = (1/2:ℝ)*sp := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => (Γ.fieldChart_mass_eq hn cut (d i j)).symm
  let C := max (1/2:ℝ) ((2*(Z+ζ))^2+σ)
  have hs := (Γ.twoColumn_shifted_gate_energy hn green c R Z ζ hZ hζ g G sym cut gx gy σ).2.2.2.2.2
  change Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut g ≤
    (∫ z, (1/2:ℝ)*∑ i, ∑ j, ‖d i j (F z)‖^2 ∂tags)+tag/2+
      ((2*(Z+ζ))^2+σ)*(∫ z, ‖J (F z)‖^2 ∂tags) at hs
  rw [spec, ←Γ.fieldChart_mass_eq hn cut J] at hs
  change _ ≤ _+_+_*mass at hs
  change _ ≤ C*(mass+(tag+sp))
  have h₁ : (1/2:ℝ)*(tag+sp) ≤ C*(tag+sp) := by
    apply mul_le_mul_of_nonneg_right (le_max_left ..)
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (1/2:ℝ) ((2*(Z+ζ))^2+σ))
    (show 0 ≤ mass from sq_nonneg _)
  change _ ≤ C*mass at h₂
  linarith

end GroundCell
end ThermalCrystals.Ground
