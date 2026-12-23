module

public import ThermalCrystals.Ground.TwoTagExteriorFieldBound
public import ThermalCrystals.Ground.MultiplierSymbols

/-! # A uniform bound for the shifted energy with one component of the smeared field -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity SmoothMultiplier SpectatorSymbol

/-- Both signed localizations of every field component are bounded on
the next chart. The point at which the field is taken may lie in either ball.
The field of the ions enters through its value at that point. The spectator clearance
is fixed in physical units, with torus radius `r/l`. -/
theorem GroundCell.twoColumn_field_bound (Λ : Lattice) (η : NeutralSmear)
    {a : ℝ} (hη : GreenSmear a η.profile) (r₁ r₂ r : ℝ) (hr : 0 < r) :
    ∃ B ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (M : NeutralMotif Λ)
      (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R obs val : Phys),
      obs ∈ closedBall c r₁ ∪ closedBall R r₂ → ∀ (k : Fin 3) (Z ζ σ : ℝ), 0 ≤ Z → 0 ≤ ζ →
      ∀ (cut wide : FieldTagCutoffs (Λ.supercell l hl)) (A : ℝ), 0 ≤ A →
      (∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) →
      (∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) →
      (∀ z, (jointTagCutoff cut.χ cut.η z)^2 ≤ (jointTagCutoff wide.χ wide.η z)^2) →
      (∀ z, (∑ j, (cut.delta j z)^2) ≤ A*(jointTagCutoff wide.χ wide.η z)^2) →
      ∀ (t : FieldTest) (b : Bool),
      let S := Λ.supercell l hl
      let n := M.q*l^3-2
      let x := greenProjection S c
      let y := greenProjection S R
      let m := rep S _ (fieldComponent_smooth (n:=n) Γ.cell.green_eq η (fun _ => val) obs k)
      let s := rep S _ (countSmooth S l x y n)
      let g := t.spectatorCutoff b x y (r/l) m s (fun q => one_le_twoHoleCountMajorant l x y (fun i => (q i).1))
      ENNReal.ofReal (Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut g) ≤
        ENNReal.ofReal (max (1/2:ℝ) ((2*(Z+ζ))^2+σ))*
          (ENNReal.ofReal (1+2*(A+B)+8*D)*t.totalBound
            (fun w : Euclid 6 × TwoColumnIndex n => m w.2.2.2.2) (fun w => s w.2.2.2.2)
            (Γ.twoColumnFieldMeasure hn wide x y (r/l))) := by
  obtain ⟨K,hK,hpad⟩ := twoHole_padded_gradient
  let B := K*‖toCoordCLM Λ‖^2/(2*r)^2
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hK (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨D,hD,L,hgrad⟩ := gradients Λ η hη r₁ r₂
  refine ⟨B,hB,D,hD,L,?_⟩
  intro l hlL hl M Γ hn green c R obs val hobs k Z ζ σ hZ hζ cut wide A hA gx gy ht hd t b S n x y m s g
  have hlr : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have scal : (l:ℝ)*(2*(r/l))=2*r := by field_simp
  have he := hpad Λ l hl n x y (div_pos hr hlr)
  simp only [scal] at he
  let dm := first (fieldComponent_smooth (n:=n) Γ.cell.green_eq η (fun _ => val) obs k)
  let ds := first (countSmooth S l x y n)
  have grad (q : SectorConfig n) := hgrad l hlL hl Γ.cell.green_eq c R
    (isCompact_closedBall c r₁) (isCompact_closedBall R r₂) Subset.rfl Subset.rfl
    (I:=fun _ => val) (J:=fun _ => val) contDiffOn_const contDiffOn_const q
  apply Γ.twoColumn_shifted_field_bound hn green c R Z ζ σ hZ hζ cut wide gx gy (r/l) m s dm ds
    (fun q => one_le_twoHoleCountMajorant l x y (fun i => (q i).1))
    (fieldComponent_perm Γ.cell.green_eq η (fun _ => val) obs k)
    (fun π q => twoHoleCountMajorant_perm l x y (fun i => (q i).1) π)
    (add_nonneg hA hB) hD ht hd he
  · intro q
    rcases hobs with ho | ho
    · exact (grad q).1 obs ho k
    · exact (grad q).2.1 obs ho k
  · exact fun q => (grad q).2.2

end ThermalCrystals.Ground
