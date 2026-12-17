import ThermalCrystals.Ground.NormingExteriorFormBounds
import ThermalCrystals.Ground.NormingExteriorFormHilbert
import ThermalCrystals.Ground.TwoHoleFormLower

/-! # The physical Hilbert space of the frozen exterior reference form -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private columnFormPair columnForm_conj columnForm_add column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization

namespace NormingFormRealization

theorem mem_domain_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {domain : Set K}
    {pair : K → K → ℂ} (Q : NormingFormRealization K domain pair) (v : K) :
    v∈domain ↔ ∃ w, Q.evaluation w=v := (Set.ext_iff.mp Q.range_eq v).symm

end NormingFormRealization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

abbrev NormingExteriorForm (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green) (c R : Cell)
    (δ C : ℝ) :=
  NormingFormRealization.{0,0} (ColumnSpace' S n) {v | TwoHoleFormDomain c R δ v}
    (Γ.twoHoleShiftedFormPair hN g c R C 0 0)

/-- For every fixed physical ensemble, the norm-dominating shifted reference form is
the inner product of a complete Hilbert space with precisely the physical exterior H¹
domain as its range. Evaluation has the uniform operator norm bound one. -/
theorem exists_normingExteriorForm (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ) (C : ℝ)
    (mass : ∀ v : ColumnSpace' S n, TwoHoleFormDomain c R δ v →
      ‖v‖^2≤Γ.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0 v+C*‖v‖^2) :
    Nonempty (Γ.NormingExteriorForm hN g c R δ C) := by
  let ι := twoHoleExteriorEmbed S n c R δ
  let B := Γ.twoHoleShiftedFormPair hN g c R C 0 0
  let P := Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0
  let V (p : ColumnIndex' n) := P p.2.2.2
  have defB (v w : ColumnSpace' S n) : B v w=columnFormPair V C v w := rfl
  have hV : Measurable V := (Γ.measurable_reference_potential hN g c R).comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  obtain ⟨_,_,_,_,_,_,bounds⟩ := Γ.exterior_reference_column_bounds hN g c R hδ
  have hi (v : ColumnSpace' S n) (hv : TwoHoleFormDomain c R δ v) :
      Integrable (fun p => V p*‖v p‖^2) (columnMeasure' S n) := (bounds v hv).1
  have symm (v w : ColumnSpace' S n) : conj (B w v)=B v w := columnForm_conj V C w v
  obtain ⟨a,ha,b,hb,equiv⟩ := Γ.exterior_reference_graph_bounds hN g c R hδ C mass
  apply exists_normingFormRealization ι (range_twoHoleExteriorEmbed ..) B
    (fun z w => symm (ι z) (ι w)) _ _ _ ha hb (fun w => (equiv w).1) (fun w => (equiv w).2)
  · intro z w v
    rw [map_add,← symm (ι z+ι w) (ι v),defB,columnForm_add V hV C hi (twoHoleExteriorEmbed_domain v)
      (twoHoleExteriorEmbed_domain z) (twoHoleExteriorEmbed_domain w),map_add]
    exact congrArg₂ (·+·) (symm _ _) (symm _ _)
  · intro z w α
    rw [map_smul]
    simpa only [one_smul,mul_one] using Γ.twoHoleShiftedFormPair_smul hN g c R C 0 0 (ι z) (ι w) α 1
  · intro z
    exact (mass (ι z) (twoHoleExteriorEmbed_domain z)).trans_eq (column_diag Γ hN g c R C 0 0 (ι z)).symm

end GroundCell

/-- For two distinct physical centres the actual exterior form spaces exist, with a
single shift chosen before the ensemble and the supercell. -/
theorem exists_physical_normingExteriorForm {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ, ∀ l (hl : 1≤l), l₀≤l →
    ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      Nonempty (Γ.NormingExteriorForm hN g (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)) C) := by
  obtain ⟨δ₀,hδ₀,chart⟩ := GroundCell.exists_twoHole_coercive_chart M hne
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,l₀,localForm⟩ := chart δ hδ small
  refine ⟨C,hC,l₀,?_⟩
  intro l hl large Γ n hN g
  have lp : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  exact Γ.exists_normingExteriorForm hN g _ _ (div_pos hδ lp) C (fun v hv =>
    (localForm l hl large Γ hN g 0 0 (by simpa using ha.le) (by simpa using ha.le) v hv).2)

end ThermalCrystals.Ground
