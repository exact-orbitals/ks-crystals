import ThermalCrystals.SharedCountAcceptedLists
import ThermalCrystals.SharedCountIntegratedTrial

/-! # The signed canonical chart preparation at the retained physical radius

For either spin trace, each measurable inside list of length at least two
uses one and the same Gibbs operator for the trace, variational comparison,
orbital density and signed pair bound.
-/
noncomputable section
open MeasureTheory Set Finset Metric
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary RadialCountGate

/-- The actual original Green representative is used on every chart. -/
def PhysicalCountChartTrials {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    (B : GibbsCell M β l hl) (L : Cell → Phys) (z : Phys) (t W r ℓ C : ℝ) : Prop :=
  let S := Λ.supercell l hl
  ∀ {n m : ℕ} (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) {u : Phys → ℝ},
    UnitBlob u → ∀ {U : ℝ}, (∀ q, |u q| ≤ U) →
    let E := directInsideLists S L z t W r ℓ (n+2)
    let y := fun (v : E) (i : Fin (n+2)) => L (v.val i).1
    let a := fun (v : E) i => clippedRadius z t W r (y v i)
    GibbsIntegratedWindowTrial B B.green e (closedBall z t) E u U a y C

/-- The radius dependence plays no role in the bank constant. At a common
retained radius all successful placements have measurable admissible widths
and every nontrivial signed-pair chamber has a true-sector canonical trial. -/
theorem physical_gate_prepared_radius_weighted (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : NeutralMotif Λ} {β : ℝ}
      {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (z : Phys)
      {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a), 2*r < lo → lo+3*r ≤ a →
      2*a < greenInjectivityRadius (Λ.supercell l hl) →
      ∀ (K α b W : ℝ), 0 ≤ K → 0 < b → 1 ≤ W →
      let S := Λ.supercell l hl
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      let H := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount (radialCoreBall S z r) x ∧
        taggedCount (radialCoreBall S z (2*a)) x ≤ b}
      ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, ∃ L : Cell → Phys, Measurable L ∧
        (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
        let g := gate K α b (physicalCountProfile S z hr) (physicalCountProfile S z ha)
          (physicalCollarProfile S z ℓ hr ht)
        let w := fun x : SectorConfig (M.q*l^3) =>
          lowerCountGate K α (profileCount (physicalCountProfile S z hr).val x) *
            upperCountGate b (profileCount (physicalCountProfile S z ha).val x)
        B.configurationLaw.real H ≤ ∫ x, (w x)^2 ∂B.configurationLaw ∧
        (3/4)*(∫ x, (w x)^2 ∂B.configurationLaw) ≤ ∫ x, (g x)^2 ∂B.configurationLaw ∧
        (∀ (x : SectorConfig (M.q*l^3)), g x ≠ 0 →
          (∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) ∧
          ∀ {n : ℕ} (e : Fin n ↪ Fin (M.q*l^3)),
            (∀ i, (x (e i)).1 ∈ radialCoreBall S z t) →
            (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧
              (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n) ∧
        PhysicalCountChartTrials B L z t W r ℓ C := by
  obtain ⟨C,hC,prepare⟩ := gibbs_integrated_window_comparison Λ
  refine ⟨C,hC,?_⟩
  intro M β l hl B z r a lo hr ha low pad fit K α b W hK hb hW S ℓ H
  obtain ⟨t,inI,ht,L,mL,left,mass,retain,lists⟩ :=
    physical_accepted_radius_weighted B z hr ha low pad fit K α b W hK hb hW
  refine ⟨t,inI,ht,L,mL,left,mass,retain,lists,?_⟩
  have lh : 0 < ℓ := (physical_collar_width hr hb).1
  have smallT : t < greenInjectivityRadius S := by linarith [inI.2]
  intro n m e u hu cap ub E y aᵢ
  have mO := (windowGate_lift S z (by linarith : 0 ≤ t) smallT).1
  have mE := measurableSet_directInsideLists S L mL z t W r ℓ (n+2)
  have my i : Measurable (fun b : E => y b i) := by
    have obs : Measurable (fun b : SectorConfig (n+2) => (b i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact (mL.comp obs).comp measurable_subtype_coe
  have ma i : Measurable (fun b : E => aᵢ b i) :=
    (continuous_clippedRadius z t W r).measurable.comp (my i)
  have gap (b : E) i : ℓ/2 ≤ aᵢ b i := b.property.2.1 i
  have pos (b : E) i : 0 < aᵢ b i := (half_pos lh).trans_le (gap b i)
  have small (b : E) i : aᵢ b i ≤ greenInjectivityRadius S := by
    have bound : aᵢ b i ≤ (t-‖y b i-z‖)/2 := min_le_left _ _
    linarith [pos b i,norm_nonneg (y b i-z)]
  have support (b : E) i : tsupport (blobRoot u (aᵢ b i) (y b i)) ⊆ closedBall z t :=
    (clippedRoot_support hu (pos b i)).trans (closedBall_subset_closedBall (sub_le_self _ (pos b i).le))
  exact prepare B B.green_eq e (closedBall z t) mO E mE hu ub aᵢ y ma my
    (fun b => finite_window_shape lh (gap b)) small support

end ThermalCrystals.BlobBudget
