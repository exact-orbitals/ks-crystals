module

public import ThermalCrystals.CountAcceptedLists
public import ThermalCrystals.CountIntegratedTrial

/-! # Trial states at the chosen radius

At the radius `t` of the count cutoff, every admissible list of at least two inside electrons has
a trial state with bounds on its trace, its free energy, its density and its pair
interaction, all for the same Gibbs operator. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric
namespace ThermalCrystals.Crowding
open Interacting RadialCountCutoff

/-- For every choice of the labels inside and outside the ball, the admissible inside positions
have an integrated window trial whose interaction uses the periodic Green function of the Gibbs
cell. -/
def CountChartTrials {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    (B : GibbsCell M β l hl) (L : Cell → Phys) (z : Phys) (t W r ℓ C : ℝ) : Prop :=
  let S := Λ.supercell l hl
  ∀ {n m : ℕ} (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) {u : Phys → ℝ},
    UnitBump u → ∀ {U : ℝ}, (∀ q, |u q| ≤ U) →
    let E := directInsideLists S L z t W r ℓ (n+2)
    let y := fun (v : E) (i : Fin (n+2)) => L (v.val i).1
    let a := fun (v : E) i => clippedRadius z t W r (y v i)
    GibbsIntegratedWindowTrial B B.green e (closedBall z t) E u U a y C

/-- The radius of `exists_radius_acceptedLists`, together with a trial state for every
admissible list of inside electrons. The constant `C` of the trial states depends only on the
lattice. -/
theorem exists_radius_chartTrials (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : NeutralMotif Λ} {β : ℝ}
      {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (z : Phys)
      {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a), 2*r < lo → lo+3*r ≤ a →
      2*a < greenInjectivityRadius (Λ.supercell l hl) →
      ∀ (K α b W : ℝ), 0 ≤ K → 0 < b → 1 ≤ W →
      let S := Λ.supercell l hl
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      let H := {x : SectorConfig (M.q*l^3) | K ≤ electronCount (torusBall S z r) x ∧
        electronCount (torusBall S z (2*a)) x ≤ b}
      ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, ∃ L : Cell → Phys, Measurable L ∧
        (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
        let g := cutoff K α b (countProfile_cartesian S z hr) (countProfile_cartesian S z ha)
          (collarProfile_cartesian S z ℓ hr ht)
        let w := fun x : SectorConfig (M.q*l^3) =>
          lowerCountCutoff K α (profileCount (countProfile_cartesian S z hr).val x) *
            upperCountCutoff b (profileCount (countProfile_cartesian S z ha).val x)
        B.configurationLaw.real H ≤ ∫ x, (w x)^2 ∂B.configurationLaw ∧
        (3/4)*(∫ x, (w x)^2 ∂B.configurationLaw) ≤ ∫ x, (g x)^2 ∂B.configurationLaw ∧
        (∀ (x : SectorConfig (M.q*l^3)), g x ≠ 0 →
          (∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) ∧
          ∀ {n : ℕ} (e : Fin n ↪ Fin (M.q*l^3)),
            (∀ i, (x (e i)).1 ∈ torusBall S z t) →
            (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧
              (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n) ∧
        CountChartTrials B L z t W r ℓ C := by
  obtain ⟨C,hC,prepare⟩ := gibbs_integrated_window_comparison Λ
  refine ⟨C,hC,?_⟩
  intro M β l hl B z r a lo hr ha low pad fit K α b W hK hb hW S ℓ H
  obtain ⟨t,inI,ht,L,mL,left,mass,retain,lists⟩ :=
    exists_radius_acceptedLists B z hr ha low pad fit K α b W hK hb hW
  refine ⟨t,inI,ht,L,mL,left,mass,retain,lists,?_⟩
  have lh : 0 < ℓ := (collar_width_bounds hr hb).1
  have smallT : t < greenInjectivityRadius S := by linarith [inI.2]
  intro n m e u hu cap ub E y aᵢ
  have mO := (windowCutoff_lift S z (by linarith : 0 ≤ t) smallT).1
  have mE := measurableSet_directInsideLists S L mL z t W r ℓ (n+2)
  have my i : Measurable (fun b : E => y b i) := by
    have obs : Measurable (fun b : SectorConfig (n+2) => (b i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact (mL.comp obs).comp measurable_subtype_coe
  have ma i : Measurable (fun b : E => aᵢ b i) :=
    (continuous_clippedRadius z t W r).measurable.comp (my i)
  have pos (b : E) i : 0 < aᵢ b i := (half_pos lh).trans_le (b.property.2.1 i)
  have small (b : E) i : aᵢ b i ≤ greenInjectivityRadius S := by
    have bound : aᵢ b i ≤ (t-‖y b i-z‖)/2 := min_le_left _ _
    linarith [pos b i,norm_nonneg (y b i-z)]
  have support (b : E) i : tsupport (bumpRoot u (aᵢ b i) (y b i)) ⊆ closedBall z t :=
    (clippedRoot_support hu (pos b i)).trans (closedBall_subset_closedBall (sub_le_self _ (pos b i).le))
  exact prepare B B.green_eq e (closedBall z t) mO E mE hu ub aᵢ y ma my
    pos small support

end ThermalCrystals.Crowding
