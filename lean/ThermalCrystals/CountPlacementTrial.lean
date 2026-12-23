module

public import ThermalCrystals.CountAcceptedTrial
public import ThermalCrystals.CountSparseMass
public import ThermalCrystals.LocalWindowPlacements

/-! # The trial operator summed over the sets of inside labels

The trial operators of the charts are added with the inverse multiplicities of the charts, which
correct for the antisymmetrization in each chart. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric
open scoped ENNReal
namespace ThermalCrystals.Crowding
open Interacting RadialCountCutoff

/-- The number of charts that are equivalent under permutations of all electrons: `N!` divided by
the order of the stabilizer of the inside labels. -/
def windowMultiplicity {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card

theorem windowMultiplicity_pos {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N) : 0<windowMultiplicity e := by
  have h : 0 < (chamberStabilizer (insideLabels e)).card :=
    Finset.card_pos.mpr ⟨1,by simp [chamberStabilizer]⟩
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr h)

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}

/-- The trial operator of one chart, summed over the Gibbs levels and the outcomes. -/
def GibbsIntegratedWindowTrial.operator (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1) :=
  let S := Λ.supercell l hl
  let p := Classical.choose h
  let F := Classical.choose (Classical.choose_spec h)
  let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
  let w := fun level (j : WindowOutcome (n+2)) z => toL2 S
    (weightedWindowExtension S e (greenProjection S '' O) (v level) (p j)
      (fun x => maskRows j.2 (fun i => F j.1 i x)) z)
  let R := fun level => ∑' j, ensembleOperator (fermionConfigMeasure S (n+2)) (w level j)
  ∑' level, (canonicalGibbs B.levels level:ℂ) • R level

/-- The trial operator of one chart is a positive trace class operator on the antisymmetric
sector, and its trace is the multiplicity times the mass of the accepted configurations. -/
theorem GibbsIntegratedWindowTrial.operator_trace (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x|≤1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) :
    B.SectorOperatorTrace (h.operator g hg) (windowMultiplicity e *
      ((B.truncatedLaw g) (acceptedChamber e (greenProjection (Λ.supercell l hl) '' O) E)).toReal) := by
  have props := Classical.choose_spec (Classical.choose_spec h)
  exact (props.2.2.2.2.2 g D hg symm hp).2.2.2.1
end Chart

/-- **The trial operator of the ball.** The sum over the sets of at least two inside labels, with
the inverse multiplicities, is a positive trace class operator whose trace is the mass of the
cutoff, and it competes in the variational principle. -/
theorem CountChartTrials.assemble {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    {B : GibbsCell M β l hl} {L : Cell → Phys} {z : Phys} {t W r ℓ C : ℝ}
    (banks : CountChartTrials B L z t W r ℓ C) (mL : Measurable L)
    {u : Phys → ℝ} (hu : UnitBump u) {U : ℝ} (ub : ∀ x, |u x| ≤ U)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x|≤1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) :
    let S := Λ.supercell l hl
    let O := torusBall S z t
    let E := directInsideLists S L z t W r ℓ
    (∀ x, g x≠0 → 2 ≤ electronCount O x ∧ ∀ {n : ℕ} (ι : Fin n ↪ Fin (M.q*l^3)),
      (∀ i, (x (ι i)).1∈O) → (fun i => x (ι i)) ∈ E n) →
    let T := ∑' I : CrowdedLabels (M.q*l^3) 2,
      (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
        (banks (placementChart I) hu ub).operator g hg
    let p := ((B.truncatedLaw g) univ).toReal
    B.SectorOperatorTrace T p ∧ B.WindowComparison g D hg p T := by
  classical
  intro S O E cover T p
  let Inside := CrowdedLabels (M.q*l^3) 2
  let : Fintype Inside := Fintype.ofFinite _
  let ν := B.truncatedLaw g
  let Ω := ⋃ I : Inside, placementEvent O E I
  let m := fun I : Inside => windowMultiplicity (placementChart I)
  let w := fun I : Inside => (ν (placementEvent O E I)).toReal
  let Q := fun I : Inside => (banks (placementChart I) hu ub).operator g hg
  have event := window_placement_mass_two (le_refl (2:ℝ)) O (measurableSet_radialCoreBall S z t)
    E (measurableSet_directInsideLists S L mL z t W r ℓ) ν (H:={x | g x≠0}) cover
  have full : ν Ω=ν univ := by
    apply measure_congr
    apply (ae_withDensity_iff (g.continuous.measurable.pow_const 2).ennreal_ofReal).mpr
    apply ae_of_all
    intro x hx
    have hit : g x≠0 := by intro zero; simp [zero] at hx
    exact ⟨fun _ => trivial,fun _ => event.2.1 hit⟩
  have data I : B.SectorOperatorTrace (Q I) (m I*w I) :=
    (banks (placementChart I) hu ub).operator_trace g D hg symm hp
  have fin : ν univ ≠ ⊤ := ((B.truncatedLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne
  have total : HasSum (fun I : Inside => (m I)⁻¹*(m I*w I)) p := by
    have vals : p = ∑ I : Inside, w I := by
      change (ν univ).toReal = _
      rw [←full,event.2.2,tsum_fintype,ENNReal.toReal_sum (fun I _ =>
        (lt_of_le_of_lt (measure_mono (subset_univ _)) (lt_top_iff_ne_top.mpr fin)).ne)]
    rw [vals]
    apply (hasSum_fintype w).congr_fun
    intro I
    rw [←mul_assoc,inv_mul_cancel₀ (windowMultiplicity_pos (placementChart I)).ne',one_mul]
  have result := B.weighted_window_comparison_in_trace g D hg symm hp (fun I : Inside => (m I)⁻¹)
    (fun I => m I*w I) (fun I => (inv_pos.mpr (windowMultiplicity_pos (placementChart I))).le)
    Q (fun I => (data I).compact) (fun I => (data I).positive) (fun I => (data I).sector)
    (fun basis I => (data I).trace basis) total
  exact ⟨result.2.1,result.2.2 (ENNReal.toReal_pos hp fin)⟩

end ThermalCrystals.Crowding
