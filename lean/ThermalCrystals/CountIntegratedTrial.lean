module

public import ThermalCrystals.LocalGibbsWindowMixture
public import ThermalCrystals.LocalWindowEvent

/-! # The trial of one chart, summed over the Gibbs levels

For one set of inside labels, the inside electrons in every truncated eigenfunction are replaced by
determinants of new orbitals. One family of probabilities and orbitals gives both the bound of the
electron repulsion by the classical energy of the smeared charges and the trial operator in the
variational comparison. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Crowding
open Interacting

/-- **The trial of one chart.** There are outcome probabilities `p` and orbitals `F`, measurable
in the inside list, such that the probabilities sum to the indicator of the accepted lists; the
mean density and pair density of the outcomes satisfy the bound by the classical energy; and for
every symmetric cutoff the trial operator, summed over the levels and the outcomes, has the mass
of the accepted configurations as its trace and satisfies the variational comparison. -/
def GibbsIntegratedWindowTrial {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    (B : GibbsCell M β l hl) (G : Cell → ℝ) {n m : ℕ}
    (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) (O : Set Phys) (E : Set (SectorConfig (n+2)))
    (u : Phys → ℝ) (U : ℝ) (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys)
    (C : ℝ) : Prop :=
  let S := Λ.supercell l hl
  let gate := greenProjection S '' O
  let alloc := fun z => bumpModeCount (max 1 (64*U^2)) (fun i => (a z i)^(-(6/5):ℝ))
  let ρ := fun z θ => ∑ i, periodizedSmear S (fun x => (bumpRoot u (a z i) (y z i) x)^2) θ
  ∃ (p : WindowOutcome (n+2) → SectorConfig (n+2) → ℝ)
    (F : (t : Fin (n+2) → ℕ) → WindowRowIndex t → SectorConfig (n+2) → C(Cell,ℝ)),
    (∀ j, Measurable (p j)) ∧
    (∀ t i, Measurable (fun z : SectorConfig (n+2) × Cell => F t i z.1 z.2)) ∧
    (∀ j z, p j z ∈ Icc (0:ℝ) 1) ∧
    (∀ z, HasSum (fun j => p j z) (E.indicator (fun _ => (1:ℝ)) z)) ∧
    (∀ z : E, SignedWindowRotation (n:=n) S G (C/(l:ℝ))
      (blockColumn (alloc z) S u (a z) (y z))
      (fun i => F (alloc z) i z.val) (fun I => p ⟨alloc z,I⟩ z.val) (ρ z)) ∧
    ∀ (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives S g)
      (hg : ∀ x, |g x|≤1) (_ : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x),
      (B.truncatedLaw g) Set.univ ≠ 0 →
      let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
      let μ := fermionConfigMeasure S (n+2)
      let ν := fermionConfigMeasure S m
      let w := fun level (j : WindowOutcome (n+2)) z => toL2 S (weightedWindowExtension S e gate (v level) (p j)
        (fun x => maskRows j.2 (fun i => F j.1 i x)) z)
      let R := fun level => ∑' j, ensembleOperator μ (w level j)
      let mult := (Fintype.card (Equiv.Perm (Fin (M.q*l^3))):ℝ)/(chamberStabilizer (insideLabels e)).card
      let mass := fun level => ∫ z in E, mult*∫ x, ‖chamberColumn S e gate (v level) z x‖^2 ∂ν ∂μ
      let c := canonicalGibbs B.levels
      let A := fun level => (c level:ℂ) • R level
      let total := mult * ((B.truncatedLaw g) (acceptedChamber e gate E)).toReal
      (∀ level, 0 < mass level → B.WindowComparison g D hg (mass level) (R level)) ∧
        HasSum (fun level => c level * mass level) total ∧
        HasSum A (∑' level, A level) ∧ B.SectorOperatorTrace (∑' level, A level) total ∧
        (0<total → B.WindowComparison g D hg total (∑' level, A level))

/-- **Existence of the trial of one chart**, with one constant `C` for the primitive lattice, for
every measurable set of accepted inside lists and every measurable choice of centres and radii. -/
theorem gibbs_integrated_window_comparison (Λ : Lattice) :
    ∃ C : ℝ, 0≤C ∧ ∀ {M : NeutralMotif Λ} {β : ℝ} {l n m : ℕ} {hl : 1≤l}
      (B : GibbsCell M β l hl),
      ∀ {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) (O : Set Phys),
      MeasurableSet (greenProjection (Λ.supercell l hl) '' O) →
      ∀ (E : Set (SectorConfig (n+2))), MeasurableSet E →
      ∀ {u : Phys → ℝ}, UnitBump u → ∀ {U : ℝ}, (∀ x, |u x|≤U) →
      ∀ (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys),
      (∀ i, Measurable (fun z => a z i)) → (∀ i, Measurable (fun z => y z i)) →
      (∀ z i, 0 < a z i) →
      (∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl)) →
      (∀ z i, tsupport (bumpRoot u (a z i) (y z i)) ⊆ O) →
      GibbsIntegratedWindowTrial B G e O E u U a y C := by
  obtain ⟨C,hC,bank⟩ := local_slater_ensemble_sectors Λ
  refine ⟨C,hC,?_⟩
  intro M β l n m hl B G green e O hO E hE u hu U ub a y ma my good small support
  unfold GibbsIntegratedWindowTrial
  intro S gate alloc ρ
  obtain ⟨p,F,mp,mF,range,prob,law,operators⟩ := bank hl green e O hO E hE hu ub a y ma my good small support
  refine ⟨p,F,mp,mF,range,prob,law,?_⟩
  intro g D hg symm hp v μ ν w R mult mass c A total
  have member (level) : v level ∈ B.trace.space S := B.radialTruncatedEigenfunction_member g g.continuous.measurable hg symm level
  have comp level : IsCompactOperator (R level) := compact_chamber_mixture (fun _ => μ) (w level)
  have state level := operators (B.trace.isPreparationSector S) (v level) (member level)
  have weights : HasSum (fun level => c level * mass level) total :=
    B.window_chamber_trace_mass e hO hE g g.continuous.measurable hg mult
  refine ⟨?_,weights,?_⟩
  · intro level hm
    obtain ⟨_,pos,sector,trace⟩ := state level
    exact B.smooth_cutoff_vs_window_ensemble g D hg symm hp (fun _ => μ) (w level) hm pos sector trace
  · exact B.weighted_window_comparison_in_trace g D hg symm hp c mass (fun j => (canonicalGibbs_pos _ j).le) R
      comp (fun j => (state j).2.1) (fun j => (state j).2.2.1) (fun e j => (state j).2.2.2 e) weights

end ThermalCrystals.Crowding
