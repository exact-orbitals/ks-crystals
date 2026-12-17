import ThermalCrystals.LocalGibbsWindowMixture
import ThermalCrystals.LocalPhysicalWindowEvent

/-! # The signed chamber trial summed over the canonical Gibbs levels

This is the all-level construction, valid for both spin traces.
Each orbital law, trace and spectral comparison refers to the same prepared
chamber operator. The per-level result remains separately available.
-/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary

/-- The signed fixed-cardinality orbital law and the full labelled trial
operator use the same outcome probabilities and occupied rows. -/
def GibbsIntegratedWindowTrial {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    (B : GibbsCell M β l hl) (G : Cell → ℝ) {n m : ℕ}
    (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) (O : Set Phys) (E : Set (SectorConfig (n+2)))
    (u : Phys → ℝ) (U : ℝ) (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys)
    (C : ℝ) : Prop :=
  let S := Λ.supercell l hl
  let gate := greenProjection S '' O
  let alloc := fun z => blobModeCount (max 1 (64*U^2)) (fun i => (a z i)^(-(6/5):ℝ))
  let ρ := fun z θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a z i) (y z i) x)^2) θ
  ∃ (p : WindowOutcome (n+2) → SectorConfig (n+2) → ℝ)
    (F : (t : Fin (n+2) → ℕ) → WindowRowIndex t → SectorConfig (n+2) → C(Cell,ℝ)),
    (∀ j, Measurable (p j)) ∧
    (∀ t i, Measurable (fun z : SectorConfig (n+2) × Cell => F t i z.1 z.2)) ∧
    (∀ j z, p j z ∈ Icc (0:ℝ) 1) ∧
    (∀ z, HasSum (fun j => p j z) (E.indicator (fun _ => (1:ℝ)) z)) ∧
    (∀ z : E, SignedWindowRotation (n:=n) S G (C/(l:ℝ))
      (blockColumn (alloc z) S u (a z) (y z))
      (fun i => F (alloc z) i z.val) (fun I => p ⟨alloc z,I⟩ z.val) (ρ z)) ∧
    ∀ (g : GateKinetic.Rep (M.q*l^3)) (D : GateKinetic.Derivatives S g)
      (hg : ∀ x, |g x|≤1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x),
      (B.radialGateLaw g) Set.univ ≠ 0 →
      let v := B.radialGatedKet g g.continuous.measurable hg
      let μ := fermionConfigMeasure S (n+2)
      let ν := fermionConfigMeasure S m
      let w := fun level (j : WindowOutcome (n+2)) z => preparedKet S (weightedWindowExtension S e gate (v level) (p j)
        (fun x => maskRows j.2 (fun i => F j.1 i x)) z)
      let R := fun level => ∑' j, ensembleOperator μ (w level j)
      let mult := (Fintype.card (Equiv.Perm (Fin (M.q*l^3))):ℝ)/(chamberStabilizer (insideLabels e)).card
      let mass := fun level => ∫ z in E, mult*∫ x, ‖chamberColumn S e gate (v level) z x‖^2 ∂ν ∂μ
      let c := canonicalGibbs B.levels
      let A := fun level => (c level:ℂ) • R level
      let total := mult * ((B.radialGateLaw g) (acceptedChamber e gate E)).toReal
      (∀ level, 0 < mass level → B.WindowComparison g D hg (mass level) (R level)) ∧
        HasSum (fun level => c level * mass level) total ∧
        HasSum A (∑' level, A level) ∧ B.SectorOperatorTrace (∑' level, A level) total ∧
        (0<total → B.WindowComparison g D hg total (∑' level, A level))

/-- Fix a labelled inside chamber and a measurable accepted set of old inside
lists. For each gated canonical level carrying positive accepted chamber mass,
the same selected orbitals and probabilities give both its signed Green law
and its normalized full-sector trial in the variational inequality. -/
theorem gibbs_integrated_window_comparison (Λ : Lattice) :
    ∃ C : ℝ, 0≤C ∧ ∀ {M : NeutralMotif Λ} {β : ℝ} {l n m : ℕ} {hl : 1≤l}
      (B : GibbsCell M β l hl),
      ∀ {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) (O : Set Phys),
      MeasurableSet (greenProjection (Λ.supercell l hl) '' O) →
      ∀ (E : Set (SectorConfig (n+2))), MeasurableSet E →
      ∀ {u : Phys → ℝ}, UnitBlob u → ∀ {U : ℝ}, (∀ x, |u x|≤U) →
      ∀ (a : E → Fin (n+2) → ℝ) (y : E → Fin (n+2) → Phys),
      (∀ i, Measurable (fun z => a z i)) → (∀ i, Measurable (fun z => y z i)) →
      ∀ {r K B₀ H c₀ : ℝ}, (∀ z, GatedRadii (a z) r K B₀ H c₀) →
      (∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl)) →
      (∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O) →
      GibbsIntegratedWindowTrial B G e O E u U a y C := by
  obtain ⟨C,hC,bank⟩ := gated_physical_event_rotation_sectors Λ
  refine ⟨C,hC,?_⟩
  intro M β l n m hl B G green e O hO E hE u hu U ub a y ma my r K B₀ H c₀ good small support
  unfold GibbsIntegratedWindowTrial
  intro S gate alloc ρ
  obtain ⟨p,F,mp,mF,range,prob,law,operators⟩ := bank hl green e O hO E hE hu ub a y ma my good small support
  refine ⟨p,F,mp,mF,range,prob,law,?_⟩
  intro g D hg symm hp v μ ν w R mult mass c A total
  have member (level) : v level ∈ B.trace.space S := B.radialGatedKet_member g g.continuous.measurable hg symm level
  have comp level : IsCompactOperator (R level) := compact_chamber_mixture (fun _ => μ) (w level)
  have state level := operators (B.trace.isPreparationSector S) (v level) (member level)
  have weights : HasSum (fun level => c level * mass level) total :=
    B.window_chamber_trace_mass e hO hE g g.continuous.measurable hg mult
  refine ⟨?_,weights,?_⟩
  · intro level hm
    obtain ⟨_,pos,sector,trace⟩ := state level
    exact B.smooth_gate_vs_window_ensemble g D hg symm hp (fun _ => μ) (w level) hm pos sector trace
  · exact B.weighted_window_comparison_in_trace g D hg symm hp c mass (fun j => (canonicalGibbs_pos _ j).le) R
      comp (fun j => (state j).2.1) (fun j => (state j).2.2.1) (fun e j => (state j).2.2.2 e) weights

end ThermalCrystals.BlobBudget
