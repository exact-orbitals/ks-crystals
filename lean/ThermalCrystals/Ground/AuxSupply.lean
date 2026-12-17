import ThermalCrystals.Ground.AuxCell
import ThermalCrystals.Ground.ShortLiftSupply
import ThermalCrystals.Ground.ShortFromLift

/-! Frozen auxiliary energy on every strict refinement of a common tail. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The inner jet at s/8 identifies both masked traces in each late cell.
The original low trace estimate then controls the tested frozen form. -/
theorem aux_supply (hTL : twoHole_receiver_statement) (first : twoHole_firstLiftLevel_statement)
    (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ →
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ {K L : ℝ}, 1 ≤ K → 0 < L → L ≤ a → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    ∀ {green : T.TestGreen} {β C U B ρ : ℝ} {x : ∀ n, T.TestColumn (φ n)}
      {d : ℕ} {b : Fin (2*d+1)}, d ≤ T.q → L ≤ ρ →
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k ≤ T.q, ∀ (i : Fin (2*k+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s k i y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ ε ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ ε) →
    (∀ᶠ n in atTop, ∃ Q, T.auxLift green η r s β C K U B (φ n) Q (x n)) →
    ∃ N : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ → (∀ n, N ≤ θ n) →
      TestedForm L (fun n => T.auxFrozen green s (φ (θ n)) (x (θ n)) d b) := by
  obtain ⟨sE,hsE,energy⟩ := T.aux_energy mult
  obtain ⟨sC,hsC,cells⟩ := T.aux_cells hTL
  obtain ⟨sI,hsI,lift⟩ := T.common_lift (T.degree_from_first_lift first)
  refine ⟨min sE (min sC sI),lt_min hsE (lt_min hsC hsI),?_⟩
  intro s hs cut
  obtain ⟨cutE,cutCI⟩ := le_min_iff.mp cut
  obtain ⟨cutC,cutI⟩ := le_min_iff.mp cutCI
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,run⟩ := energy s hs cutE
  obtain ⟨c₀,hc₀,make⟩ := cells s hs cutC
  obtain ⟨i₀,hi₀,innerJet⟩ := lift (s/4) (by positivity) (by linarith only [hs,cutI])
  refine ⟨min a (min c₀ i₀),lt_min ha (lt_min hc₀ hi₀),
    min t₀ (min c₀ i₀),lt_min ht₀ (lt_min hc₀ hi₀),r₀,hr₀,?_⟩
  intro η t r hη ht hr small K L hK hL fit φ mono green β C U B ρ x d b hd inc low tests
  obtain ⟨htE,htCI⟩ := le_min_iff.mp ht
  obtain ⟨htC,htI⟩ := le_min_iff.mp htCI
  obtain ⟨hLE,hLCI⟩ := le_min_iff.mp fit
  obtain ⟨hLC,hLI⟩ := le_min_iff.mp hLCI
  obtain ⟨D,CT,late⟩ := make hη htC
  obtain ⟨C₀,jets⟩ := innerJet η hη htI hLI mono d (by omega) b
  refine run hη htE hr small hK hL hLE mono (green := green)
    (H := Real.sqrt ((1+max (D-C) 0)*(B*U)^2)) (D := D) (CT := CT) (x := x)
    (b := b) hd inc low ?_
  filter_upwards [mono.tendsto_atTop.eventually late,jets,tests] with n cell jet test
  obtain ⟨Q,hQ⟩ := test
  exact cell (d := d) b hL hLC hd hQ ⟨C₀,jet.1⟩

end ThermalCrystals.Ground.CFinalGDRetained
