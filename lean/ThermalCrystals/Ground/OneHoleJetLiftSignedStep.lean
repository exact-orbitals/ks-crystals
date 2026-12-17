import ThermalCrystals.Ground.OneHoleJetLiftTracePaid
import ThermalCrystals.Ground.OneHoleJetLiftProjectedTrace
import ThermalCrystals.Ground.OneHoleJetLiftSignedHessian

/-! # Signed part of the fourth graph test

Project the full product and its physical trace. The cutoff estimate
returns the interior difference to the actual Hessian of the localized
signed column. The choice of the tested graph is unrestricted.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- Full localized difference, with both cutoff transfers explicit. -/
theorem oneHole_projected_cut_step {Z R D B T : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R)
    (u f : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (law : OneHoleTagTrace Z R u f du)
    (mass : ‖f‖ ≤ T) (grad : OneHoleGradient f T)
    (d : ℕ) (a : Fin (2*d+1)) (χ ψ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (outer : tsupport (⇑ψ) ⊆ ball 0 R) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D) :
    let P := cuspSourceColumn (oneHoleCuspRate Z d) χ (jetColumn (normalizedRealMode d a u))
    OneHoleHessian (cutColumn ψ P) B →
    ∀ q, OneHoleHessianRows (cutColumn φ P) q →
      ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
        ‖difference (EuclideanSpace.single k 1) h (q i j)‖ ≤
          oneHoleSignedCommCost R D B + oneHoleProjectionBudget d Z R D B T := by
  intro P pad q hq i j k h
  obtain ⟨p,hp,_,comm⟩ := oneHole_signed_hessian_cut_comm ψ φ P hR outer flat cap dcap pad
  have innerStep := oneHole_projected_of_trace hZ hR u f du weak law mass grad d a χ ψ φ
    plateau outer inside flat cap dcap pad p q hp hq i j k h
  let e := EuclideanSpace.single k (1:ℝ)
  let y := cutColumn φ (difference e h (p i j))
  have sum := (norm_add_le (difference e h (q i j) - y) y).trans
    (add_le_add (comm q hq i j k h) innerStep)
  rwa [sub_add_cancel] at sum

private theorem signedApplication088 {Z R D B T : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R)
    (u f : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (law : OneHoleTagTrace Z R u f du)
    (mass : ‖f‖ ≤ T) (grad : OneHoleGradient f T)
    (d : ℕ) (a : Fin (2*d+1)) (χ ψ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (outer : tsupport (⇑ψ) ⊆ ball 0 R) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (U V : Column (2*d+3) H) :
    let P := cuspSourceColumn (oneHoleCuspRate Z d) χ (jetColumn (normalizedRealMode d a u))
    U = cutColumn ψ P → V = cutColumn φ P →
    OneHoleHessian U B → ∀ q, OneHoleHessianRows V q →
      ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
        ‖difference (EuclideanSpace.single k 1) h (q i j)‖ ≤
          oneHoleSignedCommCost R D B + oneHoleProjectionBudget d Z R D B T := by
  intro P left right pad q hq
  rw [left] at pad
  rw [right] at hq
  exact oneHole_projected_cut_step hZ hR u f du weak law mass grad d a χ ψ φ
    plateau outer inside flat cap dcap pad q hq

end LiftRegularity

private def signedGoal088 : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c),
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ R : ℝ, 0 < R → R ≤ r →
    ∀ (D : ℝ) (d p q m : ℕ),
    ∃ (A : ℝ) (L : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+5)).restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) → OneHoleCutBudget ψ D →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            ∀ s, OneHoleHessianRows P s → ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
              ‖difference (EuclideanSpace.single k 1) h (s i j)‖ ≤ A

private theorem signedProof088 : signedGoal088 := by
  unfold signedGoal088
  intro Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear
  refine Exists.elim (oneHole_signed_physical_trace M c hc hδ η hη hr hfit hclear)
    (fun r₀ tr => ?_)
  refine Exists.elim (oneHole_increment_hessian_paid M c hc hδ η hη hr hfit hclear)
    (fun r₁ signed => ?_)
  refine ⟨min r₀ r₁,lt_min tr.1 signed.1,(min_le_left _ _).trans tr.2.1,
    (min_le_left _ _).trans tr.2.2.1,?_⟩
  intro R hR le D d p q m
  have le₀ : R ≤ r₀ := le.trans (min_le_left _ _)
  have le₁ : R ≤ r₁ := le.trans (min_le_right _ _)
  refine Exists.elim (tr.2.2.2 p q m) (fun T byT => ?_)
  refine Exists.elim byT (fun L₀ paid => ?_)
  refine Exists.elim (signed.2.2.2 R hR le₁ D d p q (m+1)) (fun B byB => ?_)
  refine Exists.elim byB (fun L₁ force => ?_)
  refine ⟨oneHoleSignedCommCost R D B + oneHoleProjectionBudget d Z R D B T,max L₀ L₁,?_⟩
  intro l hl hL E g shift Q S z I W K t a χ w F mode ψ φ outer inside flat capψ capφ dcap P s hs
  have lim := max_le_iff.mp hL
  refine Exists.elim (paid l hl lim.1 E) (fun u byU => ?_)
  refine Exists.elim byU (fun f byF => ?_)
  refine Exists.elim byF (fun du row => ?_)
  have sub : ball (0 : Phys) R ⊆ ball 0 r₀ := ball_subset_ball le₀
  have eq := oneHole_increment_projection mode hR K u
    (row.2.1.mono fun _ h hx => h (sub hx))
  let U := tagMaskedColumn ψ K (F - t • energyValue I w)
  have pad : OneHoleHessian U B :=
    force.2 l hl lim.2 E g shift Q a χ w F mode ψ outer capψ
  have law : OneHoleTagTrace Z R u f du := row.2.2.1 R le₀
  exact LiftRegularity.signedApplication088 (B := B) (T := T) hc.charge_nonneg hR
    u f du row.1 law row.2.2.2.1 row.2.2.2.2 d a χ ψ φ mode.plateau outer inside
    flat capφ dcap U P (eq ψ outer) (eq φ inside) pad s hs

/-- One constant before the cell covers all signed localized Hessian
differences. The target gate has power m+5 as in the fourth graph. -/
theorem oneHole_signed_hessian_step {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ R : ℝ, 0 < R → R ≤ r →
    ∀ (D : ℝ) (d p q m : ℕ),
    ∃ (A : ℝ) (L : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+5)).restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) → OneHoleCutBudget ψ D →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            ∀ s, OneHoleHessianRows P s → ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
              ‖difference (EuclideanSpace.single k 1) h (s i j)‖ ≤ A :=
  @signedProof088 Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear

end ThermalCrystals.Ground
