import ThermalCrystals.Ground.OneHoleJetLiftThirdRows
import ThermalCrystals.Ground.OneHoleJetLiftHessianLocal
import ThermalCrystals.Ground.OneHoleJetLiftSignedHessian

/-! # Third mixed energy of the selected physical one-hole mode

The signed projection and the outer mixed rows use the target weight.
Only the spectator IMS error goes to the next count power. All three
applications of the mixed estimate are on the original tested ball.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

/-- Third graph on an arbitrary interior cutoff with a padded plateau.
All costs precede the supercell, shifted form, mode and both cutoffs.
The dimension condition is used only for the twice differentiated drift. -/
theorem oneHole_lift_third_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            OneHoleCutBudget ψ D → (∀ i, OneHoleCutBudget (cutDeriv i ψ) D) →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            (∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D) →
            OneHoleEnergyRows 3 I K w φ B := by
  refine Exists.elim (oneHole_lift_second_paid M c hc hδ η hη hr hfit hclear)
    (fun r₀ mixed => ?_)
  refine Exists.elim (oneHole_increment_hessian_paid M c hc hδ η hη hr hfit hclear)
    (fun r₁ signed => ?_)
  refine ⟨min r₀ r₁,lt_min mixed.1 signed.1,(min_le_left _ _).trans mixed.2.1,
    (min_le_left _ _).trans mixed.2.2.1,?_⟩
  intro R hR le shift D d p q m hn
  have le₀ : R ≤ r₀ := le.trans (min_le_left _ _)
  have le₁ : R ≤ r₁ := le.trans (min_le_right _ _)
  obtain ⟨N,_,L₀,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+3))
    (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₁ gates => ?_)
  refine Exists.elim (mixed.2.2.2 R hR le₀ shift D d p q (m+1)) (fun B byTarget => ?_)
  refine Exists.elim byTarget (fun L₂ target => ?_)
  refine Exists.elim (mixed.2.2.2 R hR le₀ shift D d p (q+1) m) (fun Y byError => ?_)
  refine Exists.elim byError (fun L₃ err => ?_)
  refine Exists.elim (signed.2.2.2 R hR le₁ D d p q m) (fun P byForce => ?_)
  refine Exists.elim byForce (fun L₄ force => ?_)
  let κ := oneHoleCuspRate Z d
  let T := oneHoleLocalizedCost (2*d+3) κ P B (|shift|+N) D
  refine ⟨max B (Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y)),
    max L₀ (max L₁ (max L₂ (max L₃ L₄))),target.1.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ φ outer inside plateau capψ dψ capφ dφ ddφ
  have lim := max_le_iff.mp hL
  have lim₁ := max_le_iff.mp lim.2
  have lim₂ := max_le_iff.mp lim₁.2
  have lim₃ := max_le_iff.mp lim₂.2
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl lim.1 E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  let s := δ / 2 / (l : ℝ)
  let V := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
  let J := (oneHoleLiftGateMap S z s V (m+3)).restrictScalars ℝ
  let H := fun f : Q.Carrier => OneHoleLiftTest z s (δ / 4 / (l : ℝ)) (Q.evaluation f)
  let G := originalDriftForcing I κ (⇑F) w
  have extra : OneHoleMixedRows I K w ψ B :=
    target.2 l hl lim₂.1 E g Q a χ w F mode ψ outer capψ.1 capψ.2.1 capψ.2.2
      (fun i => (dψ i).2.2)
  have inc : OneHoleHessian (tagMaskedColumn φ K (F - t • energyValue I w)) P :=
    force.2 l hl lim₃.2 E g shift Q a χ w F mode φ inside capφ
  have paid : OneHoleHessian (K.compLpL 2 volume (cutColumn φ G - chartError I φ w)) T :=
    oneHole_localized_hessian hn I hI K w ψ φ plateau κ t F extra ht capφ dφ ddφ inc
  have mainRow : OneHoleMixedRows I K w φ B :=
    target.2 l hl lim₂.1 E g Q a χ w F mode φ inside capφ.1 capφ.2.1 capφ.2.2
      (fun i => (dφ i).2.2)
  have errRow : OneHoleMixedRows I J w φ Y :=
    err.2 l hl lim₃.1 E g Q a χ w F mode φ inside capφ.1 capφ.2.1 capφ.2.2
      (fun i => (dφ i).2.2)
  refine Exists.elim (gates.2 l hl lim₁.1 E g shift Q) (fun A gate => ?_)
  have compat : I.comp A = K.comp I := gate.1
  exact oneHole_third_of_hessian I Q.evaluation_injective' H w G (ball 0 R) mode.law
    A K J C compat gate.2.1 gate.2.2.2 gate.2.2.1 φ inside (B := B) (Y := Y) (T := T)
    mainRow errRow paid

end ThermalCrystals.Ground
