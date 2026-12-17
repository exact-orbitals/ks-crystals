import ThermalCrystals.Ground.OneHoleJetLiftRegularPaid

/-! # Fourth graph on a physical lifted mode

The intermediate cutoff carries the padded third graph. Its weight
is exactly the target weight, with the extra outer plateau used only
in the third-graph estimate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

/-- Uniform fourth graph on three nested cutoffs. The middle one is
radial. The inner one has a pre-cell cutoff budget through order five. -/
theorem oneHole_lift_fourth_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
    ∃ (A : ℝ) (L : ℕ), 0 ≤ A ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+5)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ξ ψ φ : Cutoff (2*d+3),
            tsupport (⇑ξ) ⊆ ball 0 R → tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑ψ), ⇑ξ =ᶠ[𝓝 x] fun _ => 1) →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            (∃ b : ℝ → ℝ, ∀ x, ψ x = b ‖x‖) →
            OneHoleRegularCut ξ D → OneHoleRegularCut ψ D → OneHoleRegularCut φ D →
            OneHoleEnergyRows 4 I K w φ A := by
  -- Eliminators and projections rather than `obtain`: `cases` on this goal times out.
  refine (oneHole_lift_third_paid M c hc hδ η hη hr hfit hclear).elim fun r₀ e₀ => ?_
  have h₀ := e₀.1
  have c₀ := e₀.2.1
  have o₀ := e₀.2.2.1
  have third := e₀.2.2.2
  clear e₀
  refine (oneHole_lift_fourth_of_regular M c hc hδ η hη hr hfit hclear).elim fun r₁ e₁ => ?_
  have h₁ := e₁.1
  have fourth := e₁.2.2.2
  clear e₁
  refine (exists_oneHoleNuclearPart_zero_bound M c hc).elim fun N e₂ => e₂.2.elim fun L₀ nuc => ?_
  clear e₂
  refine ⟨min r₀ r₁,lt_min h₀ h₁,(min_le_left _ _).trans c₀,(min_le_left _ _).trans o₀,?_⟩
  intro R hR le shift D d p q m hn
  refine (third R hR (le.trans (min_le_left _ _)) shift D d p q (m+1) hn).elim
    fun B e₃ => e₃.elim fun L₁ e₃ => ?_
  have pad := e₃.2
  clear e₃
  let κ := oneHoleCuspRate Z d
  let X := (Real.sqrt 2 * oneHoleRegularCost (2*d+3) κ (|shift|+N) D B)^2
  refine (fourth R hR (le.trans (min_le_right _ _)) shift D X d p q m hn).elim
    fun A e₄ => e₄.elim fun L₂ e₄ => ?_
  have hA := e₄.1
  have paid := e₄.2
  clear e₄
  refine ⟨A,max L₀ (max L₁ L₂),hA,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ξ ψ φ far outer inside high flat rad hξ hψ hφ
  obtain ⟨l₀,l₁,l₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using hL)
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₀ E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have rows : OneHoleEnergyRows 3 I K w ψ B :=
    pad l hl l₁ E g Q a χ w F mode ξ ψ far outer high hξ.cap hξ.first hψ.cap hψ.first
      (fun i => hψ.second i i)
  have regular := oneHole_regular_test_paid hn I hI K w ψ φ flat κ t F rows ht hφ
    (fun _ => oneHole_regular_mode_radial mode K ψ outer rad)
  exact paid l hl l₂ E g Q a χ w F mode ψ φ outer inside flat hψ.cap hψ.first hφ.cap hφ.first
    (fun i => hφ.second i i) regular

end ThermalCrystals.Ground
