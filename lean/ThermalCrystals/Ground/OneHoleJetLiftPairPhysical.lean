import ThermalCrystals.Ground.OneHoleJetLiftPairRows
import ThermalCrystals.Ground.OneHoleJetLiftThirdPaid

/-! # The single contraction left in the physical fourth graph

The signed part and the remainder both have paid Hessians. The
contraction at the next order is a separate input. All constants,
including the scalar cap X, are independent of the cell and mode.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

/-- With a one-sided fourth test of cost X, the physical graph bound is
the maximum of the prior third graph and the explicit fourth cost.
The same target and error cutoffs occur in every row. -/
theorem oneHole_lift_fourth_of_pair {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D X : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
    ∃ (B C Y : ℝ) (L : ℕ), 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Y ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+5)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            OneHoleCutBudget ψ D → (∀ i, OneHoleCutBudget (cutDeriv i ψ) D) →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            (∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D) →
            let t := shift + oneHoleNuclearPart M l hl g z 0
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
            let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
            OneHoleFourthTest I (tagMaskedColumn φ K (energyValue I w)) P (U-P) X →
            OneHoleEnergyRows 4 I K w φ (max B (oneHoleFourthCost C Y X)) := by
  refine Exists.elim (oneHole_lift_third_paid M c hc hδ η hη hr hfit hclear)
    (fun r₀ third => ?_)
  refine Exists.elim (oneHole_increment_hessian_paid M c hc hδ η hη hr hfit hclear)
    (fun r₁ signed => ?_)
  refine Exists.elim (oneHole_lift_second_paid M c hc hδ η hη hr hfit hclear)
    (fun r₂ mix => ?_)
  refine ⟨min r₀ (min r₁ r₂),lt_min third.1 (lt_min signed.1 mix.1),
    (min_le_left _ _).trans third.2.1,(min_le_left _ _).trans third.2.2.1,?_⟩
  intro R hR le shift D X d p q m hn
  have le₀ : R ≤ r₀ := le.trans (min_le_left _ _)
  have le₁ : R ≤ r₁ := le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have le₂ : R ≤ r₂ := le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine Exists.elim (exists_oneHoleNuclearPart_zero_bound M c hc) (fun N byN => ?_)
  refine Exists.elim byN.2 (fun L₀ nuc => ?_)
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+4))
    (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₁ gates => ?_)
  refine Exists.elim (third.2.2.2 R hR le₀ shift D d p q (m+1) hn) (fun B byTarget => ?_)
  refine Exists.elim byTarget (fun L₂ target => ?_)
  refine Exists.elim (third.2.2.2 R hR le₀ shift D d p (q+1) m hn) (fun Y byError => ?_)
  refine Exists.elim byError (fun L₃ err => ?_)
  refine Exists.elim (signed.2.2.2 R hR le₁ D d p q (m+1)) (fun A₀ byForce => ?_)
  refine Exists.elim byForce (fun L₄ force => ?_)
  refine Exists.elim (mix.2.2.2 R hR le₂ shift D d p q (m+2)) (fun B₀ byPad => ?_)
  refine Exists.elim byPad (fun L₅ pad => ?_)
  refine ⟨B,C,Y,max L₀ (max L₁ (max L₂ (max L₃ (max L₄ L₅)))),target.1,gates.1,err.1,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ φ outer inside plateau capψ dψ capφ dφ ddφ
    t P G U test
  have lim := max_le_iff.mp hL
  have lim₁ := max_le_iff.mp lim.2
  have lim₂ := max_le_iff.mp lim₁.2
  have lim₃ := max_le_iff.mp lim₂.2
  have lim₄ := max_le_iff.mp lim₃.2
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl lim.1 E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  let s := δ / 2 / (l : ℝ)
  let V := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
  let J := (oneHoleLiftGateMap S z s V (m+4)).restrictScalars ℝ
  let H := fun f : Q.Carrier => OneHoleLiftTest z s (δ / 4 / (l : ℝ)) (Q.evaluation f)
  let T := oneHoleLocalizedCost (2*d+3) (oneHoleCuspRate Z d) A₀ B₀ (|shift|+N) D
  have extra : OneHoleMixedRows I K w ψ B₀ :=
    pad.2 l hl lim₄.2 E g Q a χ w F mode ψ outer capψ.1 capψ.2.1 capψ.2.2
      (fun i => (dψ i).2.2)
  have inc : OneHoleHessian P A₀ :=
    force.2 l hl lim₄.1 E g shift Q a χ w F mode φ inside capφ
  have paid : OneHoleHessian U T :=
    oneHole_localized_hessian hn I hI K w ψ φ plateau (oneHoleCuspRate Z d) t F
      extra ht capφ dφ ddφ inc
  have reg : OneHoleHessian (U-P) (T+A₀) := oneHole_hessian_sub paid inc
  have split : U = P + (U-P) := ((add_comm P (U-P)).trans (sub_add_cancel U P)).symm
  have mainRow : OneHoleEnergyRows 3 I K w φ B :=
    target.2 l hl lim₂.1 E g Q a χ w F mode ψ φ outer inside plateau capψ dψ capφ dφ ddφ
  have errRow : OneHoleEnergyRows 3 I J w φ Y :=
    err.2 l hl lim₃.1 E g Q a χ w F mode ψ φ outer inside plateau capψ dψ capφ dφ ddφ
  refine Exists.elim (gates.2 l hl lim₁.1 E g shift Q) (fun A gate => ?_)
  have compat : I.comp A = K.comp I := gate.1
  exact oneHole_fourth_from_test I Q.evaluation_injective' H w G (ball 0 R) mode.law
    A K J gates.1 compat gate.2.1 gate.2.2.2 gate.2.2.1 φ inside
    (B := B) (Y := Y) (T := T+A₀) (P := A₀) (M := X) mainRow errRow P (U-P) split inc reg test

end ThermalCrystals.Ground
