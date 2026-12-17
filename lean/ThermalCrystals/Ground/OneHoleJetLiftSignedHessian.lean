import ThermalCrystals.Ground.OneHoleJetLiftKinetic

/-! # The physical signed Hessian on the original concentric chart

The kinetic trace is fixed before the degree and cutoff. Only its
restriction to the requested open ball enters the localized projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

/-- The signed part of the cut weighted projected forcing has an L² Hessian.
The amplitude, shift and mode are taken from the same quarter-width row.
The bound is independent of the cell and of the choice of shifted form. -/
theorem oneHole_increment_hessian_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ R : ℝ, 0 < R → R ≤ r →
    ∀ (D : ℝ) (d p q m : ℕ),
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → OneHoleCutBudget φ D →
            OneHoleHessian (tagMaskedColumn φ K (F - t • energyValue I w)) B := by
  refine Exists.elim (oneHole_signed_increment_kinetic M c hc hδ η hη hr hfit hclear)
    (fun r trace => ?_)
  refine ⟨r,trace.1,trace.2.1,trace.2.2.1,?_⟩
  intro R hR le D d p q m
  refine Exists.elim (trace.2.2.2 p q m) (fun V byV => ?_)
  refine Exists.elim byV (fun L₀ kin => ?_)
  refine Exists.elim (oneHole_increment_hessian_of_kinetic M c hc hδ η hη hr hfit hclear
    hR (le.trans trace.2.2.1) D d p q m kin.1) (fun B byB => ?_)
  refine Exists.elim byB (fun L₁ lift => ?_)
  refine ⟨B,max L₀ L₁,lift.1,?_⟩
  intro l hl hL E g shift Q S z I W K t
  refine Exists.elim (kin.2 l hl (max_le_iff.mp hL).1 E) (fun u byU => ?_)
  refine Exists.elim byU (fun k byK => ?_)
  refine Exists.elim byK (fun du row => ?_)
  have sub : ball (0 : Phys) R ⊆ ball 0 r := ball_subset_ball le
  exact lift.2 l hl (max_le_iff.mp hL).2 E g shift Q u k du row.1
    (row.2.1.mono fun _ h hx => h (sub hx))
    (fun ψ sm cp supp => row.2.2.1 ψ sm cp (supp.trans sub))
    ((lintegral_mono_set sub).trans row.2.2.2)

end ThermalCrystals.Ground
