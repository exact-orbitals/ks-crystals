import ThermalCrystals.Ground.OneHoleJetLiftBudget

/-! # First mixed rows for the entire compactly cut mode

The commutator is itself a graph value. Its derivative therefore costs
one first mixed row for each derivative of the cutoff and a base row for
each diagonal second derivative of that cutoff.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A single cutoff is used for the base, its true derivatives including
the cutoff derivative, and the masked kinetic commutator. -/
def OneHoleCutRows (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w : energyGraph n I) (ψ : Cutoff n) (B : ℝ) : Prop :=
  ∃ (b : energyGraph n I) (v : Fin n → energyGraph n I) (r : energyGraph n I),
    energyValue I b = K.compLpL 2 volume (energyValue I (cutEnergy I ψ w)) ∧ ‖b‖ ≤ B ∧
    (∀ i, energyValue I (v i) = K.compLpL 2 volume (energyGradient I i (cutEnergy I ψ w))) ∧
    (∀ i, ‖v i‖ ≤ B) ∧ energyValue I r = K.compLpL 2 volume (chartError I ψ w) ∧ ‖r‖ ≤ B

private theorem assemble_cut_rows (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) (ψ : Cutoff n)
    {B V : ℝ} (hV : 0 ≤ V)
    (val : ‖cutEnergy I ψ (transverseMask I A K compat w)‖ ≤ B)
    (der : ∀ i, ‖cutEnergy I (cutDeriv i ψ) (transverseMask I A K compat w)‖ ≤ B)
    (diag : ∀ i, ‖cutEnergy I (cutDeriv i (cutDeriv i ψ)) (transverseMask I A K compat w)‖ ≤ B)
    (first : ∀ i, ∃ v : energyGraph n I,
      energyValue I v = cutColumn ψ (K.compLpL 2 volume (energyGradient I i w)) ∧ ‖v‖ ≤ V)
    (cross : ∀ i, ∃ v : energyGraph n I,
      energyValue I v = cutColumn (cutDeriv i ψ) (K.compLpL 2 volume (energyGradient I i w)) ∧ ‖v‖ ≤ V) :
    OneHoleCutRows I K w ψ (max (B+V) ((n : ℝ)*(V+(1/2)*B))) := by
  choose v read cost using first
  choose y obs bd using cross
  let t := transverseMask I A K compat w
  let r := fun i => y i + (1/2 : ℝ) • cutEnergy I (cutDeriv i (cutDeriv i ψ)) t
  refine ⟨cutEnergy I ψ t,fun i => cutEnergy I (cutDeriv i ψ) t + v i,∑ i, r i,
    ?_,val.trans ((le_add_of_nonneg_right hV).trans (le_max_left _ _)),?_,?_,?_,?_⟩
  · simp only [t,cutEnergy_value,transverseMask_value,cutColumn_compLp]
  · intro i
    simp only [t,map_add,cutEnergy_value,transverseMask_value,read,cutEnergy_gradient,cutColumn_compLp]
  · intro i
    exact (norm_add_le _ _).trans ((add_le_add (der i) (cost i)).trans (le_max_left _ _))
  · simp only [chartError,map_sum,r,t,map_add,map_smul,obs,cutEnergy_value,transverseMask_value,
      cutColumn_compLp]
  · refine (norm_sum_le _ _).trans (le_trans ?_ (le_max_right _ _))
    have cap (i : Fin n) : ‖r i‖ ≤ V + (1/2)*B := by
      dsimp only [r]
      refine (norm_add_le _ _).trans (add_le_add (bd i) ?_)
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact mul_le_mul_of_nonneg_left (diag i) (by norm_num)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

end LiftRegularity

/-- Uniform graph bounds for the full cutoff product and the commutator.
The only cutoff data through order three are fixed before the cell. -/
theorem oneHole_lift_cut_rows {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs / 4) (shift D : ℝ) (d p q m : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → (∀ X, |ψ X| ≤ D) →
            (∀ i X, |cutDeriv i ψ X| ≤ D) → (∀ i j X, |cutDeriv j (cutDeriv i ψ) X| ≤ D) →
            (∀ i j k X, |cutDeriv k (cutDeriv j (cutDeriv i ψ)) X| ≤ D) →
            OneHoleCutRows I K w ψ B := by
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+1)) (fun _ byGate => ?_)
  refine Exists.elim byGate (fun L₀ gates => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q (m+1)) (fun B byBudget => ?_)
  refine Exists.elim byBudget (fun L₁ budget => ?_)
  refine Exists.elim (oneHole_lift_first_gain_paid M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q m) (fun V byGain => ?_)
  refine Exists.elim byGain (fun L₂ gain => ?_)
  refine ⟨max (B+V) (((2*d+3 : ℕ) : ℝ)*(V+(1/2)*B)),max L₀ (max L₁ L₂),
    (add_nonneg budget.1 gain.1).trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ inside hψ dψ ddψ dddψ
  have h₀ : L₀ ≤ l := (max_le_iff.mp hL).1
  have h₁ : L₁ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).1
  have h₂ : L₂ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).2
  as_aux_lemma =>
    refine Exists.elim (gates.2 l hl h₀ E g shift Q) (fun A gate => ?_)
    have compat : I.comp A = K.comp I := gate.1
    have low := budget.2 l hl h₁ E g Q a χ w F mode
    have high := gain.2 l hl h₂ E g Q a χ w F mode
    have sub (i : Fin (2*d+3)) : tsupport (cutDeriv i ψ) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset (f := ⇑ψ) ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
    have sub₂ (i : Fin (2*d+3)) : tsupport (cutDeriv i (cutDeriv i ψ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset (f := ⇑(cutDeriv i ψ)) ℝ
        (EuclideanSpace.single i (1:ℝ))).trans (sub i)
    exact assemble_cut_rows I A K compat w ψ (B := B) (V := V) gain.1
      ((low ψ inside hψ dψ).2.2.2 A compat)
      (fun i => (low (cutDeriv i ψ) (sub i) (dψ i) (ddψ i)).2.2.2 A compat)
      (fun i => (low (cutDeriv i (cutDeriv i ψ)) (sub₂ i) (ddψ i i) (dddψ i i)).2.2.2 A compat)
      (high ψ inside hψ dψ ddψ)
      (fun i => high (cutDeriv i ψ) (sub i) (dψ i) (ddψ i) (dddψ i) i)

end ThermalCrystals.Ground
