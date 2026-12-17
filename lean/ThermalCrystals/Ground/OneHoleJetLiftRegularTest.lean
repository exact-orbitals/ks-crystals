import ThermalCrystals.Ground.OneHoleJetLiftSignedStep
import ThermalCrystals.Ground.OneHoleJetLiftPairPhysical

/-! # The remaining fourth test on the regular summand

The projected signed product is now charged to a pre-cell constant
and one quarter of the tested energy. The independent term left in
this implication is the shift, radial drift and cutoff commutator.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-sided bound on the regular summand against the actual third
graph. Its step threshold may depend on the cell and the graph. -/
def OneHoleRegularTest (I : F →L[ℝ] H) (V R : Column n H) (X : ℝ) : Prop :=
  ∀ v : List (Fin n) → energyGraph n I, energyValue I (v []) = V →
    (∀ a, a.length < 3 → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a)) →
    ∀ r : Fin n → Fin n → Column n H, OneHoleHessianRows R r →
      ∀ a b i k, OneHolePairCap I (v [i,b,a]) (r a b) i k (1/4) X

theorem oneHole_fourth_test_of_regular (I : F →L[ℝ] H) (V P R : Column n H)
    {A X : ℝ} (step : ∀ p, OneHoleHessianRows P p → ∀ i j k : Fin n, ∀ h : ℝ,
      ‖difference (EuclideanSpace.single k 1) h (p i j)‖ ≤ A)
    (reg : OneHoleRegularTest I V R X) :
    OneHoleFourthTest I V P R ((Real.sqrt 2*A)^2 + X) := by
  intro v val d p r hp hr a b i k
  have sig := oneHole_pair_cap_of_norm I (v [i,b,a]) (p a b) i k (T := A)
    (.of_forall (step p hp a b k))
  rw [show (1/2:ℝ) = 1/4+1/4 by norm_num]
  exact oneHole_pair_cap_add I (v [i,b,a]) sig (reg v val d r hr a b i k)


private theorem regularClose090 (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w : energyGraph n I) (φ : Cutoff n) (P U : Column n H) (A B X : ℝ)
    (step : ∀ s, OneHoleHessianRows P s → ∀ i j k : Fin n, ∀ h : ℝ,
      ‖difference (EuclideanSpace.single k 1) h (s i j)‖ ≤ A)
    (paid : OneHoleFourthTest I (tagMaskedColumn φ K (energyValue I w)) P (U-P)
      ((Real.sqrt 2*A)^2 + X) → OneHoleEnergyRows 4 I K w φ B)
    (reg : OneHoleRegularTest I (tagMaskedColumn φ K (energyValue I w)) (U-P) X) :
    OneHoleEnergyRows 4 I K w φ B := by
  have test : OneHoleFourthTest I (tagMaskedColumn φ K (energyValue I w)) P (U-P)
      ((Real.sqrt 2*A)^2 + X) :=
    oneHole_fourth_test_of_regular (A := A) (X := X) I
      (tagMaskedColumn φ K (energyValue I w)) P (U-P) step reg
  exact paid test

end LiftRegularity

private def regularBounds090 : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c),
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D X : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
    ∃ (A B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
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
            (∀ s, OneHoleHessianRows P s → ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
              ‖difference (EuclideanSpace.single k 1) h (s i j)‖ ≤ A) ∧
            (OneHoleFourthTest I (tagMaskedColumn φ K (energyValue I w)) P (U-P)
              ((Real.sqrt 2*A)^2 + X) → OneHoleEnergyRows 4 I K w φ B)


private theorem regularSelect090 : regularBounds090 := by
  unfold regularBounds090
  intro Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear
  refine Exists.elim (oneHole_lift_fourth_of_pair M c hc hδ η hη hr hfit hclear)
    (fun r₀ rows => ?_)
  refine Exists.elim (oneHole_signed_hessian_step M c hc hδ η hη hr hfit hclear)
    (fun r₁ step => ?_)
  refine ⟨min r₀ r₁,lt_min rows.1 step.1,(min_le_left _ _).trans rows.2.1,
    (min_le_left _ _).trans rows.2.2.1,?_⟩
  intro R hR le shift D X d p q m hn
  have le₀ : R ≤ r₀ := le.trans (min_le_left _ _)
  have le₁ : R ≤ r₁ := le.trans (min_le_right _ _)
  refine Exists.elim (step.2.2.2 R hR le₁ D d p q m) (fun A byA => ?_)
  refine Exists.elim byA (fun L₁ signed => ?_)
  let Y₀ := (Real.sqrt 2*A)^2 + X
  refine Exists.elim (rows.2.2.2 R hR le₀ shift D Y₀ d p q m hn) (fun B byB => ?_)
  refine Exists.elim byB (fun C byC => ?_)
  refine Exists.elim byC (fun Y byY => ?_)
  refine Exists.elim byY (fun L₀ paid => ?_)
  refine ⟨A,max B (oneHoleFourthCost C Y Y₀),max L₀ L₁,paid.1.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ φ outer inside flat capψ dψ capφ dφ ddφ t P G U
  have lim := max_le_iff.mp hL
  constructor
  · exact signed l hl lim.2 E g shift Q a χ w F mode ψ φ outer inside flat capψ capφ dφ
  · exact paid.2.2.2 l hl lim.1 E g Q a χ w F mode ψ φ outer inside flat capψ dψ capφ dφ ddφ


private def regularGoal090 : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c),
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D X : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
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
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            OneHoleCutBudget ψ D → (∀ i, OneHoleCutBudget (cutDeriv i ψ) D) →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            (∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D) →
            let t := shift + oneHoleNuclearPart M l hl g z 0
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
            let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
            OneHoleRegularTest I (tagMaskedColumn φ K (energyValue I w)) (U-P) X →
            OneHoleEnergyRows 4 I K w φ A


private theorem regularProof090 : regularGoal090 := by
  unfold regularGoal090
  intro Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear
  refine Exists.elim (@regularSelect090 Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear)
    (fun r rows => ?_)
  refine ⟨r,rows.1,rows.2.1,rows.2.2.1,?_⟩
  intro R hR le shift D X d p q m hn
  refine Exists.elim (rows.2.2.2 R hR le shift D X d p q m hn) (fun A byA => ?_)
  refine Exists.elim byA (fun B byB => ?_)
  refine Exists.elim byB (fun L paid => ?_)
  refine ⟨B,L,paid.1,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ φ outer inside flat capψ dψ capφ dφ ddφ t P G U reg
  have both := paid.2 l hl hL E g Q a χ w F mode ψ φ outer inside flat capψ dψ capφ dφ ddφ
  exact LiftRegularity.regularClose090 I K w φ P U A B X both.1 both.2 reg


/-- Fourth graph reduction with the signed product discharged.
Only the regular test remains as a condition. -/
theorem oneHole_lift_fourth_of_regular {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D X : ℝ) (d p q m : ℕ), 4 < 2*d+3 →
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
          ∀ ψ φ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            OneHoleCutBudget ψ D → (∀ i, OneHoleCutBudget (cutDeriv i ψ) D) →
            OneHoleCutBudget φ D → (∀ i, OneHoleCutBudget (cutDeriv i φ) D) →
            (∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D) →
            let t := shift + oneHoleNuclearPart M l hl g z 0
            let P := tagMaskedColumn φ K (F - t • energyValue I w)
            let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
            let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
            OneHoleRegularTest I (tagMaskedColumn φ K (energyValue I w)) (U-P) X →
            OneHoleEnergyRows 4 I K w φ A :=
  @regularProof090 Λ M c ρ_c Z δ hc hδ η ρ r_obs hη hr hfit hclear

end ThermalCrystals.Ground
