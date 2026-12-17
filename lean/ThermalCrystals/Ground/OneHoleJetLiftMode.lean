import ThermalCrystals.Ground.OneHoleJetLiftForcing
import ThermalCrystals.Ground.OneHoleJetLiftPower
import ThermalCrystals.Ground.OneHoleJetLiftDrift

/-! # One physical mode for both energy tests -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
open private expCut_mem from ThermalCrystals.Ground.PhysicalLiftedCuspGraph

theorem oneHole_lift_zero_transverse (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (d : ℕ) (a : Fin (2*d+1))
    (κ : ℝ) (χ : Cutoff (2*d+3)) :
    cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a (0 : Column 3 F))) = 0 := by
  have sub := realModeCoefficient_sub ⟨d,a⟩ (0 : Column 3 F) 0
  simp only [sub_self] at sub
  have zero : jetColumn (normalizedRealMode d a (0 : Column 3 F)) = 0 := by
    apply Lp.ext
    filter_upwards [jetColumn_ae (realMode_form_mass d a (0 : Column 3 F)).1,
      ae_lifted_radius d sub, Lp.coeFn_zero F 2 volume] with x h s e
    rw [e]
    exact h.trans (by simp only [s, smul_zero, Pi.zero_apply])
  rw [zero]
  apply Lp.ext
  filter_upwards [(expCut_mem κ χ (0 : Column (2*d+3) F)).coeFn_toLp,
    cutColumn_ae χ (0 : Column (2*d+3) F), Lp.coeFn_zero F 2 volume] with x h t e
  exact h.trans (by simp only [t,e,Pi.zero_apply,smul_zero])

end LiftRegularity

open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

-- Convert just the two ambient pairings. The weak gradient and the graph
-- use the same restriction of scalars as the tensor projection.
private theorem mode_column_test {S : Lattice} {n : ℕ} (r : ℝ) (x y v : ColumnSpace S n)
    (h : r + (1/2 : ℝ) * inner ℝ x v = inner ℝ y v) :
    r + (1/2 : ℝ) * @inner ℝ (ColumnSpace S n)
        (InnerProductSpace.complexToReal : InnerProductSpace ℝ (ColumnSpace S n)).toInner x v =
      @inner ℝ (ColumnSpace S n)
        (InnerProductSpace.complexToReal : InnerProductSpace ℝ (ColumnSpace S n)).toInner y v := by
  let native : InnerProductSpace ℝ (ColumnSpace S n) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  rw [same_real_inner native restricted x v, same_real_inner native restricted y v] at h
  exact h

private theorem mode_zero_test {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (φ : Phys → ℝ) (v : F) :
    inner ℝ (∫ x, φ x • (0 : Column 3 F) x) v = 0 := by
  have zero : (∫ x, φ x • (0 : Column 3 F) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero F 2 volume] with x e
    simp [e]
  rw [zero, inner_zero_left]

private theorem mode_gauge_from_row {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (d : ℕ) (a : Fin (2*d+1)) (Z : ℝ) {R : ℝ} (hR : 0 < R)
    (χ : Cutoff (2*d+3)) (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R,
      ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (u : Column 3 F) (du : Fin 3 → Column 3 H) (G : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => du i))
    (test : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 R → ∀ v : F, D v →
      inner ℝ (∫ x, φ x • u x) v +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I v) =
        inner ℝ (∫ x, φ x • G x) (I v)) :
    let P := I.compLpL 2 volume u
    let κ := oneHoleCuspRate Z d
    ∃ (w : energyGraph (2*d+3) I) (source : Column (2*d+3) H),
      (∀ᵐ X ∂volume, X ∈ ball 0 R → energyValue I w X =
        cuspGauge κ X • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖)) ∧
      source = cuspSourceColumn κ χ (jetColumn (fun X : PartialWaveSpace d =>
        normalizedRealMode d a G X - (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖))) ∧
      ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I (ball 0 R) θ →
        (∀ᵐ X ∂volume, D (energyTransverse I θ X)) →
        EnergyEquationAt I w θ (originalDriftForcing I κ (⇑source) w) 0 := by
  intro P κ
  have tensor (φ : Phys → ℝ) (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ)
      (inside : tsupport φ ⊆ ball 0 R) (v : F) (hv : D v) :
      inner ℝ (∫ x, φ x • u x) v +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I v) =
        inner ℝ (∫ x, φ x • G x) (I v) + inner ℝ (∫ x, φ x • (0 : Column 3 F) x) v := by
    rw [mode_zero_test φ v, add_zero]
    exact test φ sm cp inside v hv
  have bridge := oneHole_gauge_of_tensor_tests (F := F) (H := H) I inj D d a Z hR χ
    plateau u (0 : Column 3 F) du G weak tensor
  refine Exists.elim bridge.2 (fun w data => ?_)
  let source := cuspSourceColumn κ χ (jetColumn (fun X : PartialWaveSpace d =>
    normalizedRealMode d a G X - (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖)))
  refine ⟨w, source, data.2.1, rfl, ?_⟩
  intro θ interior adm
  have eq := congrArg (EnergyEquationAt I w θ (originalDriftForcing I κ (⇑source) w))
    (oneHole_lift_zero_transverse F d a κ χ)
  exact eq.mp (data.2.2 θ interior adm)

/-- The value, the projected source and the tested graph law refer to the
same mode. There is no separate transverse source. -/
structure OneHoleLiftMode {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c : Phys) (δ Z R shift : ℝ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift)
    (d : ℕ) (a : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ))
    (F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))) : Prop where
  plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1
  value : ∀ᵐ X ∂volume, X ∈ ball 0 R → energyValue (Q.evaluation.restrictScalars ℝ) w X =
    oneHoleMaskedLiftedProfile E c Z (δ / 4) d a X
  source :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z := cellPoint S c
    let k := shift + oneHoleNuclearPart M l hl g z 0
    ∃ (P A : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
      HasHilbertWeakGradientN P (fun i => du i) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 R → P x =
        oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 R →
        A x = (k : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) ∧
      F = cuspSourceColumn (oneHoleCuspRate Z d) χ (jetColumn (fun X : PartialWaveSpace d =>
        normalizedRealMode d a (parentPrimaryPole Z P + A) X -
          (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖)))
  law :
    let I := Q.evaluation.restrictScalars ℝ
    let z := cellPoint (Λ.supercell l hl) c
    ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I (ball 0 R) θ →
      (∀ᵐ X ∂volume, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
        (Q.evaluation (energyTransverse I θ X))) →
      EnergyEquationAt I w θ (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w) 0

/-- A common chart for all degrees and gates. The form shift and both
cutoffs may be chosen after the radius and the cell threshold. -/
theorem oneHole_lift_mode_exists {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (R : ℝ) (L : ℕ), 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs / 4 ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift) (d : ℕ) (a : Fin (2*d+1)) (χ : Cutoff (2*d+3)),
        (∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1) →
        ∃ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun r rows => ?_)
  refine Exists.elim rows (fun L data => ?_)
  let R := min r (r_obs / 4)
  have hR : 0 < R := lt_min data.1 (by positivity)
  have sub : ball (0 : Phys) R ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  refine ⟨R,L,hR,(min_le_left _ _).trans data.2.1,min_le_right _ _,?_⟩
  intro l hl hL E g shift Q d a χ plateau
  as_aux_lemma =>
    refine Exists.elim (data.2.2.2 l hl hL E g shift Q) (fun u gradients => ?_)
    refine Exists.elim gradients (fun du sources => ?_)
    refine Exists.elim sources (fun A row => ?_)
    let I := Q.evaluation.restrictScalars ℝ
    let P := I.compLpL 2 volume u
    let z := cellPoint (Λ.supercell l hl) c
    let D := fun f : Q.Carrier => OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
      (Q.evaluation f)
    let G := parentPrimaryPole Z P + A
    have lifted := mode_gauge_from_row I Q.evaluation_injective' D d a Z hR χ plateau
      u du G row.1 (fun φ sm cp inside v hv =>
        mode_column_test (inner ℝ (∫ x, φ x • u x) v) (modeKinetic φ (fun i => du i))
          (∫ x, φ x • G x) (I v) (row.2.2.2 φ sm cp (inside.trans sub) v hv))
    refine Exists.elim lifted (fun w sources => ?_)
    refine Exists.elim sources (fun F mode => ?_)
    let b := oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) z (δ / 4 / (l : ℝ))
    have read : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x) :=
      row.2.1.mono fun _ h hx => h (sub hx)
    refine ⟨w,F,plateau,?_,⟨P,A,du,row.1,read,?_,mode.2.1⟩,?_⟩
    · have hv := oneHole_lift_value_of_chart E c d a Z hR b P read
      filter_upwards [mode.1,hv] with X v t hx using (v hx).trans (t hx)
    · exact row.2.2.1.mono fun _ h hx => h (sub hx)
    · intro I' z' θ interior adm
      have accepted : ∀ᵐ X ∂volume, D (energyTransverse I θ X) := adm
      have law : EnergyEquationAt I w θ
          (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w) 0 :=
        mode.2.2 θ interior accepted
      exact law

end ThermalCrystals.Ground
