import ThermalCrystals.Ground.LateDetectorLocal3
import ThermalCrystals.Ground.OriginReadLocal

/-! The scalar readout uses the very same graph vectors as the terminal gate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol Transport

private theorem choose_on_tail {V : ℕ → Type} [∀ n, Zero (V n)] {P : ∀ n, V n → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) :
    ∃ x : ∀ n, V n, ∀ᶠ n in atTop, P n (x n) := by
  classical
  let x (n : ℕ) := if hx : ∃ y, P n y then hx.choose else 0
  refine ⟨x,?_⟩
  filter_upwards [h] with n hn
  simp only [x, dif_pos hn]
  exact hn.choose_spec

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Retain the physical realization, both plateau equalities, and the symbol
bounds on the support of the same test and its image. -/
def testAt (green : T.TestGreen) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r s ε β C K τ U : ℝ) (b : Fin (2*T.q+1)) (i : Fin 3)
    (j : ℕ) (ξ : T.TestColumn j) : Prop :=
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
  let hn : M.q * l ^ 3 = N+2 := (Nat.sub_add_cancel (T.two j)).symm
  let hI : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c Z) (closedBall c r) :=
    ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).contDiffOn).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
  let hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η R (M.charge T.p.1)) (closedBall R r) :=
    ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R (M.charge T.p.1)).contDiffOn).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
  let sf := rep S _ (countSmooth S l (greenProjection S c) (greenProjection S R) N)
  let mf := rep S _ (patchAmplitude_smooth E.cell.green_eq η hI hJ
    (isCompact_closedBall c r) (isCompact_closedBall R r) (n := N))
  let f := normingPhysicalPair sf mf
  let w := E.twoHoleNormingVector (T.two j) (green j) c R Z (M.charge T.p.1) s T.q b i
  let χ := twoHoleColumnMult S
    (LocalGate.physical (cellPoint S c) (cellPoint S R) s l K f)
  ∃ Q : E.NormingExteriorForm hn (green j) (cellPoint S c) (cellPoint S R) (β/(l:ℝ)) C,
  ∃ v : ColumnSpace' S N, ‖v‖ ≤ 3*ε/4 ∧ ∃ test : PhysicalNormingTest Q (16*s/(l:ℝ)) K τ ε U f v w,
    ξ = Q.evaluation test.test ∧
    (χ (Q.evaluation test.test) = Q.evaluation test.test ∧
     χ (Q.evaluation test.image) = Q.evaluation test.image) ∧
    ∀ᵐ p ∂columnMeasure' S N,
      Q.evaluation test.test p ≠ 0 ∨ Q.evaluation test.image p ≠ 0 →
      E.twoHoleCountSymbol c R p ≤ 3*K ∧ E.twoHoleFieldSymbol η c R Z (M.charge T.p.1) r p ≤ 3*K

/-- Take a single sequence of test vectors, extending it by zero at any
exceptional initial indices. Cutoff and form constants stay fixed when
the caller prescribes arbitrarily small averaging charts. -/
theorem selected_origin (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (base : GroundCell.SmearBaseCap Λ) (moving : GroundCell.SmearMovingMass Λ)
    (late : LateTestInput M) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r : ℝ, r < a →
    ∀ (green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
      (T.seq.ensemble j).cell.green)
      (b : Fin (2*T.q+1)) (i : Fin 3) {ε : ℝ}, 0 < ε → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
      ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z (M.charge T.p.1) s T.q b i)‖) →
    ∃ β > (0 : ℝ), β ≤ s/2 ∧ ∃ C ≥ (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ τ > (0 : ℝ),
    ∃ U ≥ (0 : ℝ), ∃ Ξ : ∀ n, T.TestColumn (φ n),
      (∀ᶠ n in atTop, T.testAt green η hη r s ε β C K τ U b i (φ n) (Ξ n)) ∧
      T.testRead green s ε U b i φ Ξ ∧
      ∀ cap > (0 : ℝ), ∃ u h : ℝ, 0 < u ∧ 0 < h ∧ u ≤ h ∧ h ≤ cap ∧
        ∀ {L : ℝ} (D : TheoremJLimitData T.q Z (M.charge T.p.1) L),
          (∃ᶠ n in atTop, T.smearedOrigin green s b i φ Ξ u h n ≤ (D.u i).re + ε^2/16) → False := by
  obtain ⟨sMax,hMax,step⟩ := T.late_detector jet h4 base moving late
  refine ⟨sMax,hMax,?_⟩
  intro s hs small
  obtain ⟨a,ha,obs⟩ := step s hs small
  refine ⟨a,ha,?_⟩
  intro η ρ hη hρ r hr green b i ε hε φ mono lead
  obtain ⟨β,hβ,hβs,C,hC,K,hK,τ,hτ,U,hU,tests⟩ := obs η hη hρ r hr green b i hε mono lead
  have available : ∀ᶠ n in atTop, ∃ ξ : T.TestColumn (φ n),
      T.testAt green η hη r s ε β C K τ U b i (φ n) ξ := by
    filter_upwards [tests] with n hn
    obtain ⟨Q,v,hv,test,plateau,symbols⟩ := hn
    exact ⟨Q.evaluation test.test,Q,v,hv,test,rfl,plateau,symbols⟩
  obtain ⟨Ξ,selected⟩ := choose_on_tail (V := fun n => T.TestColumn (φ n)) available
  have read : T.testRead green s ε U b i φ Ξ := by
    unfold testRead
    filter_upwards [selected] with n hn
    obtain ⟨Q,v,_,test,eq,_,_⟩ := hn
    rw [eq]
    refine ⟨?_,test.detection⟩
    exact (le_add_of_nonneg_right (norm_nonneg test.test)).trans
      ((le_add_of_nonneg_right (norm_nonneg (Q.evaluation test.image))).trans
        ((le_add_of_nonneg_right (norm_nonneg test.image)).trans test.norm_bound))
  refine ⟨β,hβ,hβs,C,hC,K,hK,τ,hτ,U,hU,Ξ,selected,read,?_⟩
  intro cap hcap
  exact T.no_smeared_origin jet h4 hW hI hs hε hU mono read hcap

end CFinalGDRetained
end ThermalCrystals.Ground
