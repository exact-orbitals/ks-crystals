import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Kinetic
import ThermalCrystals.Ground.LiftSecondTagDrift
import ThermalCrystals.Ground.LiftGraphTransport

/-! # One Hardy estimate for both parts of the differentiated drift -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Applied to the kinetic graph of D_t U, this represents D_k(c_t D_t U). -/
def m1DriftStep (I : Q →L[ℝ] H) (ζ : ℝ) (t k : Fin 3) :
    energyGraph 3 I →L[ℝ] Column 3 H :=
  (secondTagDriftMap ζ t [k]).comp (secondTagHardyMap I) +
    (secondTagDriftMap ζ t []).comp (energyGradient I k)

def m1DriftCost (ζ : ℝ) (t k : Fin 3) : ℝ :=
  liftDriftConstant ζ t [k] * Real.sqrt 8 + liftDriftConstant ζ t [] * Real.sqrt 2

theorem m1_drift_cost (I : Q →L[ℝ] H) (ζ : ℝ) (t k : Fin 3) :
    ‖m1DriftStep I ζ t k‖ ≤ m1DriftCost ζ t k := by
  have est (b : List (Fin 3)) (A : energyGraph 3 I →L[ℝ] Column 3 H)
      {a : ℝ} (h : ‖A‖ ≤ a) :
      ‖(secondTagDriftMap ζ t b).comp A‖ ≤ liftDriftConstant ζ t b * a := by
    have l := secondTagDriftMap_norm (H := H) ζ t b
    let D := secondTagDriftMap (H := H) ζ t b
    have normD : 0 ≤ liftDriftConstant ζ t b := (norm_nonneg D).trans l
    have comp := D.opNorm_comp_le A
    exact comp.trans (mul_le_mul l h (norm_nonneg A) normD)
  let A : energyGraph 3 I →L[ℝ] Column 3 H :=
    (secondTagDriftMap ζ t [k]).comp (secondTagHardyMap I)
  let B : energyGraph 3 I →L[ℝ] Column 3 H :=
    (secondTagDriftMap ζ t []).comp (energyGradient I k)
  have a : ‖A‖ ≤ liftDriftConstant ζ t [k] * Real.sqrt 8 :=
    est [k] (secondTagHardyMap I) (secondTagHardyMap_norm I)
  have b : ‖B‖ ≤ liftDriftConstant ζ t [] * Real.sqrt 2 :=
    est [] (energyGradient I k) (energyGradient_norm_le I k)
  change ‖A + B‖ ≤ liftDriftConstant ζ t [k] * Real.sqrt 8 +
    liftDriftConstant ζ t [] * Real.sqrt 2
  exact (norm_add_le A B).trans (add_le_add a b)

theorem m1_cut_rows (η : Cutoff 3) {d : Column n (Column 3 H)}
    {c : List (Fin n) → ℝ} (h : TopZeroHasRows p d c) :
    TopZeroHasRows p ((tagCutMap η).compLpL 2 volume d) (fun b => ‖(η : Phys →ᵇ ℝ)‖ * c b) :=
  by
    have bound : ‖tagCutMap (H := H) η‖ ≤ ‖(η : Phys →ᵇ ℝ)‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (cutColumn_norm η)
    exact topZero_rows_fiber _ bound h

/-- Uniform X rows for both terms in m1_drift_split. Take p = d+2 by
restriction of the first lift and R the varying-to-reference comparison.
Neither a third kinetic derivative nor a differentiated form row enters. -/
theorem m1_drift_rows (I : Q →L[ℝ] H) (R : E →L[ℝ] energyGraph 3 I)
    {D : ℝ} (hR : ‖R‖ ≤ Real.sqrt D)
    (χ : Cutoff n) (η : Cutoff 3) (ζ : ℝ) (t j k : Fin 3)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) {C : ℝ} (cap : mixedJetNormSq U p 2 ≤ C^2) :
    let Id := ContinuousLinearMap.id ℝ H
    ∃ u : Column n (energyGraph 3 Id),
      (energyValue (n := 3) Id).compLpL 2 (volume : Measure (Space n)) u = cutColumn χ (topZeroSlices (U [] [t])) ∧
      (∀ i, (energyGradient (n := 3) Id i).compLpL 2 (volume : Measure (Space n)) u = cutColumn χ (topZeroSlices (U [] [i,t]))) ∧
      let d := (m1DriftStep Id ζ t k).compLpL 2 volume u
      let cost := fun b => m1DriftCost ζ t k * m1KineticCost χ C b
      TopZeroHasRows p ((tagCutMap (cutDeriv j η)).compLpL 2 volume d)
        (fun b => ‖(cutDeriv j η : Phys →ᵇ ℝ)‖ * cost b) ∧
      TopZeroHasRows p (((energyGradient I j).comp R).adjoint.compLpL 2 volume
        ((tagCutMap η).compLpL 2 volume d))
        (fun b => (Real.sqrt 2 * Real.sqrt D) * (‖(η : Phys →ᵇ ℝ)‖ * cost b)) := by
  intro Id
  have input := m1_kinetic_drift_input χ t jet cap
  let u := input.choose
  let M : energyGraph 3 Id →L[ℝ] Column 3 H := m1DriftStep Id ζ t k
  let d : Column n (Column 3 H) := M.compLpL 2 (volume : Measure (Space n)) u
  let cost := fun w => m1DriftCost ζ t k * m1KineticCost χ C w
  let A : E →L[ℝ] Column 3 H := (energyGradient (n := 3) I j).comp R
  have bn : ‖A‖ ≤ Real.sqrt 2 * Real.sqrt D :=
    ((energyGradient (n := 3) I j).opNorm_comp_le R).trans
      (mul_le_mul (energyGradient_norm_le I j) hR (norm_nonneg R) (Real.sqrt_nonneg 2))
  have bound : ‖A.adjoint‖ ≤ Real.sqrt 2 * Real.sqrt D := by
    rw [LinearIsometryEquiv.norm_map]
    exact bn
  have hd : TopZeroHasRows p d cost :=
    topZero_rows_fiber (n := n) (p := p) (u := u) (a := m1KineticCost χ C)
      M (m1_drift_cost Id ζ t k) input.choose_spec.1
  have left := m1_cut_rows (n := n) (p := p) (H := H) (cutDeriv j η) (d := d) (c := cost) hd
  have cut := m1_cut_rows (n := n) (p := p) (H := H) η (d := d) (c := cost) hd
  have right := topZero_rows_fiber (n := n) (p := p) (H := Column 3 H) (K := E)
    A.adjoint bound cut
  exact ⟨u, input.choose_spec.2.1, input.choose_spec.2.2, left, right⟩

end ThermalCrystals.Ground.LiftRegularity
