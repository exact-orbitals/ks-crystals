import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterFormJoin
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS
import ThermalCrystals.Ground.LiftPhysicalDerivativeRows
import ThermalCrystals.Ground.TheoremJTestsGlue
import ThermalCrystals.Ground.TwoHoleTailWeights

/-! # Project the localized primitive and the first form flux on the sharp graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys

private theorem letter_projection_injective (I : Q →L[ℝ] H) (inj : Function.Injective I) :
    Function.Injective (I.compLpL 2 (volume : Measure (Space n))) := by
  intro u v eq
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL u,I.coeFn_compLpL v] with x a b
  exact inj (a.symm.trans ((congrArg (fun z : Column n H => z x) eq).trans b))

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
attribute [local instance] normPhysicalGraph

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
/-- Both operator bounds in firstLift_letter_form_rows and both
injections for the empty gradient, on the same (δ/2)/l form.
The coefficient enters only through the directional derivative at k. -/
theorem PhysicalSecondTagFields.m1_letter_flux_bounds
    (Q : Γ.NormingExteriorForm hn gr X Y (δ/2/(l:ℝ)) C)
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (hD : 1 ≤ D) (hK : 0 ≤ K 1) (k : Fin 3) :
    let I := Q.evaluation.restrictScalars ℝ
    let I₃ := I.compLpL 2 (volume : Measure Phys)
    let T := F.varyingDomain ha hD
    let V := (energyTransverse I).comp T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let Bₖ := F.lp 1 (Fin.cons (yAxis k) Fin.elim0)
    Function.Injective I₃ ∧ Function.Injective J ∧ I₃.comp V = J ∧
      ‖V‖ ≤ Real.sqrt D ∧ ‖m1FormFlux V Bₖ‖ ≤ Real.sqrt D * K 1 := by
  intro I I₃ T V J Bₖ
  have hI : Function.Injective I := physicalEvaluation_injective Q
  have hv : ‖V‖ ≤ Real.sqrt D := by
    have dp := zero_lt_one.trans_le hD
    simpa only [one_div,inv_inv] using varying_transverse_norm I (F.lp 0 Fin.elim0) T
      (one_div_pos.mpr dp) ((div_le_one dp).mpr hD) hD (F.lp_comparison ha)
  have hb : ∀ᵐ y ∂volume, ‖Bₖ y‖ ≤ K 1 := by
    simpa [Bₖ,yAxis,EuclideanSpace.single,PiLp.norm_single] using
      F.lp_bound 1 (Fin.cons (yAxis k) Fin.elim0)
  have adj : ‖V.adjoint‖ ≤ Real.sqrt D := (LinearIsometryEquiv.norm_map _ _).le.trans hv
  exact ⟨letter_projection_injective (n := 3) I hI,(energyValue_injective (m := 3) I hI).comp
    T.toGraph.injective,ContinuousLinearMap.ext (fun _ => rfl),hv,
    (V.adjoint.opNorm_comp_le (secondTagFormAction Bₖ)).trans
      (mul_le_mul adj (secondTagFormAction_norm Bₖ hK hb) (norm_nonneg _) (Real.sqrt_nonneg _))⟩

open Transport
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S (M.q*l^3-2)

end ThermalCrystals.Ground.GroundCell
