import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Retest
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Observe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

/-! # The 8δ receiver gate on the unchanged fine form -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic LiftRegularity
/-- Composing with a map that the outer map absorbs changes nothing, fibrewise in `L²`. -/
private theorem nested_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (X Y : K →L[ℝ] K) (eq : ∀ z, X (Y z) = X z) :
    (X.compLpL 2 (volume : Measure Phys)).comp (Y.compLpL 2 volume) =
      X.compLpL 2 volume := by
  have h : X.comp Y = X := ContinuousLinearMap.ext eq
  apply ContinuousLinearMap.ext
  intro u
  exact (fiber_comp Y X u).trans (by rw [h])

attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- The 4δ mask absorbs the width-δ seed, including its second copy
at word length two. The IMS loss is measured through this same 4δ
mask. The small radius in Q and the shift remain fixed. -/
theorem PhysicalSecondTagFields.m2_receiver_gate
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative S E.cell.green}
    {c R : Phys} {δ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D) (hδ : 0 < δ) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let mask := fun r =>
      (twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (r/(l:ℝ))).restrictScalars ℝ
    let col := fun r => (mask r).compLpL 2 (volume : Measure Phys)
    let K := col (8*δ)
    ∃ (A : T.Carrier →L[ℝ] T.Carrier)
      (N : Column 3 H →L[ℝ] Column 3 (PiLp 2 (fun _ : Fin n × Fin 3 => H))),
      J.comp A = K.comp J ∧ K.toLinearMap.IsSymmetric ∧
      (∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖N (J z)‖^2) ∧
      ‖N‖ ≤ topZeroIMSCost Λ (4*δ) ∧ ‖K‖ ≤ 1 ∧
      (col (2*δ)).comp K = K ∧ K.comp (col δ) = K ∧ N.comp (col δ) = N := by
  intro I T J mask col K
  have h₄ : 0 < 4*δ := by positivity
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have red {a b : ℝ} (ha : 0 < a) (hab : 2*a ≤ b) : 0 < a/(l:ℝ) ∧ 2*(a/(l:ℝ)) ≤ b/(l:ℝ) :=
    ⟨div_pos ha hl0, by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hab hl0.le⟩
  have data : ∃ (A : T.Carrier →L[ℝ] T.Carrier)
      (N : Column 3 H →L[ℝ] Column 3 (PiLp 2 (fun _ : Fin n × Fin 3 => H))),
      J.comp A = (col (2*(4*δ))).comp J ∧ (col (2*(4*δ))).toLinearMap.IsSymmetric ∧
      (∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖N (J z)‖^2) ∧
      (col (2*(4*δ))).comp (col (4*δ)) = col (2*(4*δ)) ∧ N.comp (col (4*δ)) = N ∧
      ‖N‖ ≤ topZeroIMSCost Λ (4*δ) := by
    have g := m2_top_zero_varying_gate F ha hD h₄
    exact ⟨_,_,g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2,
      topZero_ims_norm Λ l hl n (cellPoint S c) (cellPoint S R) h₄⟩
  have ck : col (2*(4*δ)) = K := congrArg col (show (2:ℝ)*(4*δ) = 8*δ by ring)
  refine data.elim fun A hA => hA.elim fun N h => ?_
  have eqK : J.comp A = K.comp J := h.1.trans (congrArg (fun X => X.comp J) ck)
  have symK : K.toLinearMap.IsSymmetric :=
    (congrArg (fun X : Column 3 H →L[ℝ] Column 3 H => X.toLinearMap.IsSymmetric) ck).mp h.2.1
  have wideK : K.comp (col (4*δ)) = K :=
    (congrArg (fun X : Column 3 H →L[ℝ] Column 3 H => X.comp (col (4*δ)) = X) ck).mp
      h.2.2.2.1
  have pass : (col (4*δ)).comp (col δ) = col (4*δ) :=
    let r := red hδ (by linarith : 2*δ ≤ 4*δ)
    nested_map (mask (4*δ)) (mask δ)
      (twoHoleSmoothMask_comp_of_two_le S n (cellPoint S c) (cellPoint S R) r.1 r.2)
  have keep {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (M₀ : Column 3 H →L[ℝ] V)
      (h : M₀.comp (col (4*δ)) = M₀) : M₀.comp (col δ) = M₀ :=
    calc
      _ = (M₀.comp (col (4*δ))).comp (col δ) := by rw [h]
      _ = M₀.comp ((col (4*δ)).comp (col δ)) := ContinuousLinearMap.comp_assoc _ _ _
      _ = M₀ := by rw [pass,h]
  refine ⟨A,N,eqK,symK,h.2.2.1,h.2.2.2.2.2,?_,?_,keep K wideK,keep N h.2.2.2.2.1⟩
  · refine (mask (8*δ)).norm_compLpL_le.trans ?_
    unfold mask
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  · have pass' : (mask (2*δ)).comp (mask (8*δ)) = mask (8*δ) :=
      let r := red (by positivity : 0 < 2*δ) (by linarith : 2*(2*δ) ≤ 8*δ)
      ContinuousLinearMap.ext fun z =>
        twoHoleSmoothMask_comp_of_two_le' S n (cellPoint S c) (cellPoint S R) r.1 r.2 z
    apply ContinuousLinearMap.ext
    intro u
    exact (fiber_comp (mask (8*δ)) (mask (2*δ)) u).trans
      (congrArg (fun T => T.compLpL 2 (volume : Measure Phys) u) pass')

end ThermalCrystals.Ground.GroundCell
