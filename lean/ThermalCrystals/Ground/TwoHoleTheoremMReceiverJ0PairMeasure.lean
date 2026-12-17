import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPhysical
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideField
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetter
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry

/-! # The unweighted paired seed and its critical radial observation -/

/-! # The three observations and one kinetic column from the retained pair -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

/-- Extract the one X derivative needed by the kinetic product from the
same mixed jet used to price the measured row. -/
theorem m1_window_box_one {m p : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (χ : Cutoff m) (η : Cutoff 3)
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (jet : IsMixedSobolevJet (p+1) 2 Y) {C : ℝ} (cap : mixedJetNormSq Y (p+1) 2 ≤ C^2)
    (j k : Fin 3) :
    ∃ D : List (Fin m) → Space m → Column 3 H, IsHilbertSobolevJet 1 D ∧
      m1_box χ η (Y [] [j,k]) = jetColumn (D []) := by
  obtain ⟨Z,e,dz,_⟩ := topZero_mixed_rows_budget χ η jet [j,k] (by simp) (abs_nonneg C)
    (by rw [sq_abs]; exact cap)
  refine ⟨fun t => ⇑(Z t),⟨fun t _ => Lp.memLp _,fun t ht => dz t (by omega)⟩,?_⟩
  exact e.symm.trans (Lp.ext (jetColumn_ae (Lp.memLp (Z []))).symm)

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
attribute [local instance] GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

set_option backward.isDefEq.respectTransparency false in
/-- Select the ordinary and differentiated observations using only
the same unweighted jet. Keep the extra δ mask in the wide read. -/
theorem m2_receiver_pair_measure (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    {green : GreenLocalRepresentative S E.cell.green} (c R : Phys)
    {δ C a D b L A : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ) (lb : L ≤ b)
    {Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (o : ℝ) (χ : Cutoff (2*d+3)) (η : Cutoff 3) (j k : Fin 3)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Chart d) L)
    {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K} :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let J₀ := E.twoHolePhysicalSmoothMask c R δ
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let V := energyValue (n := 2*d+3) I
    let W := fun t => E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t
    let wide := fun t => (J₀.comp (W t)).restrictScalars ℝ
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2)
    let H := (P.restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
    let M₀ := J₀.restrictScalars ℝ
    let M₁ := M₀.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let K₀ := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let Y := fun a t z => K₀ (U a t z)
    TopZeroChartJet (d := d) (d+3) A b b (fun z => J₀ (mode z)) U →
    ∀ (w dw : energyGraph 3 V) (v : energyGraph (2*d+3) J) (f g : Chart d → K),
    MemLp f 2 volume → topZeroOuter f = energyValue V w → f =ᵐ[volume.restrict O] fine →
    energyValue V dw = energyGradient V k w →
    MemLp g 2 volume → energyValue J v = topZeroSlices g →
    cutColumn η (M₁.compLpL 2 volume ((tagCutMap χ).compLpL 2 volume
      (energyGradient V j dw))) = topZeroOuter g →
    (∀ x, P x = K₀ x) ∧
    IsMixedSobolevJet (d+3) 2 Y ∧ mixedJetNormSq Y (d+3) 2 ≤ A^2 ∧
    (∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (Chart d)),
      Y [] [] z = t (‖z.1‖,z.2)) ∧
    Y [] [] =ᵐ[volume.restrict O] (fun z => P (mode z)) ∧
    ((wide .one).compLpL 2 (volume : Measure Phys)).compLpL 2 volume (energyValue J v) =
      m1_box χ η (fun z => J₀ (U [] [j,k] z)) ∧
    H.compLpL 2 volume (energyValue J v) = m1_box χ η (Y [] [j,k]) ∧
    ∃ D₁ : List (Fin (2*d+3)) → PartialWaveSpace d → Column 3 K, IsHilbertSobolevJet 1 D₁ ∧
      H.compLpL 2 volume (energyValue J v) = jetColumn (D₁ []) := by
  intro Z ζ mode J₀ fine O I T J V W wide P H M₀ M₁ K₀ Y field w dw v f g
    mf val same read mg ex ey
  have kin : IsMixedSobolevJet (d+3) 2 Y := field.1.map_clm K₀
  have nk : ‖K₀‖ ≤ 1 := by
    unfold K₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have cap : mixedJetNormSq Y (d+3) 2 ≤ A^2 :=
    (mixedJetNormSq_map_clm_le field.1 K₀).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _)
        (pow_le_one₀ (norm_nonneg _) nk)).trans field.2.1)
  have unit : wide .one = M₀ := by
    unfold wide W
    rw [E.twoHoleWeightW1Mul_one]
    rfl
  have pass : ∀ x, P x = K₀ x := by
    intro x
    have hit : P x = K₀ (wide .one x) := (E.m1_gate_actions μ hμ c R Z ζ (o+ρ) hδ .one).1 x
    rw [unit] at hit
    exact hit.trans (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl x)
  have base : U [] [] =ᵐ[volume.restrict O] fun z => M₀ (mode z) := topZero_chart_jet_ball field lb lb
  have mask : (fun z => M₀ (f z)) =ᵐ[volume.restrict O] U [] [] := by
    filter_upwards [same,base] with z hz e
    exact (congrArg M₀ hz).trans ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R
      (half_pos hδ) (show 2*(δ/2) ≤ δ by linarith) (mode z)).trans e.symm)
  have measured : (fun z => P (M₀ (f z))) =ᵐ[volume.restrict O] Y [] [] :=
    mask.mono fun z hz => (pass _).trans (congrArg K₀ hz)
  have box : H.compLpL 2 volume (energyValue J v) = m1_box χ η (Y [] [j,k]) := by
    exact (congrArg (H.compLpL 2 volume) ex).trans
      (m1_tower_pair_project V M₀ (P.restrictScalars ℝ) χ η w dw j k read mg mf
        val.symm ey measurableSet_ball sub kin measured)
  refine ⟨pass,kin,cap,?_,?_,?_,box,?_⟩
  · exact field.2.2.1.elim fun t e => ⟨fun z => K₀ (t z),e.mono fun z h => congrArg K₀ h⟩
  · exact base.mono fun z e => (congrArg K₀ e).trans
      ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl (mode z)).trans (pass _).symm)
  · exact (congrArg (fun A => (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (energyValue J v)) unit).trans
      ((congrArg ((M₀.compLpL 2 (volume : Measure Phys)).compLpL 2 volume) ex).trans
        (m1_tower_pair_value V M₀ M₀ (fun _ => rfl) χ η w dw j k read mg mf
          val.symm ey measurableSet_ball sub field.1 mask))
  · exact (m1_window_box_one χ η kin cap j k).elim fun D₁ h => ⟨D₁,h.1,box.trans h.2⟩

end ThermalCrystals.Ground.GroundCell
