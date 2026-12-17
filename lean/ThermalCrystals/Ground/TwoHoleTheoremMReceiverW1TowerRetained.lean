import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerSquare
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMatch
import ThermalCrystals.Ground.G1RetainedFieldPair
import ThermalCrystals.Ground.G1RetainedTail
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Actions
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMWeights

/-! # The retained field, count and tight graph at one harmonic -/

/-! # Reindex the known Cartesian gradient rows at a fixed observation -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport

/-- Reuse an already supplied count column at the G1 observation.
The count symbol has no field dependence. -/
theorem m1_tower_count_radius {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (c R : Phys) (Z ζ o oG ρ : ℝ) :
    E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .countOne =
      E.twoHoleWeightW1Mul η c R Z ζ (oG+ρ) .countOne := by
  simp only [twoHoleWeightW1Mul,twoHoleWeightMul,TwoHoleWeightW1.exponents,Real.rpow_zero]

end ThermalCrystals.Ground.GroundCell
end

/-! # Supply the wide field observation at the retained G1 radius -/

noncomputable section
open MeasureTheory Metric Filter

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic M1Tight
attribute [local instance] physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^3-2)

set_option maxHeartbeats 750000 in
/-- The symmetric operator is the field alone. Squaring it on the
already gated mode leaves precisely one copy of the wide mask. -/
theorem m1_tower_field_actions (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o δ : ℝ) :
    let W := E.twoHoleWeightW1Mul μ c R Z ζ o .field
    let J := E.twoHolePhysicalSmoothMask c R δ
    (W.restrictScalars ℝ).toLinearMap.IsSymmetric ∧
      ∀ x : K, W (W (J x)) = J (W (W x)) := by
  intro W J
  let f := E.twoHoleWeightRep μ hμ c R Z ζ o 1 0
  constructor
  · have eq : W = twoHoleColumnMult S f := E.twoHoleWeightMul_eq_columnMult μ hμ c R Z ζ o 1 0
    rw [eq]
    exact fun u v => congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S f)) u v)
  · intro x
    have commute (v : K) : W (J v) = J (W v) :=
      E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o δ .field v
    exact (congrArg W (commute x)).trans (commute (W x))

set_option maxHeartbeats 1300000 in
/-- Consume the unit first lift at parameter δ/2 and the square-field
projection through d+1 on the retained chart. The output is a local
wide field jet for the two ordered receiver rows. Its second receiver
order also supplies the tight graph after contraction by J(2δ). -/
theorem m1_tower_field_window (hN : 2 ≤ M.q*l^3) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ oL oG δ : ℝ)
    {L r s A B : ℝ} (hL : 0 < L) (lr : L ≤ r) (ls : L ≤ s)
    (d : ℕ) (a : Fin (2*d+1))
    {U V : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K} :
    let mode := E.twoHoleLiftedMode hN c R Z ζ d a
    let J := E.twoHolePhysicalSmoothMask c R δ
    let W := E.twoHoleWeightW1Mul μ c R Z ζ (oG+ρ) .field
    TopZeroChartJet (d := d) (d+3) A r s (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*(δ/2))
        (E.twoHoleWeightW1Mul μ c R Z ζ (oL+ρ) .one (mode z))) U →
    (IsMixedSobolevJet (d+1) 2 V ∧ mixedJetNormSq V (d+1) 2 ≤ B^2 ∧
      (V [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] fun z => J (W (W (mode z))))) →
    ∃ F : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K,
      IsMixedSobolevJet (d+2) 2 F ∧
      mixedJetNormSq F (d+2) 2 ≤ midpointBudget (window (2*d+3) hL) (d+1) 2 A B ^ 2 ∧
      F [] [] =ᵐ[volume.restrict (ball (0 : Chart d) (L/2))] fun z => J (W (mode z)) := by
  intro mode J W bare source
  obtain ⟨square,cap,right⟩ := source
  obtain ⟨sym,act⟩ := E.m1_tower_field_actions μ hμ c R Z ζ (oG+ρ) δ
  have left : U [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] fun z => J (mode z) := by
    have eq := topZero_chart_jet_ball bare lr ls
    rw [E.twoHoleWeightW1Mul_one,show 2*(δ/2) = δ by ring] at eq
    exact eq
  have base : V [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)]
      fun z => W (W (J (mode z))) := right.mono fun z e => e.trans (act (mode z)).symm
  obtain ⟨F,kin,cost,hit⟩ := m1_tower_midpoint_window (p := d+1)
    (W.restrictScalars ℝ) sym hL (fun z => J (mode z)) bare.1 bare.2.1 square cap left base
  refine ⟨F,kin,cost,?_⟩
  exact hit.mono fun z e => e.trans
    (E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ (oG+ρ) δ .field (mode z))

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport AxisBootstrap M1Tight

/-- The two wide measurements need one more Cartesian order than the
retained square. Only the value on the common ball is identified. -/
def M1TowerWide {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b C : ℝ) (f : Chart d → H)
    (U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H) : Prop :=
  IsMixedSobolevJet (d+2) 2 U ∧ mixedJetNormSq U (d+2) 2 ≤ C^2 ∧
    U [] [] =ᵐ[volume.restrict (ball 0 b)] f

namespace GroundCell
attribute [local instance] physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)

/-- The wide observations carry their individual prices. The tight
representative comes from the retained pair, so its graph readout
can be reused even though the wide field extension was localized. -/
def M1TowerMeasurements (hn : 2 ≤ M.q*l^3) (μ : NeutralSmear) (c R : Phys)
    (Z ζ o δ b C A D : ℝ) (d : ℕ) (i : Fin (2*d+1)) : Prop :=
  let u := E.twoHoleLiftedMode hn c R Z ζ d i
  let F := E.twoHoleWeightW1Mul μ c R Z ζ o .field
  let V := E.twoHoleWeightW1Mul μ c R Z ζ o .countOne
  let J := E.twoHolePhysicalSmoothMask c R δ
  let P := E.twoHolePhysicalSmoothMask c R (2*δ)
  ∃ X U W T,
    TopZeroChartJet (d := d) (d+3) A b b (fun z => J (u z)) X ∧
    M1TowerWide (d := d) b C (fun z => J (F (u z))) U ∧
    M1TowerWide (d := d) b A (fun z => J (V (u z))) W ∧
    G1RetainedModeJet (d := d) b D (fun z => P (F (u z))) T ∧
    (fun z => P (U [] [] z)) =ᵐ[volume.restrict (ball (0 : Chart d) b)] T [] []

set_option maxHeartbeats 1500000 in
/-- Apply the square-field interpolation to the second witness of
g1_retained_field_pair. Only unit and count are read at oL. -/
theorem m1_tower_retained_mode (hn : 2 ≤ M.q*l^3) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ oL oG : ℝ)
    {δ b r s A D C : ℝ} (hδ : 0 < δ) (hb : 0 < b) (br : b ≤ r) (bs : b ≤ s)
    (d : ℕ) (i : Fin (2*d+1))
    (price : midpointBudget (window (2*d+3) hb) (d+1) 2 A D ≤ C) :
    let u := E.twoHoleLiftedMode hn c R Z ζ d i
    let F := E.twoHoleWeightW1Mul μ c R Z ζ (oG+ρ) .field
    let J := E.twoHolePhysicalSmoothMask c R δ
    let P := E.twoHolePhysicalSmoothMask c R (2*δ)
    (∀ w, ∃ U, TopZeroChartJet (d := d) (d+3) A r s (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*(δ/2))
        (E.twoHoleWeightW1Mul μ c R Z ζ (oL+ρ) w (u z))) U) →
    (∃ U V, G1RetainedModeJet (d := d) b D (fun z => J (F (u z))) U ∧
      G1RetainedModeJet (d := d) b D (fun z => J (F (F (u z)))) V ∧
      G1RetainedModeJet (d := d) b D (fun z => P (F (u z))) (fun a v z => P (U a v z))) →
    E.M1TowerMeasurements hn μ c R Z ζ (oG+ρ) δ (b/2) C A D d i := by
  intro u F J P lift pair
  obtain ⟨U,V,_,square,tight⟩ := pair
  obtain ⟨X,bare⟩ := lift .one
  obtain ⟨Y,count⟩ := lift .countOne
  obtain ⟨H,jet,cost,base⟩ := E.m1_tower_field_window hn μ hμ c R Z ζ oL oG δ
    hb br bs d i (U := X) (V := V) bare square
  have pc : 0 ≤ midpointBudget (window (2*d+3) hb) (d+1) 2 A D := Real.sqrt_nonneg _
  have half : b/2 ≤ b := half_le_self hb.le
  have sub : ball (0 : Chart d) (b/2) ⊆ ball 0 b := ball_subset_ball half
  have localT := ae_mono (Measure.restrict_mono_set volume sub) tight.2.2
  refine ⟨X,H,Y,(fun a v z => P (U a v z)),⟨bare.1,bare.2.1,bare.2.2.1,?_⟩,
    ⟨jet,cost.trans (pow_le_pow_left₀ pc price 2),base⟩,
    ⟨count.1.of_le (by omega) le_rfl,?_,?_⟩,⟨tight.1,tight.2.1,localT⟩,?_⟩
  · filter_upwards [bare.2.2.2] with z ez hx hy
    simpa only [J,E.twoHoleWeightW1Mul_one,ContinuousLinearMap.id_apply,
      show 2*(δ/2) = δ by ring] using
      ez (ball_subset_ball (half.trans br) hx) (ball_subset_ball (half.trans bs) hy)
  · exact (mixedJetNormSq_mono Y (by omega : d+2 ≤ d+3) (le_refl 2)).trans count.2.1
  · have h := topZero_chart_jet_ball count (half.trans br) (half.trans bs)
    rw [show 2*(δ/2) = δ by ring,E.m1_tower_count_radius μ c R Z ζ oL oG ρ] at h
    exact h
  · filter_upwards [base,localT] with z e f
    exact (congrArg P e).trans
      ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl (F (u z))).trans f.symm)

end GroundCell
end ThermalCrystals.Ground
