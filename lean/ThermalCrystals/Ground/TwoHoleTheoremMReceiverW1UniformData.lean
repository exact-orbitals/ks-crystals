import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRetained
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

noncomputable section
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport AxisBootstrap M1Tight

namespace GroundCell
attribute [local instance] physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- One bare lift, the selected wide weight, the full count companion
and the sharp readout on the same ball. -/
def M1WeightMeasurements (wt : TwoHoleWeightW1) (hn : 2 ≤ M.q*l^3) (μ : NeutralSmear) (c R : Phys)
    (Z ζ o δ b C A D : ℝ) (d : ℕ) (i : Fin (2*d+1)) : Prop :=
  let u := E.twoHoleLiftedMode hn c R Z ζ d i
  let F := E.twoHoleWeightW1Mul μ c R Z ζ o wt
  let V := E.twoHoleWeightW1Mul μ c R Z ζ o .countOne
  let J := E.twoHolePhysicalSmoothMask c R δ
  let P := E.twoHolePhysicalSmoothMask c R (2*δ)
  ∃ X U W T,
    TopZeroChartJet (d := d) (d+3) A b b (fun z => J (u z)) X ∧
    M1TowerWide (d := d) b C (fun z => J (F (u z))) U ∧
    M1TowerWide (d := d) b A (fun z => J (V (u z))) W ∧
    G1RetainedModeJet (d := d) b D (fun z => P (F (u z))) T ∧
    (fun z => P (U [] [] z)) =ᵐ[volume.restrict (ball (0 : Chart d) b)] T [] []

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The field keeps its retained midpoint price. All other observations
have zero field exponent, so the same half-scale lift supplies both
windows and can be read at oG without identifying oG with oL. -/
theorem m1_uniform_measurements (hn : 2 ≤ M.q*l^3) (μ : NeutralSmear)
    (c R : Phys) (Z ζ oL oG ρ : ℝ) {δ b r s A D C : ℝ} (hδ : 0 < δ)
    (hb : 0 < b) (br : b ≤ r) (bs : b ≤ s) (d : ℕ) (i : Fin (2*d+1))
    (wt : TwoHoleWeightW1) :
    let u := E.twoHoleLiftedMode hn c R Z ζ d i
    (∀ w, ∃ U, TopZeroChartJet (d := d) (d+3) A r s (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*(δ/2))
        (E.twoHoleWeightW1Mul μ c R Z ζ (oL+ρ) w (u z))) U) →
    E.M1TowerMeasurements hn μ c R Z ζ (oG+ρ) δ (b/2) C A D d i →
    E.M1WeightMeasurements wt hn μ c R Z ζ (oG+ρ) δ (b/2)
      (if wt = .field then C else A) A (if wt = .field then D else A) d i := by
  intro u lift data
  by_cases hw : wt = .field
  · rw [if_pos hw,if_pos hw,hw]
    exact data
  rw [if_neg hw,if_neg hw]
  have hp : wt.exponents.1 = 0 := by
    cases wt <;> first | rfl | exact (hw rfl).elim
  have same : E.twoHoleWeightW1Mul μ c R Z ζ (oL+ρ) wt =
      E.twoHoleWeightW1Mul μ c R Z ζ (oG+ρ) wt := by
    simp only [twoHoleWeightW1Mul,twoHoleWeightMul,hp,Real.rpow_zero]
  obtain ⟨X,_,V,_,bare,_,count,_,_⟩ := data
  obtain ⟨U,jet⟩ := lift wt
  have half := half_le_self hb.le
  have base := topZero_chart_jet_ball jet (half.trans br) (half.trans bs)
  rw [show 2*(δ/2) = δ by ring,same] at base
  let P := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
  have np : ‖P‖ ≤ 1 := by
    unfold P
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have lower : IsMixedSobolevJet (d+1) 2 U := jet.1.of_le (by omega) le_rfl
  have cost := (mixedJetNormSq_mono U (by omega : d+1 ≤ d+3) (le_refl 2)).trans jet.2.1
  refine ⟨X,U,V,(fun a v z => P (U a v z)),bare,⟨jet.1.of_le (by omega) le_rfl,?_,base⟩,
    count,⟨lower.map_clm P,?_,?_⟩,EventuallyEq.rfl⟩
  · exact (mixedJetNormSq_mono U (by omega : d+2 ≤ d+3) (le_refl 2)).trans jet.2.1
  · exact (mixedJetNormSq_map_clm_le lower P).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _)
        (pow_le_one₀ (norm_nonneg _) np)).trans cost)
  · filter_upwards [base] with z e
    exact (congrArg P e).trans (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl _)

end GroundCell
end ThermalCrystals.Ground
