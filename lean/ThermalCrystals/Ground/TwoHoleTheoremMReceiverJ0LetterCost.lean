import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Squared
import ThermalCrystals.Ground.LiftModeTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0GraphDrift

/-! # Critical singleton remainder from the projected bare kinetic jet -/

/-! # Supply the exact first-lift flux readout to the scalar receiver test -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace BoundedContinuousFunction ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem flux_unique (u v : Column n (energyGraph 3 (ContinuousLinearMap.id ℝ H))) :
    let L := energyValue (n := 3) (ContinuousLinearMap.id ℝ H)
    L.compLpL 2 volume u = L.compLpL 2 volume v → u = v := by
  intro L eq
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL u,L.coeFn_compLpL v] with x a b
  apply energyValue_injective (ContinuousLinearMap.id ℝ H) (fun _ _ h => h)
  exact a.symm.trans ((congrArg (fun f : Column n (Column 3 H) => f x) eq).trans b)

end ThermalCrystals.Ground.LiftRegularity
end

/-! # Supply the ordered forcing on the same padded kinetic graph -/

noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private price_value from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointPrice
open private tower_lower from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- The graph fibre carries the scalar product of the energy rows.
attribute [local instance] GraphTransport.graphInner

local notation "Z" => Space n × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- Price the padded y cutoff on the kinetic graph, once. -/
def m1TowerKineticCut (η : Cutoff 3) : ℝ :=
  ‖(η : Phys →ᵇ ℝ)‖ +
    ∑ j, (‖(cutDeriv j η : Phys →ᵇ ℝ)‖ + ‖(η : Phys →ᵇ ℝ)‖ * Real.sqrt 2)

private theorem tower_kinetic_cut (η : Cutoff 3) :
    ‖tagCutEnergyMap IdH (fun _ _ h => h) η‖ ≤ m1TowerKineticCut η := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold m1TowerKineticCut; positivity)
  intro w
  show ‖cutEnergy IdH η w‖ ≤ m1TowerKineticCut η * ‖w‖
  rw [m1TowerKineticCut,add_mul,Finset.sum_mul]
  apply (cutEnergy_norm IdH η w).trans
  refine add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ w.val) (norm_nonneg _))
    (Finset.sum_le_sum fun j _ => ?_)
  rw [add_mul,mul_assoc]
  have ev : ‖energyValue IdH w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using (energyValue IdH).le_of_opNorm_le price_value w
  exact add_le_add (mul_le_mul_of_nonneg_left ev (norm_nonneg _))
    (mul_le_mul_of_nonneg_left
      ((energyGradient IdH j).le_of_opNorm_le (energyGradient_norm_le IdH j) w) (norm_nonneg _))

/-- The value of a cut graph column is the cut of its value. -/
private theorem value_cut (η : Cutoff 3) (u : Column n (energyGraph 3 IdH)) :
    (energyValue (n := 3) IdH).compLpL 2 volume
        ((tagCutEnergyMap IdH (fun _ _ h => h) η).compLpL 2 volume u) =
      (tagCutMap η).compLpL 2 volume ((energyValue (n := 3) IdH).compLpL 2 volume u) := by
  apply Lp.ext
  filter_upwards [(energyValue (n := 3) IdH).coeFn_compLpL
      ((tagCutEnergyMap IdH (fun _ _ h => h) η).compLpL 2 volume u),
    (tagCutEnergyMap IdH (fun _ _ h => h) η).coeFn_compLpL u,
    (tagCutMap η).coeFn_compLpL ((energyValue (n := 3) IdH).compLpL 2 volume u),
    (energyValue (n := 3) IdH).coeFn_compLpL u] with x h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg (energyValue (n := 3) IdH) h₂).trans
    ((cutEnergy_value IdH η (u x)).trans
      ((congrArg (tagCutMap η) h₄).symm.trans h₃.symm)))

/-- The measured value determines the very W used in the signed equation.
There is no inverse estimate from the ambient value to the graph norm. -/
theorem m1_tower_kinetic_at_order (ξ : Cutoff n) (η : Cutoff 3) (t : Fin 3)
    {U : List (Fin n) → List (Fin 3) → Z → H} {A : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ A^2)
    (W : Column n (energyGraph 3 IdH))
    (val : (energyValue (n := 3) IdH).compLpL 2 volume W = m1_box ξ η (U [] [t])) :
    TopZeroHasRows p W (fun a => m1TowerKineticCut η * m1KineticCost ξ A a) := by
  refine (m1_kinetic_drift_input ξ t jet cap).elim fun u h => ?_
  let D : energyGraph 3 IdH →L[ℝ] energyGraph 3 IdH := tagCutEnergyMap IdH (fun _ _ h => h) η
  have hD : ‖D‖ ≤ m1TowerKineticCut η := tower_kinetic_cut η
  have cut : (tagCutMap (H := H) η).compLpL 2 volume
        ((energyValue (n := 3) IdH).compLpL 2 volume u) = m1_box ξ η (U [] [t]) :=
    (congrArg (⇑((tagCutMap (H := H) η).compLpL 2 (volume : Measure (Space n)))) h.2.1).trans
      (cutColumn_compLp (tagCutMap (H := H) η) ξ (topZeroSlices (U [] [t])))
  have same : W = D.compLpL 2 volume u :=
    flux_unique W (D.compLpL 2 volume u) (val.trans (cut.symm.trans (value_cut η u).symm))
  have rows := topZero_rows_fiber D hD h.1
  exact (congrArg (fun X : Column n (energyGraph 3 IdH) =>
    TopZeroHasRows p X (fun a => m1TowerKineticCut η * m1KineticCost ξ A a)) same).mpr rows

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private price_value price_y_error from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointPrice
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private cut_rows from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
open private tower_lower towerXCost from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource
open private letter_zero_slice from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetter

variable {d : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3
local notation "IdH" => ContinuousLinearMap.id ℝ H

-- The graph fibre carries the scalar product of the energy rows.
attribute [local instance] GraphTransport.graphInner

def m2ReceiverLetterCost (κ ζ C : ℝ) (χ ξ : Cutoff N) (ω η : Cutoff 3)
    (k : Fin 3) (A : ℝ) (a : List (Fin N)) : ℝ :=
  let p := d+2
  let B := fun w => m1TowerKineticCut η * m1KineticCost ξ A w
  let b := fun w => 1 * B w
  let T := topZeroWordSum p (fun w => ∑ t, m1DriftCost ζ t k * B w)
  let G := |C + ζ^2/2| * (topZeroCutCost χ a * topZeroWordSum p b) +
    m2ReceiverXCost χ η κ A a + topZeroCutCost χ a * T
  let E := ∑ t, (‖(cutDeriv t ω : Phys →ᵇ ℝ)‖ * Real.sqrt 2 +
    (1/2:ℝ) * ‖(cutDeriv t (cutDeriv t ω) : Phys →ᵇ ℝ)‖)
  ‖(ω : Phys →ᵇ ℝ)‖ * (G + ∑ i, towerXCost p χ b i a) +
    topZeroCutCost χ a * topZeroWordSum p (fun w => E * B w)

/-- Use the same graph as the singleton signed product. The radial
readout precedes ξ. The only X drift at critical order acts on [k],
and the measured physical source is kept outside this estimate. -/
theorem m2_receiver_letter_cost (hn : 2 < N) (κ ζ C : ℝ)
    (χ ξ : Cutoff N) (ω η : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1) (k : Fin 3)
    {U : List (Fin N) → List (Fin 3) → Space N × Phys → H} {A : ℝ}
    (jet : IsMixedSobolevJet (d+3) 2 U) (cap : mixedJetNormSq U (d+3) 2 ≤ A^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space N × Phys)),
      U [] [] z = t (‖z.1‖,z.2))
    (W : Fin 3 → Column N (energyGraph 3 IdH)) (DX : Fin N → Column N (Column 3 H))
    (read : ∀ t, (energyValue (n := 3) IdH).compLpL 2 volume (W t) = m1_box ξ η (U [] [t]))
    (weak : HasHilbertWeakGradientN ((energyValue (n := 3) IdH).compLpL 2 volume (W k))
      (fun i => DX i)) :
    TopZeroHasRows (d+2) (m1AdjointRhs hn κ ζ C χ ω k (fun _ => 0) W DX)
      (m2ReceiverLetterCost κ ζ C χ ξ ω η k A) := by
  let p := d+2
  let EV : energyGraph 3 IdH →L[ℝ] Column 3 H := energyValue (n := 3) IdH
  have hEV : ‖EV‖ ≤ 1 := price_value
  let v : Column N (Column 3 H) := EV.compLpL 2 volume (W k)
  let B := fun (_ : Fin 3) w => m1TowerKineticCut η * m1KineticCost ξ A w
  let b := fun w => 1 * B k w
  have full (t) : TopZeroHasRows (p+1) (W t) (B t) :=
    m1_tower_kinetic_at_order (n := N) (p := p+1) (H := H) (U := U) (A := A) ξ η t jet cap (W t) (read t)
  have hw (t) : TopZeroHasRows p (W t) (B t) := tower_lower (full t)
  have hv := topZero_rows_fiber EV hEV (full k)
  let X := ∑ i, x_component hn κ i (DX i)
  let S (t : Fin 3) : energyGraph 3 IdH →L[ℝ] Column 3 H := m1DriftStep IdH ζ t k
  let T := ∑ t, (S t).compLpL 2 volume (W t)
  let L := fun i => cutColumn (cutDeriv i χ) (DX i) +
    (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v
  let G := topZeroSlices (fun _ : Space N × Phys => (0 : H)) +
    (κ^2/2 + (C + ζ^2/2)) • v - X - T
  have shift := topZero_rows_smul (C + ζ^2/2) (m1_tower_cut χ (tower_lower hv))
  let Id₃ := ContinuousLinearMap.id ℝ (Column 3 H)
  have ni : ‖Id₃‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hit : cutColumn χ v = Id₃.compLpL 2 volume (m1_box χ η (U [] [k])) := by
    have id : Id₃.compLpL 2 volume (m1_box χ η (U [] [k])) = m1_box χ η (U [] [k]) :=
      Lp.ext (Id₃.coeFn_compLpL _)
    refine (congrArg (fun t : Column N (Column 3 H) => cutColumn χ t) (read k)).trans
      (Eq.trans ?_ id.symm)
    let u := (tagCutMap (H := H) η).compLpL 2 volume (topZeroSlices (U [] [k]))
    change cutColumn χ (cutColumn ξ u) = cutColumn χ u
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (cutColumn ξ u),cutColumn_ae ξ u,cutColumn_ae χ u] with x a e c
    rw [a,e,c]
    by_cases h : x ∈ tsupport (⇑χ)
    · exact congrArg (fun t : Column 3 H => χ x • t)
        ((congrArg (fun r : ℝ => r • u x) (flat x h)).trans (one_smul ℝ (u x)))
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport h
      exact (congrArg (fun r : ℝ => r • (ξ x • u x)) hz).trans ((zero_smul ℝ _).trans
        ((zero_smul ℝ (u x)).symm.trans (congrArg (fun r : ℝ => r • u x) hz.symm)))
  have drift := m2_receiver_box_drift (d := d) (H := H) (X := U) (C := A) hn κ χ η jet cap rad [k]
    (by simp) Id₃ ni v DX weak hit
  have ht := topZero_rows_sum (fun t => (S t).compLpL 2 volume (W t))
    (fun t w => m1DriftCost ζ t k * B t w)
    (fun t => topZero_rows_fiber (S t) (m1_drift_cost IdH ζ t k) (hw t))
  have zero : topZeroSlices (fun _ : Space N × Phys => (0 : H)) =
      (0 : Column N (Column 3 H)) := letter_zero_slice
  have sum : G = (C + ζ^2/2) • v + ((κ^2/2) • v - X) - T :=
    (congrArg (fun t : Column N (Column 3 H) => t + (κ^2/2 + (C + ζ^2/2)) • v - X - T) zero).trans
      (by module)
  have split : cutColumn χ G =
      (C + ζ^2/2) • cutColumn χ v + cutColumn χ ((κ^2/2) • v - X) - cutColumn χ T :=
    (congrArg (fun t : Column N (Column 3 H) => cutColumn χ t) sum).trans
      (by simp only [← tagCutMap_apply,map_add,map_sub,map_smul])
  have hx := topZero_rows_sum L (towerXCost p χ b) (fun i =>
    topZero_rows_add (m1_tower_cut (cutDeriv i χ) (m1_tower_gradient DX hv weak i))
      (topZero_rows_smul (1/2) (m1_tower_cut (cutDeriv i (cutDeriv i χ)) (tower_lower hv))))
  let Er : energyGraph 3 IdH →L[ℝ] Column 3 H := topZeroChartErrorMap IdH ω
  have hy := m1_tower_cut χ (topZero_rows_fiber Er (price_y_error ω) (hw k))
  have rows := topZero_rows_sub (cut_rows ω (topZero_rows_sub
    (topZero_rows_sub (topZero_rows_add shift drift) (m1_tower_cut χ ht)) hx)) hy
  have eq : m1AdjointRhs hn κ ζ C χ ω k (fun _ => 0) W DX =
      (tagCutMap (H := H) ω).compLpL 2 volume
          ((C + ζ^2/2) • cutColumn χ v + cutColumn χ ((κ^2/2) • v - X) - cutColumn χ T -
            ∑ i, L i) -
        cutColumn χ (Er.compLpL 2 volume (W k)) :=
    congrArg (fun t : Column N (Column 3 H) =>
      (tagCutMap (H := H) ω).compLpL 2 volume (t - ∑ i, L i) -
        cutColumn χ (Er.compLpL 2 volume (W k))) split
  exact Eq.mpr (congrArg (fun t : Column N (Column 3 H) =>
    TopZeroHasRows (d+2) t (m2ReceiverLetterCost κ ζ C χ ξ ω η k A)) eq) rows

end ThermalCrystals.Ground.LiftRegularity
