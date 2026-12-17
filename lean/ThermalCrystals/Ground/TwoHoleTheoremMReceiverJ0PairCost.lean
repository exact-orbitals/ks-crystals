import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0GraphDrift

/-! # Paired ordinary remainder at critical X order -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open ContinuousLinearMap
open private tower_mask_drift from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
open private tower_lower towerXCost from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource

variable {d : ℕ} {E H : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3
local notation "Z" => Space N × Phys

def m2ReceiverPairCost (χ ξ : Cutoff N) (ω : Cutoff 3) (j k : Fin 3)
    (κ ζ c C : ℝ) (a : List (Fin N)) : ℝ :=
  let p := d+2
  let b := topZeroBoxCost ξ ω |C|
  let e := fun t => ‖(cutDeriv j ω : Phys →ᵇ ℝ)‖ * m1TowerDrift ξ ζ C k t
  m2ReceiverXCost χ ω κ C a + |c| * (topZeroCutCost χ a * topZeroWordSum p b) +
    topZeroCutCost χ a * topZeroWordSum p e + ∑ i, towerXCost p χ b i a

/-- The measured [j,k] value is the twice-differentiated bare jet
behind the sharp gate. Its uncut even extension pays the critical
coefficient and the padded chart pays all cutoff terms. -/
theorem m2_receiver_pair_kinetic (hn : 2 < N)
    (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E) (P : Column 3 H →L[ℝ] Column 3 H)
    (cmp : J.comp A = P.comp J) (w : energyGraph N J) (κ ζ c : ℝ)
    (χ ξ : Cutoff N) (ω : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    (j k : Fin 3) {T : List (Fin N) → List (Fin 3) → Z → H} {C : ℝ}
    (jet : IsMixedSobolevJet (d+3) 2 T) (cap : mixedJetNormSq T (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure Z), T [] [] z = t (‖z.1‖,z.2))
    (rp : P.compLpL 2 volume (energyValue J w) = m1_box ξ ω (T [] [j,k]))
    {G : Column N (Column 3 H)} (hg : TopZeroHasRows (d+2) G
      (fun t => ‖(cutDeriv j ω : Phys →ᵇ ℝ)‖ * m1TowerDrift ξ ζ C k t)) :
    TopZeroHasRows (d+2) (cutColumn χ (m1ModeOrdinary J P w κ c + G) -
      P.compLpL 2 volume (chartError J χ w)) (m2ReceiverPairCost χ ξ ω j k κ ζ c C) := by
  let p := d+2
  let b := topZeroBoxCost ξ ω |C|
  let z := transverseMask J A P cmp w
  let v := energyValue J z
  let DX := fun i => energyGradient J i z
  have hv : TopZeroHasRows (p+1) v b := by
    unfold v z
    rw [transverseMask_value,rp]
    exact topZero_mixed_rows_budget ξ ω jet [j,k] (by simp) (abs_nonneg C)
      (by rw [sq_abs]; exact cap)
  have weak : HasHilbertWeakGradientN v (fun i => DX i) := energyValue_gradient J z
  let X := (κ^2/2) • v - ∑ i, x_component hn κ i (DX i)
  have force : P.compLpL 2 volume (originalDriftForcing J κ (fun _ => 0) w) = X := by
    rw [← tower_mask_drift hn J A P cmp κ w,← m1_x_force_eq J hn]
    simp only [m1XForce,add_apply,smul_apply,sum_apply,comp_apply,neg_one_smul,X,DX,v,z]
    abel
  have split : cutColumn χ (m1ModeOrdinary J P w κ c + G) =
      cutColumn χ X + c • cutColumn χ v + cutColumn χ G := by
    have read : P.compLpL 2 volume (energyValue J w) = v := (transverseMask_value J A P cmp w).symm
    have ord : m1ModeOrdinary J P w κ c = X + c • v :=
      congrArg₂ (fun a b : Column N (Column 3 H) => a + c • b) force read
    have lin : cutColumn χ (X + c • v + G) = cutColumn χ X + c • cutColumn χ v + cutColumn χ G := by
      simp only [← tagCutMap_apply,map_add,map_smul]
    exact (congrArg (fun a : Column N (Column 3 H) => cutColumn χ (a + G)) ord).trans lin
  let Id₃ := ContinuousLinearMap.id ℝ (Column 3 H)
  have ni : ‖Id₃‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hit : cutColumn χ v = Id₃.compLpL 2 volume (m1_box χ ω (T [] [j,k])) := by
    have id : Id₃.compLpL 2 volume (m1_box χ ω (T [] [j,k])) = m1_box χ ω (T [] [j,k]) :=
      Lp.ext (Id₃.coeFn_compLpL _)
    have val : v = m1_box ξ ω (T [] [j,k]) := (transverseMask_value J A P cmp w).trans rp
    refine (congrArg (fun t : Column N (Column 3 H) => cutColumn χ t) val).trans (Eq.trans ?_ id.symm)
    let u := (tagCutMap ω).compLpL 2 volume (topZeroSlices (T [] [j,k]))
    change cutColumn χ (cutColumn ξ u) = cutColumn χ u
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (cutColumn ξ u),cutColumn_ae ξ u,cutColumn_ae χ u] with x a e c'
    rw [a,e,c']
    by_cases h : x ∈ tsupport (⇑χ)
    · exact congrArg (fun t : Column 3 H => χ x • t)
        ((congrArg (fun r : ℝ => r • u x) (flat x h)).trans (one_smul ℝ (u x)))
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport h
      exact (congrArg (fun r : ℝ => r • (ξ x • u x)) hz).trans ((zero_smul ℝ _).trans
        ((zero_smul ℝ (u x)).symm.trans (congrArg (fun r : ℝ => r • u x) hz.symm)))
  have hx := m2_receiver_box_drift (d := d) (H := H) (X := T) (C := C) hn κ χ ω jet cap rad [j,k]
    (by simp) Id₃ ni v DX weak hit
  have hm := topZero_rows_smul c (m1_tower_cut χ (tower_lower hv))
  have err : TopZeroHasRows p (chartError J χ z) (fun a => ∑ i, towerXCost p χ b i a) :=
    topZero_rows_sum (fun i => cutColumn (cutDeriv i χ) (DX i) +
      (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v) (towerXCost p χ b)
      (fun i => topZero_rows_add
        (m1_tower_cut (cutDeriv i χ) (m1_tower_gradient DX hv weak i))
        (topZero_rows_smul (1/2) (m1_tower_cut (cutDeriv i (cutDeriv i χ)) (tower_lower hv))))
  have rows := topZero_rows_sub (topZero_rows_add (topZero_rows_add hx hm) (m1_tower_cut χ hg)) err
  have eq : cutColumn χ (m1ModeOrdinary J P w κ c + G) - P.compLpL 2 volume (chartError J χ w) =
      cutColumn χ X + c • cutColumn χ v + cutColumn χ G - chartError J χ z :=
    congrArg₂ (fun a b : Column N (Column 3 H) => a - b) split (chartError_masked J A P cmp χ w)
  exact Eq.mpr (congrArg (fun t : Column N (Column 3 H) =>
    TopZeroHasRows (d+2) t (m2ReceiverPairCost χ ξ ω j k κ ζ c C)) eq) rows

end ThermalCrystals.Ground.LiftRegularity
