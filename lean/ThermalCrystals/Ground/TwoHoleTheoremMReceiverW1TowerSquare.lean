import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMidpoint
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TheoremJTestedScalar

/-! # Same-chart field interpolation at a fixed G1 observation -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped BoundedContinuousFunction Distributions
namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity ShellRates
open private alongX alongY from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightForm
open private budget_bound from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRows
open private window_sub from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
open private liftedDrift_norm_toLp_sq from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator

variable {n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H

private theorem midpoint_cut (χ : Test n) {O : Set Z} (sub : tsupport (⇑χ) ⊆ O)
    {U : Sheet} {C : ℝ} (kin : IsMixedSobolevJet p q U) (cap : mixedJetNormSq U p q ≤ C^2) :
    let F := joint |C| χ (U [] [])
    IsMixedSobolevJet p q F ∧ mixedJetNormSq F p q ≤ budget |C| χ p q ∧
      F [] [] =ᵐ[volume] (fun z => χ z • U [] [] z) := by
  intro F
  refine localize (p := p) (q := q) (C := |C|) χ sub U ?_
    (fun w hw i => alongX (kin.weakX w [] hw (by simp)) i)
    (fun w v hw hv i => alongY (kin.weakY w v hw hv) i)
  intro w v hw hv
  have m := kin.memLp w v hw hv
  have h : ‖m.toLp (U w v)‖ ≤ |C| := by
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [liftedDrift_norm_toLp_sq,sq_abs]
    exact (mixedJetWord_normSq_le U w v hw hv).trans cap
  exact ⟨m,by rwa [Lp.norm_toLp] at h⟩

private theorem midpoint_price {C : ℝ} (hc : 0 ≤ C) (l : List Z) (χ : Test n) :
    ‖(χ : Z →ᵇ ℝ)‖ * C ≤ price C l χ := by
  induction l generalizing χ with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [price]
    exact (ih χ).trans (le_add_of_nonneg_left
      ((mul_nonneg (norm_nonneg _) hc).trans (ih (diff a χ))))

/-- This cap is fixed by the two endpoint prices and the spatial
window. It is independent of the field and the cell. -/
def midpointBudget (χ : Test n) (p q : ℕ) (A B : ℝ) : ℝ :=
  let C := Real.sqrt (Real.sqrt (budget |B| χ p q) * Real.sqrt (budget |A| χ (p+2) q))
  Real.sqrt (budget C χ (p+1) q)

set_option maxHeartbeats 1250000 in
/-- Use the *same* spatial window on both observations, before testing
the outer X letter. The two extension jets may disagree off the chart.
Only one spatial cutoff occurs in the output. -/
theorem m1_tower_midpoint_chart (M : H →L[ℝ] H) (sym : M.toLinearMap.IsSymmetric)
    (χ : Test n) (one : χ 0 = 1) {O : Set Z} (ho : MeasurableSet O)
    (sub : tsupport (⇑χ) ⊆ O) {U V : Sheet} {A B : ℝ}
    (bare : IsMixedSobolevJet (p+2) q U) (cu : mixedJetNormSq U (p+2) q ≤ A^2)
    (square : IsMixedSobolevJet p q V) (cv : mixedJetNormSq V p q ≤ B^2)
    (base : (fun z => M (M (U [] [] z))) =ᵐ[volume.restrict O] V [] []) :
    let F := fun w v z => M (joint |A| χ (U [] []) w v z)
    IsMixedSobolevJet (p+1) q F ∧ mixedJetNormSq F (p+1) q ≤ midpointBudget χ p q A B ^ 2 ∧
      F [] [] =ᵐ[volume] (fun z => χ z • M (U [] [] z)) := by
  intro F
  let L := joint |A| χ (U [] [])
  let R := joint |B| χ (V [] [])
  obtain ⟨jl,cl,el⟩ := midpoint_cut χ sub bare cu
  obtain ⟨jr,cr,er⟩ := midpoint_cut χ sub square cv
  have eq : (fun z => M (M (L [] [] z))) =ᵐ[volume] R [] [] := by
    filter_upwards [el,er,(ae_restrict_iff' ho).mp base] with z e f g
    change M (M (L [] [] z)) = R [] [] z
    change L [] [] z = χ z • U [] [] z at e
    change R [] [] z = χ z • V [] [] z at f
    rw [e,f,map_smul,map_smul]
    by_cases h : z ∈ tsupport (⇑χ)
    · exact congrArg (fun x => χ z • x) (g (sub h))
    · rw [image_eq_zero_of_notMem_tsupport h,zero_smul,zero_smul]
  refine ⟨(jl.map_clm M).of_le (by omega) le_rfl,?_,?_⟩
  · let D := Real.sqrt (budget |B| χ p q) * Real.sqrt (budget |A| χ (p+2) q)
    have pos : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have unit : 1 ≤ ‖(χ : Z →ᵇ ℝ)‖ := by
      have e : ‖χ 0‖ ≤ ‖(χ : Z →ᵇ ℝ)‖ := (χ : Z →ᵇ ℝ).norm_coe_le_norm 0
      rwa [one,norm_one] at e
    have cap : budget (Real.sqrt D) χ (p+1) q ≤ midpointBudget χ p q A B ^ 2 := by
      dsimp only [midpointBudget]
      rw [Real.sq_sqrt']
      exact le_max_left _ _
    refine le_trans (budget_bound F (Real.sqrt D) χ ?_) cap
    intro w v hw hv
    have h : Real.sqrt D ≤ price (Real.sqrt D) (dirs w v) χ :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) unit).trans
        (midpoint_price (Real.sqrt_nonneg _) _ χ)
    have bound := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt pos] at bound
    exact (m1_tower_midpoint_word M sym jl cl jr cr eq w v hw hv).trans bound
  · filter_upwards [el] with z e
    change M (L [] [] z) = χ z • M (U [] [] z)
    change L [] [] z = χ z • U [] [] z at e
    rw [e,map_smul]

set_option maxHeartbeats 900000 in
/-- A unit first lift at width δ and the twice-weighted degree band at
the same width suffice for the wide observation, including two receiver
letters. No equality of the two initial observation radii is needed. -/
theorem m1_tower_midpoint_window (M : H →L[ℝ] H) (sym : M.toLinearMap.IsSymmetric)
    {r : ℝ} (hr : 0 < r) (u : Z → H) {U V : Sheet} {A B : ℝ}
    (bare : IsMixedSobolevJet (p+2) 2 U) (cu : mixedJetNormSq U (p+2) 2 ≤ A^2)
    (square : IsMixedSobolevJet p 2 V) (cv : mixedJetNormSq V p 2 ≤ B^2)
    (left : U [] [] =ᵐ[volume.restrict (ball (0 : Z) r)] u)
    (right : V [] [] =ᵐ[volume.restrict (ball (0 : Z) r)] fun z => M (M (u z))) :
    ∃ F : Sheet, IsMixedSobolevJet (p+1) 2 F ∧
      mixedJetNormSq F (p+1) 2 ≤ midpointBudget (window n hr) p 2 A B ^ 2 ∧
      F [] [] =ᵐ[volume.restrict (ball (0 : Z) (r/2))] fun z => M (u z) := by
  let χ := window n hr
  have flat (z : Z) (hz : z ∈ ball (0 : Z) (r/2)) : χ z = 1 := by
    have a : 0 < r/2 := by positivity
    have b : r/2 < 3*r/4 := by linarith
    have h := mem_ball_zero_iff.mp hz
    change radialCutoff a b z.1 * radialCutoff a b z.2 = 1
    rw [radialCutoff_eq_one a b ((norm_fst_le z).trans h.le),
      radialCutoff_eq_one a b ((norm_snd_le z).trans h.le),one_mul]
  have leftMap : (fun z => M (M (U [] [] z))) =ᵐ[volume.restrict (ball (0 : Z) r)]
      (fun z => M (M (u z))) := left.mono fun _ e => congrArg (fun x => M (M x)) e
  have eq : (fun z => M (M (U [] [] z))) =ᵐ[volume.restrict (ball (0 : Z) r)] V [] [] :=
    leftMap.trans right.symm
  obtain ⟨kin,cap,base⟩ := m1_tower_midpoint_chart M sym χ (flat 0 (mem_ball_self (by positivity)))
    measurableSet_ball (window_sub hr) bare cu square cv eq
  refine ⟨_,kin,cap,(ae_restrict_iff' measurableSet_ball).mpr ?_⟩
  filter_upwards [base,(ae_restrict_iff' measurableSet_ball).mp left] with z e h hz
  have agree : U [] [] z = u z := h (ball_subset_ball (by linarith : r/2 ≤ r) hz)
  exact e.trans (show χ z • M (U [] [] z) = M (u z) by rw [flat z hz,one_smul,agree])

end ThermalCrystals.Ground.M1Tight
