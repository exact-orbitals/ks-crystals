import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Gate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRetained

/-! # The ordered source and both kinetic observations on the old support -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H" => ColumnSpace' S n

open private tower_box_congr from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMatch

/-- Convert the actual unit G1 readout to G2 without differentiating
the narrower source again. The extra X row comes from G2 itself. -/
theorem m2_receiver_source
    (hn : 2 ≤ M.q*l^3) (g : GreenLocalRepresentative S E.cell.green)
    (μ : NeutralSmear) (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ) (i : Fin (2*d+1)) (χ : Cutoff (2*d+3)) (ω : Cutoff 3)
    {L r s r' s' C D : ℝ} (lr : L ≤ r) (ls : L ≤ s) (lr' : L ≤ r') (ls' : L ≤ s')
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Chart d) L)
    {Y Z₀ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H}
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    let src := E.twoHoleLiftedSource hn g c R Z ζ (δ/2) d i
    let K := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    let P := K.compLpL 2 (volume : Measure Phys)
    TopZeroChartJet (d := d) (d+1) C r s (fun z => E.twoHoleDepthSmoothMask c R δ 2
      (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z))) Y →
    TopZeroChartJet (d := d) (d+2) D r' s' (fun z => E.twoHoleDepthSmoothMask c R δ 0 (src z)) Z₀ →
    P.compLpL 2 volume (m1_box χ ω (Y [] v)) = m1_box χ ω (Z₀ [] v) ∧
    TopZeroHasRows (d+2) (m1_box χ ω (Z₀ [] v)) (topZeroBoxCost χ ω |D|) := by
  intro src K P wide tight
  refine ⟨m2_receiver_box χ ω isOpen_ball sub K wide.1 tight.1 ?_ v hv,
    topZero_mixed_rows_budget χ ω tight.1 v hv (abs_nonneg D) (by rw [sq_abs]; exact tight.2.1)⟩
  filter_upwards [topZero_chart_jet_ball wide lr ls,topZero_chart_jet_ball tight lr' ls'] with z a b
  change Y [] [] z = E.twoHoleDepthSmoothMask c R δ 2
    (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z)) at a
  change Z₀ [] [] z = E.twoHoleDepthSmoothMask c R δ 0 (src z) at b
  rw [E.twoHoleWeightW1Mul_one,ContinuousLinearMap.id_apply,twoHoleDepthSmoothMask,
    show 8*δ/(2:ℝ)^2 = 2*δ by ring] at a
  rw [twoHoleDepthSmoothMask,pow_zero,div_one] at b
  exact (congrArg K a).trans
    ((E.twoHolePhysicalSmoothMask_comp_of_two_le c R (by positivity : 0 < 2*δ)
      (by linarith : 2*(2*δ) ≤ 8*δ) (src z)).trans b.symm)

/-- Read any inner observation which absorbs Jδ. Only the bare kinetic
jet needs order d+3. At [j,k] the seed has its extra Jδ on the left. -/
theorem m2_receiver_observation
    (μ : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (d : ℕ)
    (χ : Cutoff (2*d+3)) (ω : Cutoff 3) {b A C : ℝ}
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Chart d) b)
    (f : Chart d → H) {U X : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H}
    (v : List (Fin 3)) (hv : v.length ≤ 2) (u : Column (2*d+3) (Column 3 H))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (N : Column 3 H →L[ℝ] V) {M₀ : ℝ} (nm : ‖N‖ ≤ M₀) :
    let Jδ := E.twoHolePhysicalSmoothMask c R δ
    let L := Jδ.restrictScalars ℝ
    let W := E.twoHoleWeightW1Mul μ c R Z ζ o .one
    let D := L.compLpL 2 (volume : Measure Phys)
    N.comp D = N →
    TopZeroChartJet (d := d) (d+3) A b b (fun z => Jδ (f z)) X →
    M1TowerWide (d := d) b C (fun z => Jδ (W (f z))) U →
    (((Jδ.comp W).restrictScalars ℝ).compLpL 2 (volume : Measure Phys)).compLpL 2 volume u =
      m1_box χ ω (m1TowerSeedSheet L U [] v) →
    N.compLpL 2 volume u = N.compLpL 2 volume (m1_box χ ω (X [] v)) ∧
    TopZeroHasRows (d+3) (N.compLpL 2 volume u) (fun w => M₀ * topZeroBoxCost χ ω |A| w) := by
  intro Jδ L W D absorb bare wide read
  have unit : W = ContinuousLinearMap.id ℂ H := E.twoHoleWeightW1Mul_one μ c R Z ζ o
  have read' : D.compLpL 2 volume u = m1_box χ ω (m1TowerSeedSheet L U [] v) :=
    (congrArg (fun T : H →L[ℂ] H => (((Jδ.comp T).restrictScalars ℝ).compLpL 2
      (volume : Measure Phys)).compLpL 2 volume u) unit).symm.trans read
  have base : U [] [] =ᵐ[volume.restrict (ball (0 : Chart d) b)] X [] [] := by
    filter_upwards [wide.2.2,topZero_chart_jet_ball bare le_rfl le_rfl] with z a e
    exact (a.trans (congrArg (fun T : H →L[ℂ] H => Jδ (T (f z))) unit)).trans e.symm
  have hit := tower_box_congr χ ω isOpen_ball sub (wide.1.memLp [] v (by simp) hv)
    (bare.1.memLp [] v (by simp) hv)
    (topZero_chart_words wide.1 bare.1 isOpen_ball base [] v (by simp) (by simp) hv hv)
  have pass (y : Column (2*d+3) (Column 3 H)) :
      N.compLpL 2 volume (D.compLpL 2 volume y) = N.compLpL 2 volume y :=
    (fiber_comp D N y).trans
      (congrArg (fun T : Column 3 H →L[ℝ] V => T.compLpL 2 volume y) absorb)
  have sheet : N.compLpL 2 volume (m1_box χ ω (m1TowerSeedSheet L U [] v)) =
      N.compLpL 2 volume (m1_box χ ω (U [] v)) := by
    by_cases pair : v.length = 2
    · have inner : D.compLpL 2 volume (m1_box χ ω (U [] v)) =
          m1_box χ ω (fun z => L (U [] v z)) :=
        m2_receiver_box χ ω isOpen_ball sub L wide.1 (wide.1.map_clm L) EventuallyEq.rfl v hv
      have e : m1TowerSeedSheet L U [] v = fun z => L (U [] v z) := funext fun z => if_pos pair
      exact (congrArg (fun s => N.compLpL 2 volume (m1_box χ ω s)) e).trans
        ((congrArg (fun y : Column (2*d+3) (Column 3 H) => N.compLpL 2 volume y) inner.symm).trans
          (pass _))
    · have e : m1TowerSeedSheet L U [] v = U [] v := funext fun z => if_neg pair
      exact congrArg (fun s => N.compLpL 2 volume (m1_box χ ω s)) e
  have eq : N.compLpL 2 volume u = N.compLpL 2 volume (m1_box χ ω (X [] v)) :=
    (pass u).symm.trans
      ((congrArg (fun y : Column (2*d+3) (Column 3 H) => N.compLpL 2 volume y) read').trans
        (sheet.trans (congrArg (fun y : Column (2*d+3) (Column 3 H) => N.compLpL 2 volume y) hit)))
  have rows := topZero_rows_fiber N nm (topZero_mixed_rows_budget χ ω bare.1 v hv
    (abs_nonneg A) (by rw [sq_abs]; exact bare.2.1))
  exact ⟨eq,(congrArg (fun y => TopZeroHasRows (d+3) y
    (fun w => M₀ * topZeroBoxCost χ ω |A| w)) eq).mpr rows⟩

end ThermalCrystals.Ground.GroundCell
