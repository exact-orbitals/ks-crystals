import ThermalCrystals.Ground.SmearUniformLocal3
import ThermalCrystals.Ground.PhysicalGroundRootIMSBudget
import ThermalCrystals.Ground.PhysicalConormalTwoColumnBudget
import ThermalCrystals.Ground.TwoHoleLiftStatements

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine Transport

theorem smear_moving_mass (Λ : Lattice) : SmearMovingMass Λ := by
  intro M c R σ a hσ ha C
  obtain ⟨A,hA,L,lad⟩ := exists_fieldTagLadder Λ 1 (half_pos ha) (half_lt_self ha)
  obtain ⟨P,hP,late⟩ := uniform_ground_twoColumn_primary_jets M ha ha (dist_nonneg (x:=R) (y:=c))
  obtain ⟨L',mass⟩ := eventually_atTop.1 late
  obtain ⟨G,hG,der⟩ := twoHoleSmoothFirstDerivatives_bound
  let B := G * ‖toCoordCLM Λ‖^2 / σ^2
  let T := max (1/2:ℝ) ((4*(M.q:ℝ))^2+C)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left ..)
  refine ⟨T*(1+A+B)*P,by positivity,max L L',?_⟩
  intro l large hl E hn green hN S X Y J F
  obtain ⟨p⟩ := lad l ((le_max_left ..).trans large) hl c R
  let i : Fin 1 := 0
  let cut := p.cut i.castSucc
  let m := fun z : Phys × Phys => cut.χ z.1 * cut.η z.2
  refine ⟨m,?_,?_,?_⟩
  · intro z hz
    have both := max_le_iff.mp (show max ‖z.1‖ ‖z.2‖ ≤ a/2 from hz)
    have x := (p.core i.castSucc).1 (show z.1+c ∈ closedBall c (a/2) by
      rw [mem_closedBall_iff_norm,add_sub_cancel_right]; exact both.1)
    have y := (p.core i.castSucc).2 (show z.2+R ∈ closedBall R (a/2) by
      rw [mem_closedBall_iff_norm,add_sub_cancel_right]; exact both.2)
    change cut.χ (z.1+c)*cut.η (z.2+R) = 1
    exact (congrArg₂ (· * ·) x y).trans (one_mul _)
  · intro z hz
    have ne : cut.χ (z.1+c) ≠ 0 ∧ cut.η (z.2+R) ≠ 0 := mul_ne_zero_iff.mp hz
    have x := (p.support i.castSucc).1 (subset_tsupport _ ne.1)
    have y := (p.support i.castSucc).2 (subset_tsupport _ ne.2)
    rw [mem_closedBall_iff_norm,add_sub_cancel_right] at x y
    exact max_le x y
  intro q
  let n := M.q*l^3-2
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let g := twoHoleSmoothRep n X Y (σ/(l:ℝ))
  let d := twoHoleSmoothFirstDerivatives S n X Y (σ/(l:ℝ))
  have sym := twoHoleSmoothRep_perm n X Y (σ/(l:ℝ))
  have nn := twoHoleSiteCharge_nonneg M l hl X
  have np := twoHoleSiteCharge_nonneg M l hl Y
  have near := p.green i.castSucc
  refine ⟨(E.twoColumn_shifted_gate_energy hn green c R Z ζ nn np g d sym cut near.1 near.2 C).1,?_⟩
  have lp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have jet (w : SectorConfig n) : (∑ j, ∑ k, (d.d j k w)^2) ≤ B := by
    have de := der Λ l hl n X Y (σ/(l:ℝ)) (by positivity) w
    rw [mul_div_cancel₀ _ lp.ne'] at de
    exact de
  have gate (w : SectorConfig n) : |g w| ≤ 1 :=
    abs_twoHoleSmooth_le X Y (σ/(l:ℝ)) n (0,0,0,w)
  have root := E.root_shifted_energy_le_wide_mass hn green c R Z ζ C nn np g d sym hA hB p i gate jet
  have cmp : (∫ z, q z) ≤ E.fieldChartShiftedEnergy hn green c R Z ζ C cut g :=
    le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  let I := ContinuousLinearMap.id ℂ (ColumnSpace' S n)
  let v := E.fieldChartValue hn (p.cut i.succ) I E.cell.ψ
  have win := E.fieldChartValue_le_radial hn (p.cut i.succ) c R a a (p.support i.succ) (p.range i.succ) I
  have cost : ‖v‖^2 ≤ P := (ENNReal.ofReal_le_ofReal_iff hP).mp (win.trans
    (mass l ((le_max_right ..).trans large) hl E hn c R le_rfl).1)
  have charges : 2*(Z+ζ) ≤ 4*(M.q:ℝ) := by
    linarith only [twoHoleSiteCharge_le_q M l hl X,twoHoleSiteCharge_le_q M l hl Y]
  have cst : max (1/2:ℝ) ((2*(Z+ζ))^2+C) ≤ T :=
    max_le_max_left _ (add_le_add (pow_le_pow_left₀ (mul_nonneg (by norm_num) (add_nonneg nn np)) charges 2) le_rfl)
  exact (cmp.trans root).trans (mul_le_mul (mul_le_mul_of_nonneg_right cst
    (by positivity : 0 ≤ 1+A+B)) cost (sq_nonneg _) (mul_nonneg hT (by positivity)))

end ThermalCrystals.Ground.GroundCell
