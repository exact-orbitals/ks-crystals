import ThermalCrystals.Ground.TwoHoleTheoremMFinalChart
import ThermalCrystals.Ground.TwoHoleTheoremMFinalForcing
import ThermalCrystals.Ground.TwoHoleTheoremMFinalIntegral
import ThermalCrystals.Ground.TwoHoleTheoremMTrace
import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements
import ThermalCrystals.Ground.TwoHoleTheoremMWeights

/-! # The physical receiver law at the product-ball trace -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2200000 in
/-- All tests at a fixed degree use one forcing in the ambient column
space. Its construction does not depend on the chosen test or on a
preimage under the smooth multiplier. -/
theorem theoremM_receiver_at_axis (hn : 2 ≤ M.q*l^3) {hn' : M.q*l^3 = n+2}
    (g g' : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L a C D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (chart : TheoremMTestChart E hn hn' g c R δ L)
    {Q : E.NormingExteriorForm hn' g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    (Z ζ : ℝ) (zEq : twoHoleSiteCharge M l hl (cellPoint S c) = Z)
    (sEq : twoHoleSiteCharge M l hl (cellPoint S R) = ζ)
    (d : ℕ) (i : Fin (2*d+1))
    {U G W : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    {V : List (Fin (2*d+3)) → List (Fin 3) → Chart d → Q.Carrier}
    {A H N : ℝ}
    (fine : TopZeroChartJet (d := d) (d+3) A L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hn c R Z ζ d i z)) W)
    (src : TopZeroChartJet (d := d) (d+2) H L L (fun z =>
      E.twoHoleDepthSmoothMask c R δ 0 (E.twoHoleLiftedSource hn g' c R Z ζ (δ/2) d i z)) G)
    (top : TopZeroChartJet (d := d) (d+4) N L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (8*δ) (E.twoHoleLiftedMode hn c R Z ζ d i z)) U)
    (form : IsMixedSobolevJet (d+3) 2 V)
    (compat : (fun z => Q.evaluation (V [] [] z)) =ᵐ[volume] U [] []) :
    let Vd := E.twoHoleSecondTrace hn c R Z ζ δ d i
    let J₀ := E.twoHolePhysicalSmoothMask c R (8*δ)
    let k := fun y : Phys => Real.exp (-ζ * ‖y‖) • twoHoleAxisGaugedForcing G U y
    (∀ y ∈ ball (0 : Phys) L, ∃ v : Q.Carrier, Q.evaluation v = J₀ (Vd y)) ∧
    ∀ θ : Q.Carrier, J₀ (Q.evaluation θ) = Q.evaluation θ →
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
      (∫ y : Phys, (-(1/2:ℝ) * (∑ j : Fin 3, iteratedFDeriv ℝ 2 φ y
        (fun _ => EuclideanSpace.single j (1:ℝ))) - (ζ / ‖y‖) * φ y) •
        inner ℂ (Q.evaluation θ) (Vd y)) =
      ∫ y : Phys, φ y • (inner ℂ (Q.evaluation θ) (k y) -
        (E.twoHoleRegularFormPair hn' g (cellPoint S c) (cellPoint S R) Z ζ 0 y
          (Q.evaluation θ) (J₀ (Vd y)) -
        ((twoHoleKappa Z d ^ 2 / 2 : ℝ) : ℂ) * inner ℂ (Q.evaluation θ) (Vd y))) := by
  subst Z
  subst ζ
  let Z := twoHoleSiteCharge M l hl (cellPoint S c)
  let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
  intro Vd J₀ k
  have hp : 2*d+3 < 2*(d+3) := by omega
  have hp' : 2*d+3 < 2*(d+4) := by omega
  have hq : 3 < 2*2 := by norm_num
  have width : 2*(δ/2) ≤ δ := by linarith
  have value (y : Phys) (hy : ‖y‖ < L) :
      Q.evaluation (Real.exp (-ζ * ‖y‖) • mixedPointValue V 0 y) = J₀ (Vd y) :=
    E.twoHoleSecondTrace_evaluation_of_inner_jets hn c R Z ζ (half_pos hδ) width d i Q
      hp hq hp' hq hp hq fine.1 top.1 form hL fine.2.2.2 top.2.2.2 compat hy
  refine ⟨fun y hy => ⟨_, value y (mem_ball_zero_iff.mp hy)⟩, ?_⟩
  intro θ fix φ hφ hc sup
  let Θ := Q.evaluation θ
  let κ := twoHoleKappa Z d
  let b := m3ReceiverForm F θ
  have hb := m3ReceiverForm_test_memLp F θ ζ hφ.continuous hc
  let p := fun y => inner ℂ Θ (Vd y)
  let q := fun y => E.twoHoleRegularFormPair hn' g (cellPoint S c) (cellPoint S R)
    Z ζ 0 y Θ (J₀ (Vd y))
  have adj : J₀.adjoint = J₀ := (isSelfAdjoint_twoHoleSmoothMask S n
      (cellPoint S c) (cellPoint S R) (8*δ/(l:ℝ))).adjoint_eq
  have pair (v : K) : inner ℂ Θ (J₀ v) = inner ℂ Θ v := by
    have ht : J₀ Θ = Θ := fix
    rw [← adj, J₀.adjoint_inner_right, ht]
  refine theoremM_receiver_integral ζ (κ^2/2) φ hφ hc (innerSL ℂ Θ) b hb
    (mixedTrace U [] 0) (twoHoleAxisGaugedForcing G U) (mixedTrace V [] 0) p q ?_ ?_
  · filter_upwards [(mixedPointValue_continuous_ae hp' hq top.1 0).2,
      (mixedPointValue_continuous_ae hp hq form 0).2] with y hu hv hy
    have yy := mem_ball_zero_iff.mp (sup hy)
    have e : J₀ (Vd y) = Real.exp (-ζ * ‖y‖) • mixedPointValue U 0 y :=
      E.twoHoleSecondTrace_eq_of_inner_jets hn c R Z ζ (half_pos hδ) width d i
        hp hq hp' hq fine.1 top.1 hL fine.2.2.2 top.2.2.2 yy
    constructor
    · change inner ℂ Θ (Vd y) = _
      rw [← pair (Vd y), e, hu, inner_smul_right_eq_smul] <;> rfl
    · have mem : y ∈ closedBall (0 : Phys) a := mem_closedBall_zero_iff.mpr (yy.le.trans la)
      have read := m3ReceiverForm_apply F θ mem (Real.exp (-ζ * ‖y‖) • mixedPointValue V 0 y)
      rw [value y yy, (m3ReceiverForm F θ y).map_smul_of_tower, hv] at read
      exact read.symm
  · let P₁ := (twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hc) (innerSL ℂ Θ)).restrictScalars ℝ
    let A₁ := (twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hc) (innerSL ℂ Θ)).restrictScalars ℝ
    let B₁ := (twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb).restrictScalars ℝ
    exact twoHoleTheoremM_axis_row_of_punctured_tests d hL κ U G V
      top.1 src.1 form (theoremM_even_profile top.2.2.1)
      (A₁ - (κ^2/2 : ℝ) • P₁) P₁ B₁ (by
        intro ψ hs cs supp away
        have inside : tsupport ψ ×ˢ tsupport φ ⊆ ball (0 : Chart d) L := by
          intro z hz
          rw [mem_ball_zero_iff, Prod.norm_def]
          exact max_lt (mem_ball_zero_iff.mp (supp hz.1)) (mem_ball_zero_iff.mp (sup hz.2))
        exact E.m3_physical_same_chart_receiver hn g g' c R hδ hL chart.sep la
          chart.fit chart.geo chart.sep0 chart.sepY chart.far chart.far_bound chart.inj chart.aux
          chart.cut chart.left chart.right chart.cont chart.inc chart.selected F θ fix i hs cs away
          φ hφ hc inside U G V top.1 src.1 form le_rfl le_rfl le_rfl le_rfl
          top.2.2.2 compat src.2.2.2)

end ThermalCrystals.Ground.GroundCell
