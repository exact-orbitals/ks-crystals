import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointBare
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOrderedEnergy
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart
import ThermalCrystals.Ground.TwoHoleTheoremMWeights

/-! # Unpunctured single-gate energy before differentiating the receiver test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap LiftRegularity

set_option maxHeartbeats 1050000 in
/-- Remove both axes at H¹ order. The receiver test can subsequently
be −∂ₖ(ω ψ), without differentiating any puncture cutoff twice. -/
theorem TopZero.m1_adjoint_energy_of_scalar {d : ℕ} {Z ζ : ℝ}
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {O : Set (Chart d)} (hO : MeasurableSet O) {s : ℝ}
    (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) s)
    (B : Phys → Q →L[ℂ] ℂ) (hB : Continuous B)
    (U G : Chart d → ℂ) (V : Chart d → Q)
    (dx : Fin (2*d+3) → Chart d → ℂ) (dy : Fin 3 → Chart d → ℂ)
    (mu : MemLp U 2 volume) (mg : MemLp G 2 volume) (mv : MemLp V 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ i, MemLp (dy i) 2 volume)
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy)
    (u g q : Chart d → ℂ)
    (wp : WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)) :
    let κ := twoHoleKappa Z d
    u =ᵐ[volume.restrict O] (fun z => twoHoleTheoremM_inverseGauge κ ζ z • U z) →
    g =ᵐ[volume.restrict O] (fun z => twoHoleTheoremM_inverseGauge κ ζ z • G z) →
    q =ᵐ[volume.restrict O] (fun z => twoHoleTheoremM_inverseGauge κ ζ z • B z.2 (V z)) →
    ∀ (a : PartialWaveSpace d → ℝ) (b : Phys → ℝ),
      ContDiff ℝ ∞ a → HasCompactSupport a → ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport a ×ˢ tsupport b ⊆ O →
      TopZero.energy κ ζ a b U dx dy (fun z => B z.2 (V z)) = TopZero.pair a b G := by
  intro κ hu hg hq a b ha ca hb cb sub
  obtain ⟨p,mp,ep⟩ := TopZero.form_mem_on_chart hO hy B hB V mv
  have off (α : PartialWaveSpace d → ℝ) (β : Phys → ℝ)
      (sa : ContDiff ℝ ∞ α) (cca : HasCompactSupport α) (ax : 0 ∉ tsupport α)
      (sb : ContDiff ℝ ∞ β) (ccb : HasCompactSupport β) (ay : 0 ∉ tsupport β)
      (inside : tsupport α ×ˢ tsupport β ⊆ O) :
      TopZero.energy κ ζ α β U dx dy p = TopZero.pair α β G := by
    obtain ⟨X⟩ := twoHoleTheoremM_physical_gauge_model d Z ax
    have model : Nonempty (TwoHoleTheoremMGaugeModel 0 ζ ζ β) := by
      simpa using twoHoleTheoremM_physical_gauge_model 0 ζ (ψ := β) ay
    obtain ⟨Y⟩ := model
    obtain ⟨_,_,_,_,eq⟩ := topZero_gauged_product sa cca ax sb ccb ay X Y O inside
      B hB U G V mu mg mv u g q wp hu hg hq
    refine TopZero.energy_of_adjoint_pair sa cca sb ccb X Y mu wx wy p G ?_
    rw [TopZero.pair_congr_on inside ep]
    simp only [ContinuousLinearMap.smul_apply,smul_smul] at eq
    unfold TopZero.pair
    exact (show ∀ f r t l : ℂ, f = r - t - l → r = f + t + l from by
      intro f r t l h
      rw [h]
      abel) _ _ _ _ eq
  have full := TopZero.energy_unpunctured (by omega : 2 < 2*d+3) κ ζ O
    mu mx my mp mg off ha ca hb cb sub
  unfold TopZero.energy at full
  rw [TopZero.pair_congr_on sub ep] at full
  exact full

namespace GroundCell
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

set_option maxHeartbeats 1450000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The bare law is m1_adjoint_bottom_sharp. V is the fine, empty
form row. U is just the scalar observation of the depth-three unit
mode on the chart, extended by a wider cutoff with its first weak
derivatives. The already gated G1 source is paired against θ once. -/
theorem m1_adjoint_energy_sharp (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = n+2}
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C a D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ) (ha : L ≤ a)
    {Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (θ τ : Q.Carrier)
    (test : Q.evaluation τ = E.twoHolePhysicalSmoothMask c R δ (Q.evaluation θ))
    (d : ℕ) (i : Fin (2*d+1)) (η : NeutralSmear) (o : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (U : Chart d → ℂ) (V : Chart d → Q.Carrier)
    (dx : Fin (2*d+3) → Chart d → ℂ) (dy : Fin 3 → Chart d → ℂ)
    (mu : MemLp U 2 volume) (mv : MemLp V 2 volume)
    (mx : ∀ j, MemLp (dx j) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy) :
    let O := ball (0 : Chart d) L
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let v := Q.evaluation θ
    let Θ := Q.evaluation τ
    let J := E.twoHolePhysicalSmoothMask c R δ
    let Jf := E.twoHolePhysicalSmoothMask c R (δ/2)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let src := E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d i
    let u := E.twoHoleTestedScalar hN c R d i Θ
    let raw := E.twoHoleTestedBSource hN g c R (δ/2) d i Θ
    let q := fun z : Chart d => E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R)
      Z ζ 0 z.2 Θ (Jf (E.twoHoleHarmonicCoeff hN c R d i ‖z.1‖ z.2))
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul η c R Z ζ o .one (src z))) Y →
    U =ᵐ[volume.restrict O] (fun z => inner ℂ v (J (mode z))) →
    (fun z => Q.evaluation (V z)) =ᵐ[volume.restrict O] (fun z => Jf (mode z)) →
    WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + (-raw z) - q z) →
    ∀ (α : PartialWaveSpace d → ℝ) (β : Phys → ℝ),
      ContDiff ℝ ∞ α → HasCompactSupport α → ContDiff ℝ ∞ β → HasCompactSupport β →
      tsupport α ×ˢ tsupport β ⊆ O →
      TopZero.energy κ ζ α β U dx dy (fun z => m3ReceiverForm F τ z.2 (V z)) =
        TopZero.pair α β (fun z => inner ℂ v (Y [] [] z)) := by
  intro O Z ζ κ v Θ J Jf mode src u raw q jet observed fine wp
  have hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a := fun z hz =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans ((mem_ball_zero_iff.mp hz).le.trans ha))
  have fixed : Jf Θ = Θ := by
    unfold Θ
    rw [test]
    exact E.twoHolePhysicalSmoothMask_comp_of_two_le' c R (half_pos hδ) (by linarith) _
  let bare := fun z : Chart d => E.twoHoleHarmonicCoeff hN c R d i ‖z.1‖ z.2
  let V₀ := fun z => Q.evaluation (V z)
  have base := twoHoleTheoremM_commute_forward_gauge S (cellPoint S c) (cellPoint S R)
    (δ/2/(l:ℝ)) κ ζ O bare V₀ fine
  have hq := m3ReceiverForm_ae_of_masked_jet F τ κ ζ (δ/2/(l:ℝ)) O
    measurableSet_ball hy bare V₀ V base (EventuallyEq.refl _ _)
  have hu := twoHoleTheoremM_kinetic_base_readout S (cellPoint S c) (cellPoint S R)
    (δ/2/(l:ℝ)) κ ζ Θ fixed O bare V₀ base
  have sym : J.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (δ/(l:ℝ)))
  have move : (fun z => inner ℂ Θ (V₀ z)) =ᵐ[volume.restrict O] U := by
    filter_upwards [fine,observed] with z e r
    change V₀ z = Jf (mode z) at e
    change inner ℂ (Q.evaluation τ) (V₀ z) = U z
    rw [test,e,r]
    exact (sym v (Jf (mode z))).trans (congrArg (inner ℂ v)
      (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ) (show 2*(δ/2) ≤ δ by linarith) _))
  have bottom : Y [] [] =ᵐ[volume.restrict O] (fun z => J (src z)) := by
    have h := topZero_chart_jet_ball jet lr ls
    rw [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^3 = δ by ring,E.twoHoleWeightW1Mul_one] at h
    exact h
  have paired : (fun z => inner ℂ v (J (src z))) =ᵐ[volume.restrict O]
      (fun z => -(Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) * raw z) := by
    unfold raw Θ
    rw [test]
    exact ae_of_all _ (E.m1_adjoint_source_sharp hN g c R Z ζ δ d i v)
  have hg := twoHoleTheoremM_source_base_readout S (cellPoint S c) (cellPoint S R)
    (δ/(l:ℝ)) κ ζ v O src (Y [] []) raw bottom paired
  refine TopZero.m1_adjoint_energy_of_scalar (Z := Z) (ζ := ζ) (O := O) measurableSet_ball hy
    (m3ReceiverForm F τ) (m3ReceiverForm_continuous F τ) U (fun z => inner ℂ v (Y [] [] z)) V
    dx dy mu ((innerSL ℂ v).comp_memLp' (jet.1.memLp [] [] (by simp) (by simp)))
    mv mx my wx wy u (fun z => -raw z) q wp ?_ hg hq
  exact hu.trans (move.mono fun z e => congrArg (fun x : ℂ => twoHoleTheoremM_inverseGauge κ ζ z • x) e)

end GroundCell
end ThermalCrystals.Ground
