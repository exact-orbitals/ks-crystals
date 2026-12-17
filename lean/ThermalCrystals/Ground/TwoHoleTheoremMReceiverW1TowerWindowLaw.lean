import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowForce
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointEnergy
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordForm

/-! # The sharp compact equation with the two different adjoint tests -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity TopZero
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n
local notation "partX" => twoHoleTheoremM_part

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Test the bottom law with θ = A v and τ = A θ. The source is
tested against θ, and the regular form and gradients against τ.
The δ/2 mask absorbs the δ mask on the value side only. -/
theorem m1_window_law (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = n+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' green (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement green (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {a D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) (o : ℝ)
    {r s M₁ : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    (A : Q.Carrier →L[ℝ] Q.Carrier)
    (q : Chart d → Q.Carrier) (dx : Fin (2*d+3) → Chart d → K) (dy : Fin 3 → Chart d → K)
    (mq : MemLp q 2 volume) (mx : ∀ j, MemLp (dx j) 2 volume)
    (my : ∀ j, MemLp (dy j) 2 volume) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    let P := (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ
    let u := fun z => I (q z)
    I.comp A = P.comp I →
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ o .one (src z))) U₁ →
    HasMixedWeakGradientX u dx → HasMixedWeakGradientY u dy →
    u =ᵐ[volume.restrict O] fine →
    ∀ (v : Q.Carrier), let τ := A (A v)
      ∀ {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ},
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport ψ ×ˢ tsupport φ ⊆ O →
        pair ψ φ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 τ) (q z)) +
          (1 / 2 : ℝ) • (∑ j, pair (partX j ψ) φ (fun z => inner ℂ (I τ) (dx j z))) +
          (1 / 2 : ℝ) • (∑ j, pair ψ (partX j φ) (fun z => inner ℂ (I τ) (dy j z))) =
        pair ψ φ (fun z => inner ℂ (I (A v)) (m1WindowPoint κ ζ C P (U₁ [] []) u dx dy z)) := by
  intro Z ζ κ mode fine O src I P u cmp wide wx wy measured v τ ψ φ hx cx hy cy sub
  let θ := A v
  let J := E.twoHolePhysicalSmoothMask c R δ
  let T := (innerSL ℂ (I τ)).restrictScalars ℝ
  let R₁ := (innerSL ℂ (I θ)).restrictScalars ℝ
  have test : Q.evaluation τ = J (Q.evaluation θ) := DFunLike.congr_fun cmp θ
  have sym : J.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (δ/(l:ℝ)))
  have obs (b : K) : T b = R₁ (P b) :=
    (congrArg (fun z => inner ℂ z b) test).trans (sym (Q.evaluation θ) b)
  have scalar : (fun z => T (u z)) =ᵐ[volume.restrict O] fun z => inner ℂ (I θ) (J (mode z)) := by
    filter_upwards [measured] with z e
    rw [obs,e]
    exact congrArg R₁ (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) (mode z))
  have bare := E.m1_adjoint_bottom_sharp hN green c R hδ hL inj sep Q cut hc hr cont inc sel
    d i θ τ test
  have mu : MemLp u 2 volume := I.comp_memLp' mq
  have mt : MemLp (fun z => T (u z)) 2 volume := T.comp_memLp' mu
  have tx (j) : MemLp (fun z => T (dx j z)) 2 volume := T.comp_memLp' (mx j)
  have ty (j) : MemLp (fun z => T (dy j z)) 2 volume := T.comp_memLp' (my j)
  have law := E.m1_adjoint_energy_sharp hN green c R hδ la F θ τ test d i μ o lr ls U₁
    (fun z => T (u z)) q (fun j z => T (dx j z)) (fun j z => T (dy j z)) mt mq tx ty
    (wx.map_clm (mu.locallyIntegrable (by norm_num))
      (fun j => (mx j).locallyIntegrable (by norm_num)) T)
    (wy.map_clm (mu.locallyIntegrable (by norm_num))
      (fun j => (my j).locallyIntegrable (by norm_num)) T)
    wide scalar measured bare ψ φ hx cx hy cy sub
  have dom : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a := fun z h =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans ((mem_ball_zero_iff.mp h).le.trans la))
  have form := m2_top_zero_word_form F τ rfl measurableSet_ball dom hx cx hy cy sub mq mu
    (EventuallyEq.refl _ _)
  have mg : MemLp (fun z => R₁ (U₁ [] [] z)) 2 volume :=
    R₁.comp_memLp' (wide.1.memLp [] [] (by simp) (by simp))
  have mz : MemLp (fun _ : Chart d => (0 : ℂ)) 2 volume := MemLp.zero
  have zero : pair ψ φ (fun _ => (0 : ℂ)) = 0 := by simp [pair]
  have shifted := shift_energy κ ζ C hx.continuous cx hy.continuous cy mt tx ty mg mz
    (fun z => m3ReceiverForm F τ z.2 (q z)) (by rw [zero,add_zero]; exact law.symm)
  rw [← form]
  change pair ψ φ (fun z => m3ReceiverForm F τ z.2 (q z)) + C • pair ψ φ (fun z => T (u z)) +
      (1 / 2 : ℝ) • (∑ j, pair (partX j ψ) φ (fun z => T (dx j z))) +
      (1 / 2 : ℝ) • (∑ j, pair ψ (partX j φ) (fun z => T (dy j z))) =
    pair ψ φ (fun z => R₁ (m1WindowPoint κ ζ C P (U₁ [] []) u dx dy z))
  simpa only [m1WindowPoint,obs,sub_zero,map_add,map_sub,map_smul,map_sum,Function.comp_apply]
    using shifted

end ThermalCrystals.Ground.GroundCell
