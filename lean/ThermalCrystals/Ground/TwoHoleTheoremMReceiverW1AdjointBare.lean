import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart

/-! # The single observation in the receiver seed equation -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap
open private m3_physical_source_zero_shift from ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

/-- At the G1 Green representative the two multipliers have the very
same sharp cutoff. The equality holds pointwise, including at X=0.
Move the single observation to the scalar test, without fixedness. -/
theorem m1_adjoint_source_sharp (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (d : ℕ) (i : Fin (2*d+1)) (v : K) (z : Chart d) :
    let J := E.twoHolePhysicalSmoothMask c R δ
    inner ℂ v (J (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d i z)) =
      -(Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) *
        E.twoHoleTestedBSource hN g c R (δ/2) d i (J v) z := by
  intro J
  have sym : J.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (δ/(l:ℝ)))
  refine (sym v (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d i z)).symm.trans ?_
  let F := fun x => E.twoHoleBMultiplier hN g c R (δ/2) x z.2
    (E.twoHoleChartColumn hN c R (x,z.2))
  have gauge : (fun x => E.twoHoleBMultiplier hN g c R (δ/2) x z.2
      (E.twoHoleGaugedColumn hN c R ζ (x,z.2))) =
      fun x => (Real.exp (ζ * ‖z.2‖) : ℂ) • F x := by
    funext x
    unfold twoHoleGaugedColumn
    rw [ContinuousLinearMap.map_smul_of_tower,Complex.coe_smul]
    rfl
  have scalars (w u : K) (a b q : ℝ) :
      inner ℂ w (-(a*q) • (b : ℂ) • u) = -((a*b : ℝ) : ℂ) * inner ℂ w (q • u) := by
    erw [inner_real_smul_right, inner_smul_right, inner_real_smul_right]
    push_cast
    ring
  change inner ℂ (J v) _ = _
  unfold twoHoleLiftedSource twoHoleTestedBSource
  rw [gauge, angCoeff_smul, Real.exp_add]
  exact scalars (J v) (angCoeff ⟨d,i⟩ F ‖z.1‖)
    (Real.exp (twoHoleKappa Z d * ‖z.1‖)) (Real.exp (ζ * ‖z.2‖)) (‖z.1‖⁻¹ ^ d)

set_option maxHeartbeats 950000 in
/-- Use (I-eq) at the fine width for both its form and sharp source.
The form test τ is Aθ. The factor of two is exact, so the fine mask
fixes its image even on the transition region of the observation.
Take the increment and continuous multiplier bounds at δ/2 before
intersecting the chart radii. -/
theorem m1_adjoint_bottom_sharp (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = n+2}
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' g (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    (d : ℕ) (i : Fin (2*d+1)) (θ τ : Q.Carrier)
    (test : Q.evaluation τ = E.twoHolePhysicalSmoothMask c R δ (Q.evaluation θ)) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let Θ := Q.evaluation τ
    let u := E.twoHoleTestedScalar hN c R d i Θ
    let raw := E.twoHoleTestedBSource hN g c R (δ/2) d i Θ
    let J := E.twoHolePhysicalSmoothMask c R (δ/2)
    let q := fun z : Chart d => E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R)
      Z ζ 0 z.2 Θ (J (E.twoHoleHarmonicCoeff hN c R d i ‖z.1‖ z.2))
    WeakPoissonOn (ball (0 : Chart d) L) u
      (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + (-raw z) - q z) := by
  intro Z ζ Θ u raw J q
  have fine : 0 < δ/2/(l:ℝ) := div_pos (half_pos hδ) (Nat.cast_pos.2 hl)
  have fixed : J Θ = Θ := by
    unfold Θ
    rw [test]
    exact E.twoHolePhysicalSmoothMask_comp_of_two_le' c R (half_pos hδ) (by linarith) _
  have domain : ∃ s : ℝ, 0 < s ∧ TwoHoleFormDomain (cellPoint S c) (cellPoint S R) s Θ :=
    ⟨_,fine,(Q.mem_domain_iff Θ).mpr ⟨τ,rfl⟩⟩
  rw [← m3_physical_source_zero_shift Z ζ u q raw]
  exact (E.testedEquation_instance_of_mask_width hN (hN' := hN') g c R
    (half_pos hδ) fine le_rfl hL (Zs := Z) (ζs := ζ) rfl rfl inj sep Q
    cut hc hr cont inc sel d i fixed domain).1

end ThermalCrystals.Ground.GroundCell
