import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GreenLocalRepresentative

/-! Upper chart bounds for the positive periodized short kernel. -/
noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.PhysicalBoundary

/-- If a lift lies in the support ball, it is the only possible contributor to
its periodized short kernel. This formulation also covers the zero lift. -/
theorem positiveShort_eq_max_shortKernel_of_near_lift (S : Lattice) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      4 * ρ < ‖fromCoord S (fun i => (n i : ℝ))‖)
    (z z' : Phys) (hlift : greenProjection S z' = greenProjection S z)
    (hz' : ‖z'‖ < 2 * ρ) :
    positiveShort S η (greenProjection S z) = max (shortKernel η.profile z') 0 := by
  classical
  let θ := greenProjection S z
  let e := fun j : Fin 3 → ℤ => UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  let y := fun j => fromCoord S ((e j) θ).val
  let f := fun j => shortKernel η.profile (y j)
  have mem (j) : y j ∈ fromCoord S '' cellCube j := ⟨_, ((e j) θ).property, rfl⟩
  have red (j) : greenProjection S (y j) = θ := by
    change toCell (toCoord S (y j)) = θ
    rw [show toCoord S (y j) = ((e j) θ).val from toCoord_fromCoord S _]
    exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans
      ((e j).symm_apply_apply θ)
  have hproj : greenProjection S z' = θ := hlift
  let c := toCoord S z'
  let j₀ := fun i => ⌈c i⌉ - 1
  have hc : c ∈ cellCube j₀ := by
    intro i
    constructor <;> dsimp [j₀] <;> push_cast <;>
      linarith [Int.ceil_lt_add_one (c i), Int.le_ceil (c i)]
  let c' : {v : Fin 3 → ℝ // ∀ i, v i ∈ Ioc (j₀ i : ℝ) ((j₀ i : ℝ) + 1)} := ⟨c, hc⟩
  have he : θ = (e j₀).symm c' := by
    rw [← hproj]
    change (fun i => (c i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun i => (j₀ i : ℝ))).symm c'
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
  have hy₀ : y j₀ = z' := by
    change fromCoord S ((e j₀) θ).val = z'
    rw [he, (e j₀).apply_symm_apply]
    exact fromCoord_toCoord S z'
  have out (j : Fin 3 → ℤ) (hj : j ≠ j₀) : f j = 0 := by
    apply shortKernel_zero_outside hN hη
    by_contra! hnear
    have hne : y j ≠ z' := by
      intro heq
      apply hj
      exfalso
      exact (pairwiseDisjoint_cellImage S hj).le_bot
        ⟨mem j, by rw [heq, ← hy₀]; exact mem j₀⟩
    have hp : toCell (toCoord S (y j)) = toCell (toCoord S z') := (red j).trans hproj.symm
    have hcoord (i : Fin 3) :
        ∃ m : ℤ, (m : ℝ) = toCoord S (y j) i - toCoord S z' i := by
      have hz : ((toCoord S (y j) i - toCoord S z' i : ℝ) : UnitAddCircle) = 0 := by
        have hi := congrFun hp i
        change ((toCoord S (y j) i : ℝ) : UnitAddCircle) =
          ((toCoord S z' i : ℝ) : UnitAddCircle) at hi
        rw [AddCircle.coe_sub, hi, sub_self]
      simpa only [zsmul_eq_mul, mul_one] using
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    choose m hm using hcoord
    have hmc : toCoord S (y j) = toCoord S z' + fun i => (m i : ℝ) := by
      funext i
      dsimp
      linarith [hm i]
    have hy : y j = z' + fromCoord S (fun i => (m i : ℝ)) := by
      calc
        y j = fromCoord S (toCoord S (y j)) := (fromCoord_toCoord S _).symm
        _ = fromCoord S (toCoord S z' + fun i => (m i : ℝ)) := congrArg _ hmc
        _ = z' + fromCoord S (fun i => (m i : ℝ)) := by
          change WithLp.toLp 2 (S.A.mulVec (toCoord S z' + fun i => (m i : ℝ))) = _
          rw [Matrix.mulVec_add, WithLp.toLp_add]
          change fromCoord S (toCoord S z') + fromCoord S (fun i => (m i : ℝ)) = _
          rw [fromCoord_toCoord]
    have hm₀ : m ≠ 0 := by
      intro hmzero
      apply hne
      have hczero : toCoord S (y j) = toCoord S z' := by
        calc
          toCoord S (y j) = toCoord S z' + fun i => (m i : ℝ) := hmc
          _ = toCoord S z' := by funext i; simp [hmzero]
      calc
        y j = fromCoord S (toCoord S (y j)) := (fromCoord_toCoord S _).symm
        _ = fromCoord S (toCoord S z') := congrArg _ hczero
        _ = z' := fromCoord_toCoord S z'
    have hv : fromCoord S (fun i => (m i : ℝ)) = y j - z' := by rw [hy]; abel
    have hlarge := hsep m hm₀
    rw [hv] at hlarge
    have hsmall : ‖y j - z'‖ < 4 * ρ := calc
      ‖y j - z'‖ ≤ ‖y j‖ + ‖z'‖ := norm_sub_le _ _
      _ < 2 * ρ + 2 * ρ := add_lt_add hnear hz'
      _ = 4 * ρ := by ring
    linarith
  change max (∑' j, f j) 0 = max (shortKernel η.profile z') 0
  rw [tsum_eq_single j₀ out]
  change max (shortKernel η.profile (y j₀)) 0 = _
  rw [hy₀]

/-- A nonzero near lift upper-bounds the positive periodized short kernel.
The nonzero hypothesis excludes the exceptional zero-lift convention. -/
theorem positiveShort_le_of_near_lift (S : Lattice) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      4 * ρ < ‖fromCoord S (fun i => (n i : ℝ))‖)
    (z z' : Phys) (hlift : greenProjection S z' = greenProjection S z)
    (hz' : ‖z'‖ < 2 * ρ) (hz₀ : z' ≠ 0) :
    positiveShort S η (greenProjection S z) ≤ shortKernel η.profile z' ∧
      shortKernel η.profile z' ≤ ‖z'‖⁻¹ := by
  obtain ⟨hn, hb⟩ := shortKernel_bounds hN hη hz₀
  constructor
  · rw [positiveShort_eq_max_shortKernel_of_near_lift S η hη hN hsep z z' hlift hz',
      max_eq_left hn]
  · simpa only [greenBareCoulomb] using hb

/-- If no lift lies within twice the smearing radius, every periodized
short-kernel summand vanishes. -/
theorem positiveShort_le_zero_of_no_near_lift (S : Lattice) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (z : Phys) (h : ∀ z' : Phys, greenProjection S z' = greenProjection S z →
      ¬ ‖z'‖ < 2 * ρ) :
    positiveShort S η (greenProjection S z) ≤ 0 := by
  classical
  let θ := greenProjection S z
  let e := fun j : Fin 3 → ℤ => UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  let y := fun j => fromCoord S ((e j) θ).val
  let f := fun j => shortKernel η.profile (y j)
  have red (j) : greenProjection S (y j) = θ := by
    change toCell (toCoord S (y j)) = θ
    rw [show toCoord S (y j) = ((e j) θ).val from toCoord_fromCoord S _]
    exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans
      ((e j).symm_apply_apply θ)
  have hz (j : Fin 3 → ℤ) : f j = 0 :=
    shortKernel_zero_outside hN hη (le_of_not_gt (h (y j) (red j)))
  change max (∑' j, f j) 0 ≤ 0
  simp [hz]

end ThermalCrystals.PhysicalBoundary
