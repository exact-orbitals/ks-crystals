import ThermalCrystals.Ground.FirstLiftMixedProjection
import ThermalCrystals.Ground.GenericAngularCuspGauge

/-! # Cartesian coefficient cost for the signed mixed first-lift source -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open AxisBootstrap ColumnEngine
open private g1_l2_add_mass from ThermalCrystals.Ground.G1MixedShellSuccessor
open private g1_integral_sq_from_lintegral from ThermalCrystals.Ground.G1PhysicalShellLift

private theorem firstLift_scaled_cost {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : X → H} {b : X → ℝ} {B : ℝ}
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (src : MemLp f 2 μ ∧ (∫⁻ z, ‖f z‖ₑ^2 ∂μ) ≤ A)
    (mb : Measurable b) (bd : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) :
    MemLp (fun z => b z • f z) 2 μ ∧
    (∫ z, ‖b z • f z‖^2 ∂μ) ≤ B^2 * A.toReal := by
  have dom : ∀ᵐ z ∂μ, ‖b z • f z‖ ≤ B * ‖f z‖ := by
    filter_upwards [bd] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have mem : MemLp (fun z => b z • f z) 2 μ :=
    src.1.of_le_mul (mb.aestronglyMeasurable.smul src.1.aestronglyMeasurable) dom
  have cost := ENNReal.toReal_mono hA src.2
  rw [g1_integral_sq_from_lintegral src.1.aestronglyMeasurable] at cost
  refine ⟨mem,?_⟩
  calc
    _ ≤ ∫ z, B^2 * ‖f z‖^2 ∂μ := by
      apply integral_mono_ae (mem.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
        ((src.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul _)
      filter_upwards [dom] with z hz
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left cost (sq_nonneg _)

/-- Norm of the explicit Cartesian coefficient from one log derivative.
The first summand uses the signed dilation of the receiver row. The
second includes both the cusp derivative and the radial normalization.
This is a kinetic bound on the coefficient, without a weak Cartesian
identification or any assertion about a form norm. -/
theorem FirstLiftMixedSource.cartesian_cost {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g) (hr : 0 < r) (he : ε < 1/2)
    (d : ℕ) (a : Fin (2*d+1)) (j : Fin (2*d+3)) (κ : ℝ) :
    let V := (ball (0 : PartialWaveSpace d) (r/2) \ {0}) ×ˢ ball (0 : Phys) s
    let P (h : Phys × Phys → H) (z : PartialWaveSpace d × Phys) :=
      ‖z.1‖⁻¹ • degreeLift d a h z
    let b (z : PartialWaveSpace d × Phys) := cuspDirection j z.1 * cuspGauge κ z.1
    let w (z : PartialWaveSpace d × Phys) :=
      b z • P g z + (b z * (κ * ‖z.1‖ - d)) • P f z
    let B := Real.exp (|κ| * (r/2))
    let D := |κ| * (r/2) + d
    let C (L : ℝ) := partialWaveArea d * ENNReal.ofReal (firstLiftInverseCost r ε L)
    MemLp w 2 (volume.restrict V) ∧
      (∫ z in V, ‖w z‖^2) ≤ 2 * (B^2 * (C (4*A)).toReal + (B*D)^2 * (C (2*A)).toReal) := by
  intro V P b w B D C
  have hv : MeasurableSet V := (measurableSet_ball.diff (measurableSet_singleton _)).prod measurableSet_ball
  have finite (L : ℝ) : C L ≠ ∞ :=
    (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top ENNReal.ofReal_lt_top).ne
  obtain ⟨hf,hg,_⟩ := src.inverse_and_log hr he
  have fp := firstLift_inverse_projection (R := r/2) (Y := ball (0 : Phys) s)
    measurableSet_ball f d a hf
  have gp := firstLift_inverse_projection (R := r/2) (Y := ball (0 : Phys) s)
    measurableSet_ball g d a hg
  have mb : Measurable b := by
    let e := (EuclideanSpace.proj j : PartialWaveSpace d →L[ℝ] ℝ)
    exact ((e.continuous.measurable.comp measurable_fst).div measurable_fst.norm).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst.norm))
  have angle (z : PartialWaveSpace d × Phys) (hz : z ∈ V) :
      ‖b z‖ ≤ B ∧ |κ * ‖z.1‖ - d| ≤ D := by
    have pos : 0 < ‖z.1‖ := norm_pos_iff.mpr (fun h => hz.1.2 (by simp [h]))
    have rb := (mem_ball_zero_iff.mp hz.1.1).le
    have ang : ‖cuspDirection j z.1‖ ≤ 1 := by
      change ‖z.1 j / ‖z.1‖‖ ≤ 1
      rw [Real.norm_eq_abs,abs_div,abs_norm]
      exact (div_le_one pos).mpr (PiLp.norm_apply_le z.1 j)
    have scale := mul_le_mul_of_nonneg_left rb (abs_nonneg κ)
    constructor
    · dsimp only [b,cuspGauge,B]
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      apply (mul_le_of_le_one_left (Real.exp_pos _).le ang).trans
      exact Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self κ) (norm_nonneg _)).trans scale)
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_norm,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
      exact add_le_add scale le_rfl
  have costg := firstLift_scaled_cost (finite (4*A)) gp mb
    ((ae_restrict_mem hv).mono fun z hz => (angle z hz).1)
  let c := fun z : PartialWaveSpace d × Phys => b z * (κ * ‖z.1‖ - d)
  have mc : Measurable c := mb.mul ((measurable_const.mul measurable_fst.norm).sub measurable_const)
  have dc : ∀ᵐ z ∂volume.restrict V, ‖c z‖ ≤ B*D := by
    filter_upwards [ae_restrict_mem hv] with z hz
    dsimp only [c]
    rw [norm_mul,Real.norm_eq_abs (κ * ‖z.1‖ - d)]
    exact mul_le_mul (angle z hz).1 (angle z hz).2 (abs_nonneg _) (Real.exp_pos _).le
  have costf := firstLift_scaled_cost (finite (2*A)) fp mc dc
  refine ⟨costg.1.add costf.1,(g1_l2_add_mass costg.1 costf.1).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add costg.2 costf.2) (by norm_num)

end ThermalCrystals.Ground