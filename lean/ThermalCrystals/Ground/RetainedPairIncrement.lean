module

public import ThermalCrystals.Ground.SelectedPairDerivativeBounds
public import ThermalCrystals.Ground.RetainedFirstTagIncrement
public import ThermalCrystals.Ground.FirstTagSourcePairBound
public import ThermalCrystals.EuclideanCalculus

/-! # The interaction of the two tags on the retained chart

The increment of the pair interaction is `L(R - c + y - x) - L(R - c)`, where `L` is the periodic
Green function of the cell. Away from the origin `L` and all its derivatives converge to those of
`‖w‖⁻¹` (`green_derivative_limit`). So the Taylor coefficients in `x` of the part that depends on
the first tag converge to smooth functions of `y`, and its Taylor remainder is bounded in all cells
at once.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground
open Interacting Transport

/-- At a fixed point `d ≠ 0` every derivative of the periodic Green function of the cell of size `l`
differs from the derivative of `‖w‖⁻¹` by at most a multiple of `l⁻¹`. -/
theorem green_derivative_limit (Λ : Lattice) {d : Phys} (hd : d ≠ 0) (j : ℕ) :
    ∃ C : ℝ, ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ}
      (_ : IsPeriodicGreen (Λ.supercell l hl) H)
      (k : GreenLocalRepresentative (Λ.supercell l hl) H),
      ‖iteratedFDeriv ℝ j ((Λ.supercell l hl).lift k.value) d -
        iteratedFDeriv ℝ j (fun w : Phys => ‖w‖⁻¹) d‖ ≤ (l : ℝ)⁻¹ * C := by
  obtain ⟨G, hG, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular hG
  let R := twoHoleOwnRegular g
  let ρ := greenInjectivityRadius Λ
  have hρ : 0 < ρ := (greenInjectivityRadius_spec Λ).1
  have smooth : ContDiffOn ℝ ∞ R (ball 0 ρ) := twoHoleOwnRegular_smooth g
  have small : closedBall (0 : Phys) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Phys) (ρ / 2)).exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := j) smooth isOpen_ball (by simp)).mono small)
  obtain ⟨L, hL⟩ := exists_nat_gt (‖d‖ / (ρ / 2))
  refine ⟨C, L, ?_⟩
  intro l hlL hl H hH k
  let a := (l : ℝ)⁻¹
  let T := a • ContinuousLinearMap.id ℝ Phys
  have one : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have pos : 0 < (l : ℝ) := zero_lt_one.trans_le one
  have ha : 0 < a := inv_pos.mpr pos
  have fit : ‖d‖ < (l : ℝ) * (ρ / 2) :=
    (div_lt_iff₀ (half_pos hρ)).mp (hL.trans_le (Nat.cast_le.mpr hlL))
  have scaled : (0 : Phys) + T d ∈ closedBall 0 (ρ / 2) := by
    rw [zero_add, mem_closedBall_zero_iff]
    change ‖a • d‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ha.le, ← div_eq_inv_mul, div_le_iff₀ pos, mul_comm]
    exact fit.le
  have inside : d ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)) := by
    rw [mem_ball_zero_iff, Crowding.window_supercell_injectivity]
    exact fit.trans (mul_lt_mul_of_pos_left (half_lt_self hρ) pos)
  have split : (Λ.supercell l hl).lift k.value =ᶠ[𝓝 d]
      (fun w => ‖w‖⁻¹) + fun w => a • R (0 + T w) := by
    filter_upwards [isOpen_ball.mem_nhds inside, isOpen_ne.mem_nhds hd] with w hw hne
    rw [twoHoleOwnRegular_expansion k hw hne, twoHole_regular_scale hG g l hl hH k hw]
    simp [R, T, a]
  have regular : ContDiffAt ℝ ∞ (fun w => R (0 + T w)) d := by
    simpa only [zero_add, Function.comp_def] using
      (smooth.contDiffAt (isOpen_ball.mem_nhds (small scaled))).comp d
        (contDiffAt_const.add T.contDiff.contDiffAt)
  rw [(split.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_add_apply ((contDiffAt_inv_norm hd).of_le (by simp))
      ((regular.const_smul a).of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (regular.of_le (by simp)), add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ha.le]
  have norm : ‖T‖ ≤ 1 := by
    simpa [T, norm_smul, Real.norm_of_nonneg ha.le] using inv_le_one_of_one_le₀ one
  have jet := (affine_jet_bound T 0 isOpen_ball smooth d (small scaled) j).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm))
  exact mul_le_mul_of_nonneg_left (jet.trans (hC _ scaled)) ha.le

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- The displacement of the two nuclei. -/
def separation : Phys := U.nucleus - c

theorem separation_ne_zero : U.separation ≠ 0 := sub_ne_zero.mpr U.ne_centre

/-- The Taylor coefficients in `x` of the limit `‖R - c + y - x‖⁻¹` of the pair interaction. -/
def pairLimit {j : ℕ} (ι : Fin j → Fin 3) (y : Phys) : ℝ :=
  pairCoeff (fun w => ‖w‖⁻¹) U.separation y j ι

private theorem shifted_ne_zero {y : Phys} (hy : ‖y‖ < ‖U.separation‖) : U.separation + y ≠ 0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hy
  exact hy.ne rfl

theorem pairLimit_contDiffOn {j : ℕ} (hj : j ≠ 0) (ι : Fin j → Fin 3) :
    ContDiffOn ℝ 1 (U.pairLimit ι) (ball 0 ‖U.separation‖) := by
  intro y hy
  have far := mem_ball_zero_iff.mp hy
  have eq : U.pairLimit ι =ᶠ[𝓝 y] fun y => (-1) ^ j *
      iteratedFDeriv ℝ j (fun w : Phys => ‖w‖⁻¹) (U.separation + y) (unitVecs ι) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    exact pairCoeff_eq hj ((contDiffAt_inv_norm
      (U.shifted_ne_zero (mem_ball_zero_iff.mp hw))).of_le (by simp)) ι
  have jet : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j (fun w : Phys => ‖w‖⁻¹)) (U.separation + y) :=
    (contDiffAt_inv_norm (U.shifted_ne_zero far)).iteratedFDeriv_right (by exact_mod_cast le_top)
  have shift : ContDiffAt ℝ 1 (fun y => U.separation + y) y := contDiffAt_const.add contDiffAt_id
  have comp := jet.comp y shift
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Phys) ℝ (unitVecs ι)
  have apply : ContDiffAt ℝ 1 (fun y =>
      iteratedFDeriv ℝ j (fun w : Phys => ‖w‖⁻¹) (U.separation + y) (unitVecs ι)) y :=
    A.contDiff.contDiffAt.comp y comp
  exact ((contDiffAt_const.mul apply).congr_of_eventuallyEq eq).contDiffWithinAt

/-- The coefficients of order one are the components of the force between the two held electrons. -/
theorem pairLimit_one (i : Fin 3) {y : Phys} (hy : ‖y‖ < ‖U.separation‖) :
    U.pairLimit (fun _ : Fin 1 => i) y =
      fderiv ℝ (fun z : Phys => ‖z‖⁻¹) (c - U.nucleus - y) (EuclideanSpace.single i 1) := by
  have ne := U.shifted_ne_zero hy
  rw [pairLimit, pairCoeff_eq one_ne_zero ((contDiffAt_inv_norm ne).of_le (by simp)), pow_one,
    neg_one_mul, iteratedFDeriv_one_apply]
  have reflect : HasFDerivAt (fun z : Phys => ‖z‖⁻¹)
      ((fderiv ℝ (fun z : Phys => ‖z‖⁻¹) (U.separation + y)).comp (-ContinuousLinearMap.id ℝ Phys))
      (c - U.nucleus - y) := by
    have base : HasFDerivAt (fun z : Phys => ‖z‖⁻¹)
        (fderiv ℝ (fun z : Phys => ‖z‖⁻¹) (U.separation + y)) (-(c - U.nucleus - y)) := by
      rw [show -(c - U.nucleus - y) = U.separation + y by rw [separation]; abel]
      exact ((contDiffAt_inv_norm ne).differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def, norm_neg] using
      base.comp (c - U.nucleus - y) (hasFDerivAt_id (c - U.nucleus - y)).fun_neg
  rw [reflect.fderiv, ContinuousLinearMap.comp_apply, neg_apply, map_neg]
  rfl

variable {U}
namespace RetainedChart

variable (P : U.RetainedChart)

/-- The Green function of the cell `n` as a function on `ℝ³`. -/
def greenLift (n : ℕ) : Phys → ℝ := (U.cell (P.index n)).lift (P.green n).value

/-- One bound for each order of the derivatives of the Green functions, in a ball around the
displacement of the nuclei. -/
theorem greenLift_bounds : ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ᶠ n in atTop,
    ∀ w ∈ ball U.separation (‖U.separation‖ / 2), ContDiffAt ℝ ∞ (P.greenLift n) w ∧
      ∀ j, ‖iteratedFDeriv ℝ j (P.greenLift n) w‖ ≤ C j := by
  obtain ⟨C, hC, L, h⟩ := separated_green_derivative_bounds Λ U.separation U.separation_ne_zero
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [size.eventually (eventually_ge_atTop L)] with n hn w hw
  exact h _ hn (U.seq.size_pos _) (U.seq.ensemble (P.index n)).cell.green_eq (P.green n) w
    (ball_subset_closedBall hw)

theorem greenLift_tendsto {w : Phys} (hw : w ≠ 0) (j : ℕ) :
    Tendsto (fun n => iteratedFDeriv ℝ j (P.greenLift n) w) atTop
      (𝓝 (iteratedFDeriv ℝ j (fun w : Phys => ‖w‖⁻¹) w)) := by
  obtain ⟨C, L, h⟩ := green_derivative_limit Λ hw j
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  have rate : Tendsto (fun n => ((U.seq.size (P.index n) : ℕ) : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp size).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ rate
  filter_upwards [size.eventually (eventually_ge_atTop L)] with n hn
  exact h _ hn (U.seq.size_pos _) (U.seq.ensemble (P.index n)).cell.green_eq (P.green n)

/-- The increment of the pair interaction at `x = 0` converges to that of `‖w‖⁻¹`. -/
theorem pairIncrement_tendsto {y : Phys} (hy : ‖y‖ < ‖U.separation‖) :
    Tendsto (fun n => twoHoleSelectedPairIncrement (P.green n) (reducePosition (U.cell (P.index n)) c)
      (reducePosition (U.cell (P.index n)) U.nucleus) 0 y) atTop
      (𝓝 (‖U.separation + y‖⁻¹ - ‖U.separation‖⁻¹)) := by
  have value {w : Phys} (hw : w ≠ 0) :
      Tendsto (fun n => P.greenLift n w) atTop (𝓝 ‖w‖⁻¹) := by
    have h := ((continuous_eval_const (0 : Fin 0 → Phys)).tendsto _).comp (P.greenLift_tendsto hw 0)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
  refine ((value (U.shifted_ne_zero hy)).sub (value U.separation_ne_zero)).congr fun n => ?_
  rw [twoHoleSelectedPairIncrement_eq_lift, sub_zero]
  rfl

theorem pairCoeff_tendsto {j : ℕ} (hj : j ≠ 0) (ι : Fin j → Fin 3) {y : Phys}
    (hy : ‖y‖ < ‖U.separation‖ / 2) :
    Tendsto (fun n => pairCoeff (P.greenLift n) U.separation y j ι) atTop
      (𝓝 (U.pairLimit ι y)) := by
  obtain ⟨C, _, bound⟩ := P.greenLift_bounds
  have ne := U.shifted_ne_zero (hy.trans_le (half_le_self (norm_nonneg _)))
  have h := (((continuous_eval_const (unitVecs ι)).tendsto _).comp
    (P.greenLift_tendsto ne j)).const_mul ((-1) ^ j)
  rw [pairLimit, pairCoeff_eq hj ((contDiffAt_inv_norm ne).of_le (by simp))]
  refine h.congr' ?_
  filter_upwards [bound] with n hn
  have mem : U.separation + y ∈ ball U.separation (‖U.separation‖ / 2) := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact (pairCoeff_eq hj ((hn _ mem).1.of_le (by simp)) ι).symm

theorem pairCoeff_bounded {j : ℕ} (hj : j ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ (ι : Fin j → Fin 3) (y : Phys), ‖y‖ < ‖U.separation‖ / 2 →
      |pairCoeff (P.greenLift n) U.separation y j ι| ≤ C := by
  obtain ⟨C, hC, bound⟩ := P.greenLift_bounds
  refine ⟨C j, hC j, ?_⟩
  filter_upwards [bound] with n hn ι y hy
  exact pairCoeff_le hj (fun w hw => (hn w hw).1.of_le (by simp)) (fun w hw => (hn w hw).2 j) hy ι

/-- The Taylor expansion in `x` of the part of the pair interaction that depends on `x`, with one
bound of the remainder for all large cells. -/
theorem pairDifference_taylor (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : Phys,
    ‖x‖ < ‖U.separation‖ / 4 → ‖y‖ < ‖U.separation‖ / 4 →
    |P.pairDifference n x y - ∑ k ∈ Finset.range N, ∑ ι : Fin (k + 1) → Fin 3,
        ((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, x (ι i)) *
          pairCoeff (P.greenLift n) U.separation y (k + 1) ι| ≤ C * ‖x‖ ^ (N + 1) := by
  obtain ⟨C, hC, bound⟩ := P.greenLift_bounds
  refine ⟨C (N + 1), hC _, ?_⟩
  filter_upwards [bound] with n hn x y hx hy
  let L := P.greenLift n
  let ρ := ‖U.separation‖ / 4
  have sum : ρ + ρ ≤ ‖U.separation‖ / 2 := by dsimp only [ρ]; linarith
  have seg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (0 : Phys) + t • x ∈ ball (0 : Phys) ρ := by
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  have smooth : ∀ w ∈ ball U.separation (‖U.separation‖ / 2), ContDiffAt ℝ (N + 1) L w :=
    fun w hw => (hn w hw).1.of_le (by exact_mod_cast le_top)
  have est := taylor_remainder_le (n := N) (a := 0) (y := x)
    (f := pairDifferenceFn L (U.separation + y))
    (fun t ht => contDiffAt_pairDifferenceFn
      (by exact_mod_cast smooth _ (mem_ball_pair sum (seg t ht) hy)))
    (fun t ht => pairTaylor_deriv_le smooth (fun w hw => (hn w hw).2 (N + 1)) sum hy (seg t ht))
  rw [zero_add, Real.norm_eq_abs] at est
  have first : P.pairDifference n x y = pairDifferenceFn L (U.separation + y) x :=
    firstTag_pair_eq (P.green n) c U.nucleus x y
  rw [first]
  refine (le_of_eq (congrArg _ (congrArg _ ?_))).trans est
  rw [taylorPolyAt, Finset.sum_range_succ', iteratedFDeriv_zero_apply, pairDifferenceFn_zero, smul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [multilinear_apply_diag_eq_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_eq_mul, mul_assoc]
  rfl

end RetainedChart
end RetainedSequence
end ThermalCrystals.Ground
