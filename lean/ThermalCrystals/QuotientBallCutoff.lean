module

public import Common.Analysis.Defs
public import ThermalCrystals.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth radial cutoffs between two concentric balls -/

open MeasureTheory Filter Set Metric Topology
open scoped ContDiff ENNReal NNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.WeakGradient RealAnalysis.H1 CoulombSystems

theorem transition_lipschitz : ∃ C : ℝ≥0, LipschitzWith C Real.smoothTransition := by
  obtain ⟨C,hC⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let p := Set.projIcc (0:ℝ) 1 zero_le_one
  have h := hC.dist_le_mul (p x) (p x).property (p y) (p y).property
  simp only [p,Real.smoothTransition.projIcc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  change dist (p x) (p y) ≤ dist x y
  simpa only [NNReal.coe_one,one_mul] using (LipschitzWith.projIcc (a := (0:ℝ)) (b := 1) zero_le_one).dist_le_mul x y

/-- The constant in the gradient bound of the radial cutoff. The cutoff decreases over half of the
annulus, which gives the factor `2`. -/
def cutoffGradientConst := 2 * ((transition_lipschitz.choose : ℝ) + 1)

/-- A smooth radial cutoff that equals one on the ball of radius `r` and is supported in the ball
of radius `(R+r)/2`. -/
def radialCutoff (c : Phys) (r R : ℝ) (x : Phys) : ℝ :=
  Real.smoothTransition (((R+r)/2 - dist x c) / ((R-r)/2))

/-- The cutoff has values in `[0,1]`, equals one on the inner ball, vanishes outside the outer
ball, and its gradient is at most a constant divided by `R - r`. -/
theorem radialCutoff_spec (c : Phys) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    radialCutoff c r R ∈ testFns (ball c R) ∧
    (∀ x, 0 ≤ radialCutoff c r R x ∧ radialCutoff c r R x ≤ 1) ∧
    (∀ x ∈ closedBall c r, radialCutoff c r R x = 1) ∧
    (∀ x ∉ ball c R, radialCutoff c r R x = 0) ∧
    ∀ x, ‖gradient (radialCutoff c r R) x‖ ≤ cutoffGradientConst / (R-r) := by
  let q := radialCutoff c r R
  let w := (R-r)/2
  let s := (R+r)/2
  have hw : 0 < w := by dsimp [w]; linarith
  have h1 (x : Phys) (hx : dist x c ≤ r) : q x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (one_le_div hw).mpr
    dsimp [w]; linarith
  have h0 (x : Phys) (hx : s ≤ dist x c) : q x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)
  have hsup : tsupport q ⊆ closedBall c s := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    change dist x c ≤ s
    by_contra! hn
    exact hx (h0 x hn.le)
  have hsR : s < R := by dsimp [s]; linarith
  have hsm : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = c
    · subst x
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds c hr] with y hy
      exact h1 y (le_of_lt hy)
    · have hn : x-c ≠ 0 := sub_ne_zero.mpr hx
      have hnorm := ((contDiffAt_id (𝕜 := ℝ) (x := x) (n := ∞)).sub contDiffAt_const).norm ℝ hn
      apply Real.smoothTransition.contDiffAt.comp
      simpa [dist_eq_norm] using (contDiffAt_const (c := s)).sub hnorm |>.div_const w
  let C := transition_lipschitz.choose
  have hLip : LipschitzWith (⟨(C:ℝ)/w, div_nonneg C.coe_nonneg hw.le⟩ : ℝ≥0) q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (transition_lipschitz.choose_spec.dist_le_mul _ _).trans
    change (C:ℝ)*dist ((s-dist x c)/w) ((s-dist y c)/w) ≤ ((C:ℝ)/w)*dist x y
    rw [Real.dist_eq,← sub_div,show (s-dist x c)-(s-dist y c) = -(dist x c-dist y c) by ring,
      abs_div,abs_neg,abs_of_pos hw]
    calc
      _ ≤ (C:ℝ)*(dist x y/w) := by gcongr; exact abs_dist_sub_le _ _ _
      _ = _ := by ring
  refine ⟨⟨hsm,(isCompact_closedBall c s).of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans (closedBall_subset_ball hsR)⟩,fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    h1,fun x hx => h0 x (hsR.le.trans (not_lt.mp hx)),?_⟩
  intro x
  change ‖(InnerProductSpace.toDual ℝ Phys).symm (fderiv ℝ q x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  apply (norm_fderiv_le_of_lipschitz ℝ hLip).trans
  change (C:ℝ)/w ≤ cutoffGradientConst/(R-r)
  dsimp [w,cutoffGradientConst,C]
  field_simp [sub_pos.mpr hrR]
  linarith

end ThermalCrystals.Interior
