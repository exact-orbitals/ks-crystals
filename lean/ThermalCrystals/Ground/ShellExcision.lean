module

public import ThermalCrystals.CountWindowMoments
public import ThermalCrystals.OneElectronCutoff

/-! # Smooth cutoffs that vanish on an annulus

The cutoff `H` equals one off an annulus of half-width `w` and vanishes on its inner part. Its
squared gradient is at most a constant times `(1 - H²) / w²`, with one constant for every radius and
width. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace ThermalCrystals.Ground.ShellExcision
open Interacting

/-- A bump on the line that equals one on `[-1/2, 1/2]` and vanishes outside `[-1, 1]`. -/
def unitLineBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bump on the annulus of radius `s` and half-width `w` about `y`. -/
def annulusBump (y : Phys) (s w : ℝ) (x : Phys) : ℝ := unitLineBump ((‖x - y‖ - s) / w)

theorem annulusBump_range (y : Phys) (s w : ℝ) (x : Phys) :
    0 ≤ annulusBump y s w x ∧ annulusBump y s w x ≤ 1 :=
  ⟨unitLineBump.nonneg, unitLineBump.le_one⟩

theorem annulusBump_core (y : Phys) {s w : ℝ} (hw : 0 < w) {x : Phys}
    (h : |‖x - y‖ - s| ≤ w / 2) : annulusBump y s w x = 1 := by
  apply unitLineBump.one_of_mem_closedBall
  change dist ((‖x - y‖ - s) / w) 0 ≤ 1 / 2
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  linarith

theorem annulusBump_zero (y : Phys) {s w : ℝ} (hw : 0 < w) {x : Phys}
    (h : w ≤ |‖x - y‖ - s|) : annulusBump y s w x = 0 := by
  apply unitLineBump.zero_of_le_dist
  change 1 ≤ dist ((‖x - y‖ - s) / w) 0
  simpa [Real.dist_eq, abs_div, abs_of_pos hw, le_div_iff₀ hw] using h

private theorem near_center (y : Phys) {s w : ℝ} (hw : 0 < w) (hs : w < s) :
    annulusBump y s w =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [ball_mem_nhds y (sub_pos.mpr hs)] with x hx
  have d : ‖x - y‖ < s - w := by simpa [mem_ball, dist_eq_norm] using hx
  apply annulusBump_zero y hw
  rw [abs_of_neg (by linarith)]
  linarith

theorem annulusBump_smooth (y : Phys) {s w : ℝ} (hw : 0 < w) (hs : w < s) :
    ContDiff ℝ ∞ (annulusBump y s w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = y
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (near_center y hw hs)
  · have hn : ContDiffAt ℝ ∞ (fun t : Phys => ‖t - y‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h)
    exact unitLineBump.contDiff.contDiffAt.comp x ((hn.sub contDiffAt_const).div_const w)

theorem annulusBump_support (y : Phys) {s w : ℝ} (hw : 0 < w) :
    tsupport (annulusBump y s w) ⊆ closedBall y (s+w) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra out
  have d : s+w < ‖x - y‖ := by simpa [mem_closedBall, dist_eq_norm] using out
  exact hx (annulusBump_zero y hw (by rw [abs_of_pos (by linarith)]; linarith))

/-- The gradient of the annulus bump is at most `C / w`, with one constant for every radius, width
and centre. -/
theorem annulusBump_gradient : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Phys) {s w : ℝ},
    0 < w → w < s → ∀ (x : Phys) (j : Fin 3),
    |w * axisDeriv (annulusBump y s w) j x| ≤ C := by
  have hc : Continuous (deriv (unitLineBump : ℝ → ℝ)) := (unitLineBump.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support unitLineBump.hasCompactSupport.deriv
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro y s w hw hs x j
  by_cases h : x = y
  · subst x
    have e := (near_center y hw hs).fderiv_eq (𝕜 := ℝ)
    simp [axisDeriv, e]
  · let g := fun t : Phys => ‖t - y‖ - s
    let v : Phys := EuclideanSpace.single j 1
    have dg : DifferentiableAt ℝ g x :=
      ((differentiableAt_id.sub_const y).norm ℝ (sub_ne_zero.mpr h)).sub_const s
    have lip : LipschitzWith 1 g := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa [g, Real.dist_eq, dist_eq_norm, one_mul] using abs_norm_sub_norm_le (a-y) (b-y)
    have dv : |fderiv ℝ g x v| ≤ 1 := by
      have op := norm_fderiv_le_of_lipschitz ℝ lip (x₀ := x)
      simpa [v, PiLp.norm_single, Real.norm_eq_abs] using
        ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right op (norm_nonneg v))
    have e : w * axisDeriv (annulusBump y s w) j x =
        deriv (unitLineBump : ℝ → ℝ) (g x / w) * fderiv ℝ g x v := by
      change w * fderiv ℝ ((unitLineBump : ℝ → ℝ) ∘ fun t => g t / w) x v = _
      have arg : HasFDerivAt (fun t => g t / w) (w⁻¹ • fderiv ℝ g x) x := by
        convert dg.hasFDerivAt.const_smul w⁻¹ using 1
        ext t
        simp [div_eq_inv_mul, smul_eq_mul]
      rw [((unitLineBump.contDiff (n := 1)).differentiable (by simp) _ |>.hasFDerivAt.comp x arg).fderiv,
        ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
      simp only [smul_apply, smul_eq_mul]
      field_simp
    rw [e, abs_mul]
    have hb : |deriv (unitLineBump : ℝ → ℝ) (g x / w)| ≤ |B| :=
      (by simpa [Real.norm_eq_abs] using hB (g x / w) : _ ≤ B) |>.trans (le_abs_self _)
    simpa using mul_le_mul hb dv (abs_nonneg _) (abs_nonneg _)

/-- The periodized annulus bump. On an embedded ball it has a single lift. -/
def bumpProfile (S : Lattice) (y : Phys) {s w : ℝ} (hw : 0 < w) (hs : w < s) :
    WeightedDerivatives.Profile S :=
  compactProfilePeriodization S (annulusBump_smooth y hw hs)
    ((isCompact_closedBall y (s+w)).of_isClosed_subset (isClosed_tsupport _)
      (annulusBump_support y hw))

/-- One minus the square of the profile. -/
def excise {S : Lattice} (P : WeightedDerivatives.Profile S) : WeightedDerivatives.Profile S where
  val := 1 - P.val * P.val
  d j := -(P.d j * P.val + P.val * P.d j)
  dd j := -((P.dd j * P.val + P.d j * P.d j) + (P.d j * P.d j + P.val * P.dd j))
  deriv j x t := by
    have h := (P.deriv j x t).mul (P.deriv j x t)
    exact h.const_sub 1 |>.congr_deriv (by simp)
  deriv₂ j x t := by
    have h := ((P.deriv₂ j x t).mul (P.deriv j x t)).add ((P.deriv j x t).mul (P.deriv₂ j x t))
    exact h.neg

theorem excise_range {S : Lattice} (P : WeightedDerivatives.Profile S) (θ : Cell)
    (hr : 0 ≤ P.val θ ∧ P.val θ ≤ 1) :
    0 ≤ (excise P).val θ ∧ (excise P).val θ ≤ 1 := by
  change 0 ≤ 1 - P.val θ * P.val θ ∧ 1 - P.val θ * P.val θ ≤ 1
  constructor
  · exact sub_nonneg.mpr (by simpa using mul_le_mul hr.2 hr.2 hr.1 zero_le_one)
  · nlinarith [sq_nonneg (P.val θ)]

theorem excise_kinetic_le {S : Lattice} (P : WeightedDerivatives.Profile S) (θ : Cell) (j : Fin 3)
    {w C : ℝ} (hr : 0 ≤ P.val θ ∧ P.val θ ≤ 1)
    (hgrad : |w * P.d j θ| ≤ C) :
    (w * (excise P).d j θ)^2 ≤ 4*C^2 * (1 - ((excise P).val θ)^2) := by
  let v := P.val θ
  have hv : v^2 ≤ 1 := (sq_le_one_iff₀ hr.1).2 hr.2
  have hc : (w * P.d j θ)^2 ≤ C^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgrad 2
  change (w * -(P.d j θ * v + v * P.d j θ))^2 ≤ 4*C^2*(1 - (1-v*v)^2)
  calc
    _ = 4 * v^2 * (w * P.d j θ)^2 := by ring
    _ ≤ 4 * v^2 * C^2 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg v)) (sub_nonneg.mpr hv)]

/-- The values and the gradient of the periodized annulus bump in the chart. -/
theorem bumpProfile_chart (S : Lattice) (y : Phys) {s w b : ℝ} (hw : 0 < w) (hs : w < s)
    (pad : s+w ≤ b) (L : Cell → Phys)
    (left : ∀ x ∈ closedBall y b, L (greenProjection S x) = x) (θ : Cell) (j : Fin 3) :
    let P := bumpProfile S y hw hs
    P.val θ = (greenProjection S '' closedBall y b).indicator (fun t => annulusBump y s w (L t)) θ ∧
    P.d j θ = (greenProjection S '' closedBall y b).indicator
      (fun t => axisDeriv (annulusBump y s w) j (L t)) θ := by
  have compact := (isCompact_closedBall y (s+w)).of_isClosed_subset (isClosed_tsupport _)
    (annulusBump_support y hw (s := s))
  have e := compactProfile_chart S (annulusBump_smooth y hw hs) compact L left
    ((annulusBump_support y hw).trans (closedBall_subset_closedBall pad)) θ j
  exact ⟨e.1, e.2.1⟩

/-- The squared gradient of the cutoff `H` that vanishes on an annulus of half-width `w` is at most
a constant times `(1 - H²) / w²`. -/
theorem shell_kinetic_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Lattice) (y : Phys) {s w b : ℝ}
    (hw : 0 < w) (hs : w < s), s+w ≤ b → ∀ (L : Cell → Phys),
    (∀ x ∈ closedBall y b, L (greenProjection S x) = x) → ∀ θ,
    let H := excise (bumpProfile S y hw hs)
    0 ≤ H.val θ ∧ H.val θ ≤ 1 ∧
    (∑ j, (w * H.d j θ)^2) ≤ C * (1 - (H.val θ)^2) := by
  obtain ⟨B, hB, grad⟩ := annulusBump_gradient
  refine ⟨12*B^2, by positivity, ?_⟩
  intro S y s w b hw hs pad L left θ H
  let P := bumpProfile S y hw hs
  have chart := bumpProfile_chart S y hw hs pad L left θ
  have ran : 0 ≤ P.val θ ∧ P.val θ ≤ 1 := by
    rw [(chart 0).1]
    by_cases h : θ ∈ greenProjection S '' closedBall y b
    · rw [indicator_of_mem h]
      exact annulusBump_range _ _ _ _
    · simp [indicator_of_notMem h]
  obtain ⟨h0,h1⟩ := excise_range P θ ran
  refine ⟨h0,h1,?_⟩
  have bound (j : Fin 3) : |w * P.d j θ| ≤ B := by
    rw [(chart j).2]
    by_cases h : θ ∈ greenProjection S '' closedBall y b
    · rw [indicator_of_mem h]
      exact grad y hw hs (L θ) j
    · simpa [indicator_of_notMem h] using hB
  calc
    _ ≤ ∑ _j : Fin 3, 4*B^2*(1-(H.val θ)^2) :=
      Finset.sum_le_sum fun j _ => excise_kinetic_le P θ j ran (bound j)
    _ = _ := by simp; ring

end ThermalCrystals.Ground.ShellExcision
