import Common.Analysis.ProbeFree

/-! # Shared analysis lemmas: ProbeHarmonic

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems.ProbeHarmonic

open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems CoulombSystems.ProbeFree

/-- The harmonic trap `v(x) = |x|²/2`. -/
def vh (x : R3) : ℝ := ‖x‖ ^ 2 / 2

theorem clm_apply_eq_sum (x : R3) (L : R3 →L[ℝ] ℝ) :
    L x = ∑ i, x i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  simp [map_sum, map_smul]


theorem fderiv_sq_apply {ζ : R3 → ℝ} (hζ : Differentiable ℝ ζ) (x v : R3) :
    fderiv ℝ (fun y => ζ y ^ 2) x v = 2 * ζ x * ⟪gradient ζ x, v⟫_ℝ := by
  have h := ((hζ x).hasFDerivAt.mul (hζ x).hasFDerivAt)
  have he : (fun y => ζ y ^ 2) = fun y => ζ y * ζ y := funext fun y => pow_two _
  rw [he, show (fun y => ζ y * ζ y) = ζ * ζ from rfl, h.fderiv, inner_gradient_left]
  simp; ring


theorem norm_fderiv_eq (f : R3 → ℝ) (x : R3) : ‖fderiv ℝ f x‖ = ‖gradient f x‖ :=
  ((InnerProductSpace.toDual ℝ R3).symm.norm_map _).symm



/-- A smooth bump equal to `1` on the closed unit ball and supported in the ball of radius `2`. -/
def chi : ContDiffBump (0 : R3) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

/-- The cut-off `χ_k(x) = χ(x/(k+1))`. -/
def cut (k : ℕ) (x : R3) : ℝ := chi (((k : ℝ) + 1)⁻¹ • x)


end CoulombSystems.ProbeHarmonic
