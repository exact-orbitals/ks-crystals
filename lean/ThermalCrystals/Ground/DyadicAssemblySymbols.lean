import ThermalCrystals.Ground.DyadicAssemblyShells

/-! # Homogeneous coefficients of the Cartesian derivatives of a radial function -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace ThermalCrystals.Ground.DyadicAssembly

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A scalar coefficient of degree −k in the Cartesian derivative of a radial profile. -/
structure Symbol (n k : ℕ) where
  val : Space n → ℝ
  smooth : ContDiffOn ℝ ∞ val ({0}ᶜ : Set (Space n))
  scale : ∀ {a : ℝ}, 0 < a → ∀ x, val (a • x) = (a⁻¹)^k * val x

namespace Symbol
variable {n k : ℕ}

def one (n : ℕ) : Symbol n 0 where
  val := fun _ => 1
  smooth := contDiffOn_const
  scale := by simp

/-- Differentiate the scalar coefficient in the selected coordinate. -/
def coordinateDerivative (A : Symbol n k) (i : Fin n) : Symbol n (k+1) where
  val x := fderiv ℝ A.val x (EuclideanSpace.single i 1)
  smooth := (A.smooth.fderiv_of_isOpen isClosed_singleton.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  scale := by
    intro a ha x
    have hfun : (fun z => A.val (a • z)) = (a⁻¹)^k • A.val := funext (A.scale ha)
    have h := congrArg (fun f : Space n → ℝ => fderiv ℝ f x) hfun
    rw [fderiv_comp_smul,fderiv_const_smul_field,Pi.smul_apply] at h
    have e := congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h
    change a * fderiv ℝ A.val (a • x) (EuclideanSpace.single i 1) =
      (a⁻¹)^k * fderiv ℝ A.val x (EuclideanSpace.single i 1) at e
    rw [← mul_left_cancel_iff_of_pos ha, ← mul_assoc, pow_succ]
    rw [show a * (a⁻¹^k * a⁻¹) = a⁻¹^k by field_simp]
    exact e

/-- When the derivative lands on the radial profile, its Euler derivative picks up xᵢ/r². -/
def radial (A : Symbol n k) (i : Fin n) : Symbol n (k+1) where
  val x := A.val x * (x i / ‖x‖^2)
  smooth := A.smooth.mul (((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff.contDiffOn).div
    (contDiff_norm_sq ℝ).contDiffOn (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  scale := by
    intro a ha x
    rw [A.scale ha, norm_smul, Real.norm_of_nonneg ha.le]
    change a⁻¹^k * A.val x * ((a * x i) / (a * ‖x‖)^2) = _
    rw [mul_pow,div_eq_mul_inv, mul_inv_rev, inv_pow, pow_succ]
    have cancel : a * a⁻¹^2 = a⁻¹ := by field_simp
    calc
      _ = (a*a⁻¹^2) * (a⁻¹^k * A.val x * x i * (‖x‖^2)⁻¹) := by ring
      _ = _ := by rw [cancel]; ring

/-- Every Cartesian coefficient is bounded on a shell by the inverse k-th power
of its physical radius, with a constant independent of the shell index. -/
theorem shell_bound (A : Symbol n k) :
    ∃ C ≥ (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ m (x : Space n), x ∈ dyadicShell n R m →
      |A.val x| ≤ C * (dyadicShellRadius R m)⁻¹^k := by
  have hs : sphere (0:Space n) 1 ⊆ ({0}ᶜ : Set (Space n)) := by
    intro x hx hz
    rw [Set.mem_singleton_iff] at hz
    simp [hz] at hx
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Space n) 1).bddAbove_image (A.smooth.continuousOn.abs.mono hs)
  refine ⟨max 0 B * 2^k,by positivity,?_⟩
  intro R hR m x hx
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  have hhalf : t/2 ≤ ‖x‖ := by simpa only [dyadicShellRadius_succ,t] using hx.1
  have hr : 0 < ‖x‖ := (half_pos ht).trans_le hhalf
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0:Space n) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_cancel₀ hr.ne']
  have eqx : x = ‖x‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hi : ‖x‖⁻¹ ≤ 2*t⁻¹ := by
    rw [show 2*t⁻¹ = (t/2)⁻¹ by field_simp]
    exact inv_anti₀ (half_pos ht) hhalf
  calc
    |A.val x| = |‖x‖⁻¹^k * A.val u| := congrArg abs ((congrArg A.val eqx).trans (A.scale hr u))
    _ ≤ (2*t⁻¹)^k * max 0 B := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_pos.mpr hr).le _)]
      exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hr).le hi _) ((hB (mem_image_of_mem _ hu)).trans (le_max_right 0 B))
        (abs_nonneg _) (pow_nonneg (by positivity) _)
    _ = _ := by rw [mul_pow]; ring

theorem measurable (A : Symbol n k) : Measurable A.val := by
  exact measurable_of_continuousOn_compl_singleton (0 : Space n) A.smooth.continuousOn

end Symbol
end ThermalCrystals.Ground.DyadicAssembly
