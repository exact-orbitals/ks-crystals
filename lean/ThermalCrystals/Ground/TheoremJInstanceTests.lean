import ThermalCrystals.Ground.TheoremJInstanceConvergent
import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHoleMask

/-!
# Theorem J (R-inst): Lipschitz multiplier tests

The second-tag increment and the pair increment of the frozen form pair act on an admissible
test `Θ` as a real multiplier `a(y; q)` that is Lipschitz in `y` on the support of `Θ` and
vanishes at `y = 0`. `exists_lipTest_vector` turns `y ↦ a(y; ·) Θ` into a test `t(y) ∈ K` that is
bounded and Lipschitz on all of `Phys` with one constant (a coordinate clamp `cubeRetract` of the
displacement and a value clamp of the multiplier), equal to `a(y; ·) Θ` on a ball, as needed by
`theoremJ_lipTest_convergent`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap

/-- The clamp of a real number to `[-w, w]`. -/
def clampAbs (w s : ℝ) : ℝ := max (-w) (min w s)

theorem clampAbs_lip (w s s' : ℝ) : |clampAbs w s - clampAbs w s'| ≤ |s - s'| := by
  unfold clampAbs
  rw [max_comm (-w), max_comm (-w)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_min_sub_min_le_max w s w s'
  simpa using h

theorem clampAbs_of_abs_le {w s : ℝ} (h : |s| ≤ w) : clampAbs w s = s := by
  unfold clampAbs
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clampAbs_le {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : |clampAbs w s| ≤ w := by
  unfold clampAbs
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clampAbs_zero {w : ℝ} (hw : 0 ≤ w) : clampAbs w 0 = 0 :=
  clampAbs_of_abs_le (s := 0) (by simpa using hw)

theorem abs_clampAbs_le_abs {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : |clampAbs w s| ≤ |s| := by
  have h := clampAbs_lip w s 0
  rwa [clampAbs_zero hw, sub_zero, sub_zero] at h

/-- The coordinatewise clamp of a physical vector to the cube of half-width `w`. -/
def cubeRetract (w : ℝ) (y : Phys) : Phys := WithLp.toLp 2 fun i => clampAbs w (y i)

theorem cubeRetract_apply (w : ℝ) (y : Phys) (i : Fin 3) : cubeRetract w y i = clampAbs w (y i) :=
  rfl

theorem norm_cubeRetract_sub_le (w : ℝ) (y y' : Phys) :
    ‖cubeRetract w y - cubeRetract w y'‖ ≤ ‖y - y'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [PiLp.sub_apply, cubeRetract_apply, Real.norm_eq_abs, sq_abs]
  have h := clampAbs_lip w (y i) (y' i)
  have h0 := abs_nonneg (clampAbs w (y i) - clampAbs w (y' i))
  nlinarith [abs_nonneg (y i - y' i), sq_abs (clampAbs w (y i) - clampAbs w (y' i)),
    sq_abs (y i - y' i)]

theorem cubeRetract_zero {w : ℝ} (hw : 0 ≤ w) : cubeRetract w 0 = 0 := by
  ext i
  rw [cubeRetract_apply]
  simp [clampAbs_zero hw]

theorem norm_cubeRetract_le {w : ℝ} (hw : 0 ≤ w) (y : Phys) : ‖cubeRetract w y‖ ≤ ‖y‖ := by
  simpa [cubeRetract_zero hw] using norm_cubeRetract_sub_le w y 0

theorem norm_cubeRetract_lt {w : ℝ} (hw : 0 < w) (y : Phys) : ‖cubeRetract w y‖ < 2 * w := by
  rw [EuclideanSpace.norm_eq]
  have hb : ∀ i, ‖cubeRetract w y i‖ ^ 2 ≤ w ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs, cubeRetract_apply]
    have h := abs_clampAbs_le hw.le (y i)
    nlinarith [abs_nonneg (clampAbs w (y i)), sq_abs (clampAbs w (y i))]
  have hs : ∑ i, ‖cubeRetract w y i‖ ^ 2 ≤ 3 * w ^ 2 := by
    calc _ ≤ ∑ _i : Fin 3, w ^ 2 := Finset.sum_le_sum fun i _ => hb i
      _ = 3 * w ^ 2 := by simp
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

theorem cubeRetract_of_norm_le {w : ℝ} {y : Phys} (hy : ‖y‖ ≤ w) : cubeRetract w y = y := by
  ext i
  rw [cubeRetract_apply, clampAbs_of_abs_le]
  have h := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at h
  linarith

/-- **Lipschitz multiplier tests.** -/
theorem exists_lipTest_vector {S : Lattice} {n : ℕ} {w C CΘ : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (a : Phys → ColumnIndex' n → ℝ) (ha : ∀ y, Measurable (a y)) (ha0 : ∀ p, a 0 p = 0)
    (Θ : ColumnSpace' S n) (hΘ : ‖Θ‖ ≤ CΘ)
    (hlip : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → ∀ y y', ‖y‖ < 2 * w → ‖y'‖ < 2 * w →
      |a y p - a y' p| ≤ C * ‖y - y'‖) :
    ∃ t : Phys → ColumnSpace' S n, (∀ y, ‖t y‖ ≤ C * CΘ * (2 * w)) ∧
      (∀ y y', ‖t y - t y'‖ ≤ C * CΘ * ‖y - y'‖) ∧ (∀ y, ‖t y‖ ≤ C * CΘ * ‖y‖) ∧
      ∀ y, ‖y‖ ≤ w → t y =ᵐ[columnMeasure' S n] fun p => (a y p : ℂ) * Θ p := by
  have hΘ0 : 0 ≤ CΘ := (norm_nonneg _).trans hΘ
  let B := C * (2 * w)
  have hB : 0 ≤ B := by positivity
  let m : Phys → ColumnIndex' n → ℝ := fun y p => clampAbs B (a (cubeRetract w y) p)
  have hm : ∀ y, Measurable (m y) := fun y =>
    measurable_const.max (measurable_const.min (ha _))
  have hmB : ∀ y p, |m y p| ≤ B := fun y p => abs_clampAbs_le hB _
  let t : Phys → ColumnSpace' S n := fun y => spectatorMul' S n (m y) Θ
  have ht : ∀ y, t y =ᵐ[columnMeasure' S n] fun p => (m y p : ℂ) * Θ p :=
    fun y => spectatorMul'_coe (hm y) (hmB y) Θ
  -- pointwise bound on the good set
  have hgood : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → ∀ y y',
      |m y p - m y' p| ≤ C * ‖y - y'‖ ∧ |m y p| ≤ C * min ‖y‖ (2 * w) := by
    filter_upwards [hlip] with p hp hne y y'
    have h1 := hp hne
    have hr : ∀ y, ‖cubeRetract w y‖ < 2 * w := norm_cubeRetract_lt hw
    have h0 : ‖(0 : Phys)‖ < 2 * w := by simp; linarith
    refine ⟨(clampAbs_lip _ _ _).trans ((h1 _ _ (hr y) (hr y')).trans ?_), ?_⟩
    · exact mul_le_mul_of_nonneg_left (norm_cubeRetract_sub_le w y y') hC
    · refine (abs_clampAbs_le_abs hB _).trans ?_
      have h2 := h1 (cubeRetract w y) 0 (hr y) h0
      rw [ha0, sub_zero, sub_zero] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (le_min (norm_cubeRetract_le hw.le y)
        (hr y).le) hC)
  have hpt : ∀ {c : ℝ} {v : ColumnSpace' S n} (f : ColumnIndex' n → ℝ), 0 ≤ c →
      v =ᵐ[columnMeasure' S n] (fun p => (f p : ℂ) * Θ p) →
      (∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → |f p| ≤ c) → ‖v‖ ≤ c * CΘ := by
    intro c v f hc0 hv hf
    have hc : ∀ᵐ p ∂columnMeasure' S n, ‖v p‖ ≤ c * ‖Θ p‖ := by
      filter_upwards [hv, hf] with p h1 h2
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h0 : Θ p = 0
      · rw [h0]; simp
      · exact mul_le_mul_of_nonneg_right (h2 h0) (norm_nonneg _)
    exact (Lp.norm_le_mul_norm_of_ae_le_mul hc).trans (mul_le_mul_of_nonneg_left hΘ hc0)
  refine ⟨t, fun y => ?_, fun y y' => ?_, fun y => ?_, fun y hy => ?_⟩
  · have h := hpt (c := C * (2 * w)) (m y) hB (ht y) (by
      filter_upwards [hgood] with p hp hne
      exact (hp hne y y).2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC))
    linarith [show C * (2 * w) * CΘ = C * CΘ * (2 * w) by ring]
  · have hsub : t y - t y' =ᵐ[columnMeasure' S n]
        fun p => ((m y p - m y' p : ℝ) : ℂ) * Θ p := by
      filter_upwards [Lp.coeFn_sub (t y) (t y'), ht y, ht y'] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      push_cast
      ring
    have h := hpt (c := C * ‖y - y'‖) _ (by positivity) hsub (by
      filter_upwards [hgood] with p hp hne
      exact (hp hne y y').1)
    linarith [show C * ‖y - y'‖ * CΘ = C * CΘ * ‖y - y'‖ by ring]
  · have h := hpt (c := C * ‖y‖) (m y) (by positivity) (ht y) (by
      filter_upwards [hgood] with p hp hne
      exact (hp hne y y).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC))
    linarith [show C * ‖y‖ * CΘ = C * CΘ * ‖y‖ by ring]
  · filter_upwards [ht y, hlip] with p h1 h2
    rw [h1]
    by_cases h0 : Θ p = 0
    · rw [h0, mul_zero, mul_zero]
    · have hy2 : ‖y‖ < 2 * w := by linarith
      have h3 := h2 h0 y 0 hy2 (by simp; linarith)
      rw [ha0, sub_zero, sub_zero] at h3
      have e : m y p = a y p := by
        show clampAbs B (a (cubeRetract w y) p) = a y p
        rw [cubeRetract_of_norm_le hy]
        refine clampAbs_of_abs_le (h3.trans ?_)
        show C * ‖y‖ ≤ C * (2 * w)
        exact mul_le_mul_of_nonneg_left (by linarith) hC
      rw [e]

end ThermalCrystals.Ground
