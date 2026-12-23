module

public import ThermalCrystals.Ground.TagCoordinates

/-! # The coordinate derivatives of a smooth function

The derivatives of a smooth function along words of directions do not depend on the order of the
letters. After a linear map of the coordinates and a bounded operator on the values they form a
`SmoothFamily` (`SmoothFamily.of_contDiffOn`). -/

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {P E V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of `F` along a word of the directions `d`. -/
def wordDerivative (d : Fin n → P) (F : P → E) : List (Fin n) → P → E
  | [] => F
  | i :: l => fun y => fderiv ℝ (wordDerivative d F l) y (d i)

section Word

variable {d : Fin n → P} {F : P → E} {W : Set P}

private theorem along_comm (openW : IsOpen W) {f : P → E} (smooth : ContDiffOn ℝ ∞ f W) (a b : P)
    {y : P} (hy : y ∈ W) :
    fderiv ℝ (fun y => fderiv ℝ f y b) y a = fderiv ℝ (fun y => fderiv ℝ f y a) y b := by
  have at_y := smooth.contDiffAt (openW.mem_nhds hy)
  have second : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (at_y.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have value (a b : P) :
      fderiv ℝ (fun y => fderiv ℝ f y b) y a = fderiv ℝ (fderiv ℝ f) y a b := by
    rw [fderiv_clm_apply second (differentiableAt_const _), fderiv_fun_const]
    simp
  have symm : IsSymmSndFDerivAt ℝ f y := at_y.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [value, value]
  exact symm.eq _ _

theorem wordDerivative_smooth (openW : IsOpen W) (smooth : ContDiffOn ℝ ∞ F W) (l : List (Fin n)) :
    ContDiffOn ℝ ∞ (wordDerivative d F l) W := by
  induction l with
  | nil => exact smooth
  | cons i l ih => exact (ih.fderiv_of_isOpen openW (by simp)).clm_apply contDiffOn_const

theorem wordDerivative_perm (openW : IsOpen W) (smooth : ContDiffOn ℝ ∞ F W) {l l' : List (Fin n)}
    (p : l.Perm l') : ∀ y ∈ W, wordDerivative d F l y = wordDerivative d F l' y := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons i _ ih =>
    intro y hy
    have same : wordDerivative d F _ =ᶠ[𝓝 y] wordDerivative d F _ :=
      Filter.mem_of_superset (openW.mem_nhds hy) ih
    simp only [wordDerivative, same.fderiv_eq]
  | swap i j l =>
    exact fun y hy => along_comm openW (wordDerivative_smooth openW smooth l) (d j) (d i) hy
  | trans _ _ ih ih' => exact fun y hy => (ih y hy).trans (ih' y hy)

/-- A derivative along a word is a value of the iterated derivative. -/
theorem wordDerivative_eq (openW : IsOpen W) (smooth : ContDiffOn ℝ ∞ F W) (l : List (Fin n)) :
    ∀ y ∈ W, wordDerivative d F l y = iteratedFDeriv ℝ l.length F y fun k => d (l.get k) := by
  induction l with
  | nil => exact fun y _ => (iteratedFDeriv_zero_apply _).symm
  | cons i l ih =>
    intro y hy
    have same : wordDerivative d F l =ᶠ[𝓝 y]
        fun y => iteratedFDeriv ℝ l.length F y fun k => d (l.get k) :=
      Filter.mem_of_superset (openW.mem_nhds hy) ih
    have diff : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length F) y :=
      ((smooth.contDiffAt (openW.mem_nhds hy)).iteratedFDeriv_right (m := 1)
        (by exact_mod_cast le_top)).differentiableAt (by simp)
    have h := (diff.hasFDerivAt.continuousMultilinear_apply_const fun k => d (l.get k)).fderiv
    change fderiv ℝ (wordDerivative d F l) y (d i) = _
    rw [same.fderiv_eq, h]
    change _ = iteratedFDeriv ℝ (l.length + 1) F y _
    rw [iteratedFDeriv_succ_apply_left]
    rfl

end Word

/-- **The derivatives of a smooth function of the coordinates.** -/
theorem SmoothFamily.of_contDiffOn (A : Euclid n →L[ℝ] P) (T : E →L[ℝ] V) {F : P → E} {W : Set P}
    (openW : IsOpen W) (smooth : ContDiffOn ℝ ∞ F W) {U : Set (Euclid n)} (sub : ∀ z ∈ U, A z ∈ W)
    {N : ℕ} {C : ℝ} (bound : ∀ l : List (Fin n), l.length ≤ N → ∀ z ∈ U,
      ‖T (iteratedFDeriv ℝ l.length F (A z)
        fun k => A (EuclideanSpace.single (l.get k) (1:ℝ)))‖ ≤ C) :
    SmoothFamily U N C fun b z =>
      T (wordDerivative (fun i => A (EuclideanSpace.single i (1:ℝ))) F b.toList (A z)) where
  cont b _ := by
    have h := (wordDerivative_smooth (d := fun i => A (EuclideanSpace.single i (1:ℝ))) openW smooth
      b.toList).continuousOn
    exact T.continuous.comp_continuousOn (h.comp A.continuous.continuousOn sub)
  bound b hb z hz := by
    rw [wordDerivative_eq openW smooth _ _ (sub z hz)]
    exact bound b.toList (by rwa [Multiset.length_toList]) z hz
  deriv i b _ z hz := by
    have hW := openW.mem_nhds (sub z hz)
    set d : Fin n → P := fun i => A (EuclideanSpace.single i (1:ℝ))
    have perm : (i ::ₘ b).toList.Perm (i :: b.toList) := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]
    rw [wordDerivative_perm openW smooth perm _ (sub z hz)]
    have diff : HasFDerivAt (wordDerivative d F b.toList) _ (A z) :=
      (((wordDerivative_smooth openW smooth b.toList).contDiffAt hW).differentiableAt
        (by simp)).hasFDerivAt
    have line : HasDerivAt (fun t : ℝ => A (z + t • EuclideanSpace.single i (1:ℝ))) (d i) 0 := by
      have h : HasDerivAt (fun t : ℝ => A z + t • d i) ((1:ℝ) • d i) 0 :=
        ((hasDerivAt_id (0:ℝ)).smul_const (d i)).const_add (A z)
      simpa only [map_add, map_smul, one_smul] using h
    have at_zero : A (z + (0:ℝ) • EuclideanSpace.single i (1:ℝ)) = A z := by simp
    exact T.hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt 0 (by rw [at_zero]; exact diff) line)

end ThermalCrystals.Ground.LiftRegularity
