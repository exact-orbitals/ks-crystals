import ThermalCrystals.BoxSlaterSpin

/-! Fixed spin counts for the concrete sine-mode Slater trial. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- The first block occupies spin false and the second spin true. -/
def boxSpinOrbitals {p q : ℕ} (a L : Fin 3 → ℝ)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) :
    Fin (p + q) → ((Fin 3 → ℝ) × Bool) → ℝ :=
  Fin.addCases (fun i => boxSpinRow false (boxTensorSine a L (ku i)))
    (fun i => boxSpinRow true (boxTensorSine a L (kd i)))

theorem boxSpinOrbitals_measurable {p q : ℕ} (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) (i : Fin (p + q)) :
    Measurable (boxSpinOrbitals a L ku kd i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [boxSpinOrbitals, Fin.addCases_left]
    exact boxSpinRow_measurable _ (boxTensorSine_measurable a L hL (ku j))
  · simp only [boxSpinOrbitals, Fin.addCases_right]
    exact boxSpinRow_measurable _ (boxTensorSine_measurable a L hL (kd j))

theorem boxSpinOrbitals_memLp {p q : ℕ} (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) (i : Fin (p + q)) :
    MemLp (boxSpinOrbitals a L ku kd i) 2
      ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).prod Measure.count) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [boxSpinOrbitals, Fin.addCases_left]
    exact boxSpinRow_memLp _ _ (boxTensorSine_memLp a L hL (ku j))
      (boxTensorSine_measurable a L hL (ku j))
  · simp only [boxSpinOrbitals, Fin.addCases_right]
    exact boxSpinRow_memLp _ _ (boxTensorSine_memLp a L hL (kd j))
      (boxTensorSine_measurable a L hL (kd j))

/-- Only same-spin mode labels must be distinct; opposite spins may use the
same spatial mode, as in the double-occupation probe. -/
theorem boxSpinOrbitals_orthonormal {p q : ℕ} (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ)
    (hku : Function.Injective ku) (hkd : Function.Injective kd) :
    ∀ i j, (∫ z, boxSpinOrbitals a L ku kd i z * boxSpinOrbitals a L ku kd j z
      ∂(Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).prod Measure.count) =
      if i = j then 1 else 0 := by
  have hint (k l : Fin 3 → ℕ) : Integrable
      (fun x => boxTensorSine a L k x * boxTensorSine a L l x)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) :=
    (boxTensorSine_memLp a L hL k).integrable_mul (boxTensorSine_memLp a L hL l)
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [boxSpinOrbitals, boxSpinRow_inner, hint, boxTensorSine_orthonormal a L hL, hku.eq_iff]
  · simp [boxSpinOrbitals, boxSpinRow_inner, hint]
    intro he
    have hv := congrArg Fin.val he
    simp at hv
    omega
  · simp [boxSpinOrbitals, boxSpinRow_inner, hint]
    intro he
    have hv := congrArg Fin.val he
    simp at hv
    omega
  · simpa [boxSpinOrbitals, boxSpinRow_inner, hint, boxTensorSine_orthonormal a L hL, hkd.eq_iff]

/-- Actual Slater normalization for the concrete spatial and spin orbitals. -/
theorem boxSpinSlater_normalized {p q : ℕ} (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ)
    (hku : Function.Injective ku) (hkd : Function.Injective kd) :
    (∫ x : Fin (p + q) → ((Fin 3 → ℝ) × Bool), boxSlater (boxSpinOrbitals a L ku kd) x ^ 2
      ∂Measure.pi (fun _ =>
        (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).prod Measure.count)) = 1 := by
  exact boxSlater_normalized _ _ (boxSpinOrbitals_memLp a L hL ku kd)
    (boxSpinOrbitals_orthonormal a L hL ku kd hku hkd)

/-- The spin-summed orbital density obeys the box-dependent linear bound. -/
theorem boxSpinOrbitals_density_le {p q : ℕ} (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    (∑ i, (boxSpinOrbitals a L ku kd i (x, false) ^ 2 +
      boxSpinOrbitals a L ku kd i (x, true) ^ 2)) ≤
      (8 / (∏ j, L j)) * (p + q) := by
  have hi (i : Fin (p + q)) : (boxSpinOrbitals a L ku kd i (x, false) ^ 2 +
      boxSpinOrbitals a L ku kd i (x, true) ^ 2) ≤ 8 / (∏ j, L j) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [boxSpinOrbitals, boxSpinRow] using boxTensorSine_sq_le a L hL (ku j) x
    · simpa [boxSpinOrbitals, boxSpinRow] using boxTensorSine_sq_le a L hL (kd j) x
  calc
    _ ≤ ∑ _i : Fin (p + q), 8 / (∏ j, L j) := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp; ring

end ThermalCrystals
