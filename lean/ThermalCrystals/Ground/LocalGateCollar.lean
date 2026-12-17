import ThermalCrystals.Ground.LocalGateTests

/-! Exact exterior admissibility on the whole propagation collar. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace ThermalCrystals.Ground.LocalGate
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n l : ℕ} {X Y : Cell} {s K d : ℝ} {f : Fin 2 → Rep n}

/-- For every positive mask width b up to 4s/ℓ, including s/ℓ and s/(2ℓ),
the entire open set lies on the exact plateau. -/
theorem exact_plateau (hl : 1 ≤ l) (hs : 0 < s) {b : ℝ} (hb : 0 < b)
    (small : 2*b ≤ 8*s/(l:ℝ)) (p : ColumnIndex' n)
    (h : 0 < physical X Y s l K f p.2.2.2) : twoHoleSmooth X Y b n p = 1 := by
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  have lo : 1/2 ≤ twoHoleSmooth X Y (8*s/(l:ℝ)) n p := support X Y s l K f _ h.ne'
  have mem : p ∈ twoHoleSupport X Y (8*s/(l:ℝ)) n := by
    by_contra out
    have off : twoHoleSymbol X Y (8*s/(l:ℝ)) n p = 0 := by simp [twoHoleSymbol,out]
    rw [twoHoleSmooth_eq_zero (by positivity) off] at lo
    norm_num at lo
  have pad : p ∈ twoHoleSupport X Y (2*b) n := fun i =>
    ⟨(mul_le_mul_of_nonneg_left small (by norm_num)).trans (mem i).1,
     (mul_le_mul_of_nonneg_left small (by norm_num)).trans (mem i).2⟩
  apply twoHoleSmooth_eq_one hb
  simp [twoHoleSymbol,pad]

/-- No domain is inferred from support alone. Keep the original form vector's
antisymmetry, H¹ slices and kinetic summability and transfer only its exterior. -/
theorem admissible (hl : 1 ≤ l) (hs : 0 < s) {b : ℝ} (hb : 0 < b)
    (small : 2*b ≤ 8*s/(l:ℝ)) {v : ColumnSpace' S n} {δ : ℝ}
    (dom : TwoHoleFormDomain X Y δ v)
    (hv : ∀ᵐ p ∂columnMeasure' S n, v p ≠ 0 → 0 < physical X Y s l K f p.2.2.2) :
    twoHoleSmoothMask S n X Y b v = v ∧ TwoHoleFormDomain X Y b v := by
  have fix : twoHoleSmoothMask S n X Y b v = v := by
    apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S n X Y b v,hv] with p hp h
    rw [hp]
    by_cases hz : v p = 0
    · rw [hz,mul_zero]
    rw [exact_plateau hl hs hb small p (h hz),Complex.ofReal_one,one_mul]
  have ext := twoHoleSmoothMask_exterior S n X Y hb v
  rw [fix] at ext
  exact ⟨fix,dom.fermion,dom.memH1,dom.kin_summable,ext⟩

end ThermalCrystals.Ground.LocalGate
