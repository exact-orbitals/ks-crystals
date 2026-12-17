import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceValue
import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDrift
import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit

/-! The exact correction mass at one squared test. An arbitrary test
slot has a well-defined charge. Only an admissible slot uses the
uniform, independently proved five-action estimate. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def physicalTestMass (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ) : ℝ :=
  ∫ x : Phys, ‖(a ‖x‖) • J (v x)‖^2

def PhysicalSquareTest (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ)
    (t : ProductChartGraph 3 F H) : Prop :=
  ⇑t.1 =ᵐ[μ] fun x => (a ‖x‖)^2 • J (J (v x))

/-- The ratio is independent of the auxiliary gradient of the chosen
test for a supported value action. Both an empty test class and a zero
target give zero. -/
def physicalTestYd (L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ t : ProductChartGraph 3 F H, PhysicalSquareTest J v a t then
    (‖L h.choose‖ / Real.sqrt (physicalTestMass J v a))^2 else 0

theorem physicalTestYd_nonneg (L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ) : 0 ≤ physicalTestYd L J v a := by
  unfold physicalTestYd
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem physical_square_zero (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ)
    (mem : MemLp (fun x : Phys => a ‖x‖) ⊤ μ) (t : ProductChartGraph 3 F H)
    (test : PhysicalSquareTest J v a t) (hz : Real.sqrt (physicalTestMass J v a) = 0) :
    t.1 = 0 := by
  have m : MemLp (fun x : Phys => a ‖x‖ • J (v x)) 2 μ :=
    mem.smul (r := 2) (J.comp_memLp v)
  let u := m.toLp _
  have read : ⇑u =ᵐ[μ] fun x => a ‖x‖ • J (v x) := m.coeFn_toLp
  have eq : physicalTestMass J v a = ‖u‖^2 := by
    rw [← DifferenceQuotientLimit.integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [read] with x hx
    rw [hx]
  rw [eq, Real.sqrt_sq (norm_nonneg _)] at hz
  rw [norm_eq_zero.mp hz] at read
  unfold PhysicalSquareTest at test
  apply Lp.ext
  filter_upwards [test, read, Lp.coeFn_zero F 2 μ] with x hx hu h0
  have z : (0 : Lp F 2 μ) x = 0 := h0
  have zero : a ‖x‖ • J (v x) = 0 := hu.symm.trans z
  rw [hx, z, pow_two, mul_smul, ← J.map_smul_of_tower, zero, map_zero, smul_zero]

/-- This proves the all-slots field of YPadData with coefficient 1.
It gives no uniform upper bound on Yd. -/
theorem physicalTestYd_pays {U : Set Phys} (L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (value : PhysicalValueAction U L) (J : F →L[ℂ] F) (v : Lp F 2 μ)
    (a : ℝ → ℝ) (mem : MemLp (fun x : Phys => a ‖x‖) ⊤ μ)
    (out : ∀ x : Phys, x ∉ U → a ‖x‖ = 0) (t : ProductChartGraph 3 F H)
    (test : PhysicalSquareTest J v a t) :
    ‖L t‖ ≤ 1 * Real.sqrt (physicalTestMass J v a) * Real.sqrt (physicalTestYd L J v a) := by
  classical
  have ex : ∃ p : ProductChartGraph 3 F H, PhysicalSquareTest J v a p := ⟨t, test⟩
  have off : ∀ᵐ x ∂μ, x ∉ U → t.1 x = 0 := by
    unfold PhysicalSquareTest at test
    filter_upwards [test] with x hx outside
    rw [hx, out x outside]
    simp
  rw [one_mul]
  by_cases hz : Real.sqrt (physicalTestMass J v a) = 0
  · have zero := physical_square_zero J v a mem t test hz
    have same : L t = L 0 := value t 0 off zero
    rw [same, map_zero, norm_zero, hz, zero_mul]
  · have eq : t.1 = ex.choose.1 := by
      apply Lp.ext
      exact Filter.EventuallyEq.trans test (Filter.EventuallyEq.symm ex.choose_spec)
    unfold physicalTestYd
    rw [dif_pos ex, value t ex.choose off eq,
      Real.sqrt_sq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)), mul_div_cancel₀ _ hz]

/-- A bound at the one prescribed test value pays the exact mass.
The constant on the right must come from the actual sources. -/
theorem physicalTestYd_le (L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (J : F →L[ℂ] F) (v : Lp F 2 μ) (a : ℝ → ℝ) {M Y : ℝ} (hy : 0 ≤ Y)
    (paid : ∀ t : ProductChartGraph 3 F H, PhysicalSquareTest J v a t →
      ‖L t‖ ≤ M * Real.sqrt (physicalTestMass J v a) * Real.sqrt Y) :
    physicalTestYd L J v a ≤ M^2 * Y := by
  classical
  unfold physicalTestYd
  split
  next h =>
    by_cases hz : Real.sqrt (physicalTestMass J v a) = 0
    · rw [hz, div_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) hy
    have pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    have bound := (div_le_iff₀ pos).mpr ((paid h.choose h.choose_spec).trans_eq
      (mul_right_comm M (Real.sqrt (physicalTestMass J v a)) (Real.sqrt Y)))
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) pos.le) bound 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hy])
  next => exact mul_nonneg (sq_nonneg _) hy

end ThermalCrystals.Ground.ColumnEngine
