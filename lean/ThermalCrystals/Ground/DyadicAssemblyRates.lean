import ThermalCrystals.Ground.DyadicAssemblySymbols

/-! # Squared shell norms of radial profiles and their Cartesian coefficients -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.DyadicAssembly

variable {n : ℕ} {R : ℝ} {H : Type*} [NormedAddCommGroup H]

/-- A measurable field with squared shell norm at most C t^e. -/
structure ShellBound (R e : ℝ) (f : Space n → H) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict (closedBall 0 R))
  bound : ∃ C ≥ (0:ℝ), ∀ m, ∫⁻ x in dyadicShell n R m, ‖f x‖ₑ^2 ≤
    ENNReal.ofReal (C*(dyadicShellRadius R m)^e)

theorem dyadicShell_subset_closedBall (n : ℕ) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    dyadicShell n R m ⊆ closedBall 0 R := by
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((hx.2).trans (mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))))

theorem ShellBound.memLp {e : ℝ} {f : Space n → H} (h : ShellBound R e f) (hn : 0 < n)
    (hR : 0 < R) (he : 0 < e) : MemLp f 2 (volume.restrict (closedBall 0 R)) := by
  obtain ⟨C,hC,cap⟩ := h.bound
  exact (memLp_two_iff_lintegral h.meas).2
    ((dyadic_lintegral_bound hn hR he hC _ cap).trans_lt ENNReal.ofReal_lt_top)

theorem ShellBound.zero (n : ℕ) (R e : ℝ) : ShellBound R e (0 : Space n → H) :=
  ⟨aestronglyMeasurable_const,0,le_rfl,by simp⟩

private theorem eNorm_sq_add_le (x y : H) :
    ‖x+y‖ₑ^2 ≤ (2:ℝ≥0∞)*(‖x‖ₑ^2+‖y‖ₑ^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have b : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal b

theorem ShellBound.add {e : ℝ} {f g : Space n → H} (hf : ShellBound R e f) (hg : ShellBound R e g)
    (hR : 0 < R) : ShellBound R e (f+g) := by
  obtain ⟨A,hA,capA⟩ := hf.bound
  obtain ⟨B,hB,capB⟩ := hg.bound
  refine ⟨hf.meas.add hg.meas,2*(A+B),by positivity,fun m => ?_⟩
  let D := dyadicShell n R m
  let t := dyadicShellRadius R m
  have ht : 0 ≤ t^e := Real.rpow_nonneg (dyadicShellRadius_pos hR m).le _
  have mf := hf.meas.mono_measure (Measure.restrict_mono (dyadicShell_subset_closedBall n hR m) le_rfl)
  have h2 : (∫⁻ x in D, ‖(f+g) x‖ₑ^2) ≤ (∫⁻ x in D, 2*(‖f x‖ₑ^2+‖g x‖ₑ^2)) :=
    lintegral_mono fun x => eNorm_sq_add_le (f x) (g x)
  refine h2.trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),lintegral_add_left' (mf.eNorm.pow_const 2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (capA m) (capB m)) (zero_le : (0:ℝ≥0∞) ≤ 2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hA ht) (mul_nonneg hB ht),← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1; ring

variable [NormedSpace ℝ H]

/-- Multiplication by any degree −k symbol lowers the shell energy exponent by exactly 2k. -/
theorem ShellBound.smul_of_shell_bound {e : ℝ} {k : ℕ} {f : Space n → H} (hf : ShellBound R e f)
    (hR : 0 < R) (a : Space n → ℝ) (ha : Measurable a) {B : ℝ} (hB : 0 ≤ B)
    (cap : ∀ m x, x ∈ dyadicShell n R m → |a x| ≤ B*(dyadicShellRadius R m)⁻¹^k) :
    ShellBound R (e-2*k) (fun x => a x • f x) := by
  obtain ⟨C,hC,cf⟩ := hf.bound
  refine ⟨ha.aestronglyMeasurable.smul hf.meas,B^2*C,by positivity,fun m => ?_⟩
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  have hb : 0 ≤ B*t⁻¹^k := mul_nonneg hB (pow_nonneg (inv_pos.mpr ht).le _)
  have h₁ : (∫⁻ x in dyadicShell n R m, ‖a x • f x‖ₑ^2) ≤
      ∫⁻ x in dyadicShell n R m, ENNReal.ofReal ((B*t⁻¹^k)^2)*‖f x‖ₑ^2 := by
    apply setLIntegral_mono' (measurableSet_dyadicShell n R m)
    intro x hx
    rw [eNorm_smul,mul_pow,← ofReal_norm (a x),Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (cap m x hx) 2)) zero_le
  refine h₁.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (cf m) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),Real.rpow_sub ht,Real.rpow_mul ht.le,Real.rpow_natCast,
    Real.rpow_two]
  congr 1
  change (B*t⁻¹^k)^2*(C*t^e) = B^2*C*(t^e/(t^2)^k)
  rw [inv_pow,← one_div, mul_div_assoc',div_pow,mul_one]
  field_simp [← pow_mul,ht.ne', mul_comm k 2]
  ring

theorem ShellBound.symbol {e : ℝ} {k : ℕ} {f : Space n → H} (hf : ShellBound R e f)
    (hR : 0 < R) (a : Symbol n k) : ShellBound R (e-2*k) (fun x => a.val x • f x) := by
  obtain ⟨B,hB,cap⟩ := a.shell_bound
  exact hf.smul_of_shell_bound hR a.val a.measurable hB (cap hR)

end ThermalCrystals.Ground.DyadicAssembly
