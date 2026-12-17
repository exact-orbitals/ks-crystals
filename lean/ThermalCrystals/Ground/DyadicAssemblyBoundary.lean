import ThermalCrystals.Ground.DyadicAssemblyRates

/-! # Sharp L¹ boundary estimates in every positive Euclidean dimension -/

noncomputable section
open MeasureTheory Set Metric Filter Module
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.DyadicAssembly

variable {n : ℕ} {R e : ℝ} {H : Type*} [NormedAddCommGroup H]

private theorem shell_volume_le (m : ℕ) (hR : 0 < R) :
    volume (dyadicShell n R m) ≤ ENNReal.ofReal
      (volume.real (closedBall (0 : Space n) 1) * (dyadicShellRadius R m)^(n:ℝ)) := by
  have sub : dyadicShell n R m ⊆ closedBall 0 (dyadicShellRadius R m) :=
    fun _ hx => mem_closedBall_zero_iff.mpr hx.2
  apply (measure_mono sub).trans_eq
  rw [Measure.addHaar_closedBall' volume _ (dyadicShellRadius_pos hR m).le,
    finrank_euclideanSpace_fin,Real.rpow_natCast,ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal (measure_closedBall_lt_top.ne), mul_comm]

/-- Cauchy–Schwarz with the true physical shell measure gives an additional half dimension
in the boundary flux. -/
theorem ShellBound.shell_L1 {f : Space n → H} (h : ShellBound R e f) (hR : 0 < R) :
    ∃ B ≥ (0:ℝ), ∀ m, ∫⁻ x in dyadicShell n R m, ‖f x‖ₑ ≤
      ENNReal.ofReal (B*(dyadicShellRadius R m)^((e+n)/2)) := by
  obtain ⟨C,hC,cap⟩ := h.bound
  let V := volume.real (closedBall (0 : Space n) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C^(1/2:ℝ)*V^(1/2:ℝ), by positivity,fun m => ?_⟩
  let D := dyadicShell n R m
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  have mf := h.meas.mono_measure (Measure.restrict_mono (dyadicShell_subset_closedBall n hR m) le_rfl)
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict D) Real.HolderConjugate.two_two
    mf.eNorm (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply,mul_one,ENNReal.rpow_two,one_pow,lintegral_const,
    one_mul,Measure.restrict_apply_univ] at cs
  have b := mul_le_mul' (ENNReal.rpow_le_rpow (cap m) (by norm_num : 0 ≤ 1/(2:ℝ)))
    (ENNReal.rpow_le_rpow (shell_volume_le (n := n) m hR) (by norm_num : 0 ≤ 1/(2:ℝ)))
  apply cs.trans (b.trans_eq ?_)
  change ENNReal.ofReal (C*t^e)^(1/(2:ℝ)) * ENNReal.ofReal (V*t^(n:ℝ))^(1/(2:ℝ)) = _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity),Real.mul_rpow hC (Real.rpow_nonneg ht.le _),
      Real.mul_rpow hV (Real.rpow_nonneg ht.le _),← Real.rpow_mul ht.le,← Real.rpow_mul ht.le]
  apply congrArg ENNReal.ofReal
  change _ = _*t^((e+n)/2)
  rw [show (e+(n:ℝ))/2=e*(1/2)+(n:ℝ)*(1/2) by ring, Real.rpow_add ht]
  ring

variable [NormedSpace ℝ H]

/-- Uniform control of pairing on a dyadic shell with a multiplier bounded by A/t.
The exponent is n+γ−a for the boundary term in a derivative of order a. -/
theorem ShellBound.boundary_integral {f : Space n → H} (h : ShellBound R e f)
    (hR : 0 < R) {A : ℝ} (hA : 0 ≤ A) {b : ℕ → Space n → ℝ}
    (supp : ∀ m x, x ∉ dyadicShell n R m → b m x = 0)
    (size : ∀ m x, |b m x| ≤ A / dyadicShellRadius R m) :
    ∃ C ≥ (0:ℝ), ∀ m, ‖∫ x, b m x • f x‖ ≤ C*(dyadicShellRadius R m)^((e+n)/2-1) := by
  obtain ⟨B,hB,cap⟩ := h.shell_L1 hR
  refine ⟨A*B,mul_nonneg hA hB,fun m => ?_⟩
  let D := dyadicShell n R m
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  have non : 0 ≤ A/t := div_nonneg hA ht.le
  have eq : (∫ x, b m x • f x) = ∫ x in D, b m x • f x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [supp m x hx]
  have le : ∫⁻ x in D, ‖b m x • f x‖ₑ ≤ ENNReal.ofReal (A/t) * ∫⁻ x in D, ‖f x‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ‖b m x • f x‖ₑ ≤ ENNReal.ofReal (A/t)*‖f x‖ₑ
    rw [eNorm_smul, ← ofReal_norm,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (size m x)) zero_le
  have hupper := (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict D) (fun x => b m x • f x)).trans
    (le.trans (mul_le_mul_of_nonneg_left (cap m) zero_le))
  rw [← ENNReal.ofReal_mul non,← ofReal_norm] at hupper
  rw [eq]
  calc
    _ ≤ A/t * (B*t^((e+n)/2)) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hupper
    _ = _ := by
      change _ = A*B * t^((e+n)/2-1)
      rw [Real.rpow_sub_one ht.ne']
      ring

end ThermalCrystals.Ground.DyadicAssembly
