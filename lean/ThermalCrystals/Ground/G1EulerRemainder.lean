import ThermalCrystals.Ground.G1EulerRemainderStatements

/-! # Physical Taylor vanishing and the G1 log derivative budget -/

noncomputable section

open Set
open scoped ContDiff

namespace ThermalCrystals.Ground

private theorem iteratedDeriv_smooth_g1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv i hf

private theorem iteratedDeriv_hasDerivAt_g1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((iteratedDeriv_smooth_g1 hf i).differentiable (by simp) x).hasDerivAt

private theorem zeroJet_ordinary_g1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℕ} {R A : ℝ}
    (hA : 0 ≤ A) (hzero : ∀ i < m, iteratedDeriv i f 0 = 0)
    (hbound : ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv m f r| ≤ A) :
    ∀ j i : ℕ, i + j = m → ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv i f r| ≤ A * r ^ j := by
  intro j
  induction j with
  | zero =>
      intro i hi r hr
      have e : i = m := by omega
      subst i
      simpa using hbound r hr
  | succ j ih =>
      intro i hi r hr
      have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := 0) (b := r) (f := iteratedDeriv i f) (f' := iteratedDeriv (i + 1) f) (C := A * r ^ j)
        (fun x _ => (iteratedDeriv_hasDerivAt_g1 hf i x).hasDerivWithinAt)
        (fun x hx => (ih (i + 1) (by omega) x ⟨hx.1, hx.2.le.trans hr.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le j) hA))
        r (right_mem_Icc.2 hr.1)
      rw [hzero i (by omega), sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at h
      exact h

private def g1LogRow (f : ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  Real.exp s ^ i * iteratedDeriv i f (Real.exp s)

private theorem g1LogRow_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    ContDiff ℝ ∞ (g1LogRow f i) :=
  (Real.contDiff_exp.pow i).mul ((iteratedDeriv_smooth_g1 hf i).comp Real.contDiff_exp)

private theorem hasDerivAt_g1LogRow {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (s : ℝ) :
    HasDerivAt (g1LogRow f i) ((i : ℝ) * g1LogRow f i s + g1LogRow f (i + 1) s) s := by
  have hpow : HasDerivAt (fun x => Real.exp x ^ i) ((i : ℝ) * Real.exp s ^ i) s := by
    have hm : HasDerivAt (fun x : ℝ => (i : ℝ) * x) (i : ℝ) s := by
      simpa only [id, mul_one] using (hasDerivAt_id s).const_mul (i : ℝ)
    have hE : HasDerivAt (fun x => Real.exp ((i : ℝ) * x))
        (Real.exp ((i : ℝ) * s) * (i : ℝ)) s := (Real.hasDerivAt_exp _).comp s hm
    have e : (fun x => Real.exp x ^ i) = fun x => Real.exp ((i : ℝ) * x) :=
      funext fun x => (Real.exp_nat_mul x i).symm
    rw [e, ← Real.exp_nat_mul, mul_comm (i : ℝ)]
    exact hE
  have hp := hpow.mul ((iteratedDeriv_hasDerivAt_g1 hf i (Real.exp s)).comp s
    (Real.hasDerivAt_exp s))
  refine hp.congr_deriv ?_
  simp only [g1LogRow, Function.comp_apply, pow_succ]
  ring

private theorem g1_scaledRow_bound (m N : ℕ) {R A : ℝ} (hR : R ≤ 1) (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hzero : ∀ i < m, iteratedDeriv i f 0 = 0)
    (hbound : ∀ i ≤ max m N, ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv i f r| ≤ A)
    (i : ℕ) (hi : i ≤ N) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) R) :
    |g1LogRow f i (Real.log r)| ≤ A * r ^ m := by
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans hR
  have hrI : r ∈ Icc (0 : ℝ) R := ⟨hr0.le, hr.2⟩
  rw [g1LogRow, Real.exp_log hr0, abs_mul, abs_of_nonneg (pow_nonneg hr0.le i)]
  by_cases him : i ≤ m
  · have hb := zeroJet_ordinary_g1 hf hA hzero (hbound m (le_max_left _ _))
      (m - i) i (by omega) r hrI
    calc
      _ ≤ r ^ i * (A * r ^ (m - i)) := mul_le_mul_of_nonneg_left hb (pow_nonneg hr0.le i)
      _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le him]
  · exact (mul_le_mul_of_nonneg_left (hbound i (hi.trans (le_max_right _ _)) r hrI)
      (pow_nonneg hr0.le i)).trans (by
      rw [mul_comm (r ^ i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hA)

/-- Euler differentiation preserves the full Taylor vanishing order, including
when the number of Euler derivatives exceeds the radial vanishing order. -/
theorem g1_euler_remainder_holds : g1_euler_remainder_statement := by
  intro m N R A _ hR hA f hf hzero hbound j hj r hr
  let C : ℝ := (N : ℝ) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have aux : ∀ j i : ℕ, i + j ≤ N →
      |iteratedDeriv j (g1LogRow f i) (Real.log r)| ≤ C ^ j * A * r ^ m := by
    intro j
    induction j with
    | zero =>
        intro i hi
        simpa using g1_scaledRow_bound m N hR hA hf hzero hbound i (by omega) r hr
    | succ j ih =>
        intro i hi
        have he : deriv (g1LogRow f i) = (i : ℝ) • g1LogRow f i + g1LogRow f (i + 1) := by
          funext x
          exact (hasDerivAt_g1LogRow hf i x).deriv
        have hs₁ : ContDiffAt ℝ j (g1LogRow f i) (Real.log r) :=
          ((g1LogRow_smooth hf i).of_le (by simp)).contDiffAt
        have hs₂ : ContDiffAt ℝ j (g1LogRow f (i + 1)) (Real.log r) :=
          ((g1LogRow_smooth hf (i + 1)).of_le (by simp)).contDiffAt
        have hsi : ContDiffAt ℝ j ((i : ℝ) • g1LogRow f i) (Real.log r) := hs₁.const_smul (i : ℝ)
        rw [iteratedDeriv_succ', he, iteratedDeriv_add hsi hs₂,
          iteratedDeriv_const_smul hs₁ (i : ℝ)]
        simp only [smul_eq_mul]
        let b := C ^ j * A * r ^ m
        have hb : 0 ≤ b := mul_nonneg (mul_nonneg (pow_nonneg hC _) hA) (pow_nonneg hr.1.le _)
        calc
          _ ≤ |(i : ℝ) * iteratedDeriv j (g1LogRow f i) (Real.log r)| +
              |iteratedDeriv j (g1LogRow f (i + 1)) (Real.log r)| := abs_add_le _ _
          _ ≤ (i : ℝ) * b + b := by
            rw [abs_mul, Nat.abs_cast]
            exact add_le_add (mul_le_mul_of_nonneg_left (ih i (by omega)) (Nat.cast_nonneg _))
              (ih (i + 1) (by omega))
          _ = ((i : ℝ) + 1) * b := by ring
          _ ≤ C * b := by
            apply mul_le_mul_of_nonneg_right _ hb
            have hin : (i : ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
            dsimp [C]
            linarith
          _ = C ^ (j + 1) * A * r ^ m := by dsimp [b]; rw [pow_succ]; ring
  have e0 : g1LogRow f 0 = fun s => f (Real.exp s) := by
    funext s
    simp [g1LogRow]
  simpa only [e0, C] using aux j 0 (by omega)

private theorem g1RayTaylor_smooth (m : ℕ) (f : ℝ → ℝ) : ContDiff ℝ ∞ (g1RayTaylor m f) := by
  unfold g1RayTaylor
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

private theorem g1RayTaylor_deriv (m j : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    iteratedDeriv j (g1RayTaylor m f) r =
      ∑ i ∈ Finset.range m, (iteratedDeriv i f 0 / i.factorial) * iteratedDeriv j (· ^ i) r := by
  unfold g1RayTaylor
  rw [iteratedDeriv_fun_sum (fun i _ => (contDiff_const.mul (contDiff_id.pow i)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

private theorem g1RayTaylor_deriv_zero (m j : ℕ) (f : ℝ → ℝ) (hj : j < m) :
    iteratedDeriv j (g1RayTaylor m f) 0 = iteratedDeriv j f 0 := by
  rw [g1RayTaylor_deriv, Finset.sum_eq_single j]
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl, div_mul_cancel₀ _ (by positivity)]
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero, if_neg hi.symm, Nat.cast_zero, mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr hj)).elim

private theorem g1RayTaylor_bound (m j : ℕ) {R A : ℝ} (hR₁ : R ≤ 1) (hA : 0 ≤ A)
    (f : ℝ → ℝ) (hF : ∀ i < m, |iteratedDeriv i f 0| ≤ A)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : |iteratedDeriv j (g1RayTaylor m f) r| ≤ (m : ℝ) * A := by
  rw [g1RayTaylor_deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range m, A := by
      apply Finset.sum_le_sum
      intro i hi
      have hif : (0 : ℝ) < i.factorial := by positivity
      have hfac : (i.descFactorial j : ℝ) ≤ (i.factorial : ℝ) := by
        exact_mod_cast (show i.descFactorial j ≤ i.factorial from by
          by_cases hj : j ≤ i
          · rw [Nat.descFactorial_eq_div hj]
            exact Nat.div_le_self ..
          · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hj)])
      rw [iteratedDeriv_pow, abs_mul, abs_div, abs_of_pos hif,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (i.descFactorial j)) (pow_nonneg hr.1 (i - j))),
        ← mul_assoc]
      have hq : |iteratedDeriv i f 0| / (i.factorial : ℝ) * (i.descFactorial j : ℝ) ≤ A := by
        calc
          _ ≤ A / (i.factorial : ℝ) * (i.factorial : ℝ) :=
            mul_le_mul ((div_le_div_iff_of_pos_right hif).2 (hF i (Finset.mem_range.mp hi)))
              hfac (Nat.cast_nonneg _) (div_nonneg hA hif.le)
          _ = _ := div_mul_cancel₀ _ hif.ne'
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hr.1 (hr.2.trans hR₁))).trans hq
    _ = _ := by simp [nsmul_eq_mul]

/-- Apply the Euler estimate to the actual Taylor-subtracted ray, paying only
the original derivative bound and the finite Taylor degree. -/
theorem g1_radial_taylor_remainder_holds : g1_radial_taylor_remainder_statement := by
  intro m N R A hR hR₁ hA f hf hF j hj r hr
  let g := f - g1RayTaylor m f
  have hg : ContDiff ℝ ∞ g := hf.sub (g1RayTaylor_smooth m f)
  have hzero (i : ℕ) (hi : i < m) : iteratedDeriv i g 0 = 0 := by
    change iteratedDeriv i (f - g1RayTaylor m f) 0 = 0
    rw [iteratedDeriv_sub ((hf.of_le (by simp)).contDiffAt)
      (((g1RayTaylor_smooth m f).of_le (by simp)).contDiffAt),
      g1RayTaylor_deriv_zero m i f hi, sub_self]
  have hbound (i : ℕ) (hi : i ≤ max m N) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) :
      |iteratedDeriv i g s| ≤ ((m : ℝ) + 1) * A := by
    change |iteratedDeriv i (f - g1RayTaylor m f) s| ≤ _
    rw [iteratedDeriv_sub ((hf.of_le (by simp)).contDiffAt)
      (((g1RayTaylor_smooth m f).of_le (by simp)).contDiffAt)]
    calc
      _ ≤ |iteratedDeriv i f s| + |iteratedDeriv i (g1RayTaylor m f) s| := abs_sub _ _
      _ ≤ A + (m : ℝ) * A := add_le_add (hF i hi s hs) <|
        g1RayTaylor_bound m i hR₁ hA f
          (fun p hp => hF p (hp.le.trans (le_max_left _ _)) 0 ⟨le_rfl, hR.le⟩) s hs
      _ = _ := by ring
  exact g1_euler_remainder_holds m N R (((m : ℝ) + 1) * A) hR hR₁ (by positivity)
    g hg hzero hbound j hj r hr

end ThermalCrystals.Ground
