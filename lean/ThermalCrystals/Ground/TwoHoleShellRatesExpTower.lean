import ThermalCrystals.Ground.LogShellCutoff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Shell rates: the exponential multiplier tower

`expTower μ m` is the `m`-th `s`-derivative of `s ↦ exp (μ e^s)`. For `s ≤ log T` and `|μ| ≤ M`,
`expTower_bound` gives `|E_0 - 1| ≤ C e^s` and `|E_m| ≤ C e^s` for `m ≥ 1`. The weak log derivative
is linear under local integrability, and `leibniz_tower` is its Leibniz rule for a smooth scalar
multiplier tower.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.ShellRates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The `s`-derivatives of the multiplier `s ↦ exp (μ * exp s)`. -/
def expTower (μ : ℝ) (m : ℕ) : ℝ → ℝ := iteratedDeriv m (fun s => Real.exp (μ * Real.exp s))

theorem expTower_zero (μ s : ℝ) : expTower μ 0 s = Real.exp (μ * Real.exp s) := by
  simp [expTower]

theorem expTower_contDiff (μ : ℝ) (m : ℕ) : ContDiff ℝ ∞ (expTower μ m) := by
  rw [expTower, iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m (Real.contDiff_exp.comp (contDiff_const.mul Real.contDiff_exp))

theorem expTower_deriv (μ : ℝ) (m : ℕ) : deriv (expTower μ m) = expTower μ (m + 1) := by
  rw [expTower, expTower, iteratedDeriv_succ]

/-- Polynomials with `expTower μ m s = exp y * P_m(y)` for `y = μ e^s`. -/
private def towerPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.X * (towerPoly m + Polynomial.derivative (towerPoly m))

private theorem expTower_eq (μ : ℝ) (m : ℕ) :
    expTower μ m = fun s => Real.exp (μ * Real.exp s) * (towerPoly m).eval (μ * Real.exp s) := by
  induction m with
  | zero => funext s; simp [expTower, towerPoly]
  | succ m ih =>
    rw [← expTower_deriv, ih]
    funext s
    have hy : HasDerivAt (fun s => μ * Real.exp s) (μ * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul μ
    have h1 := (Real.hasDerivAt_exp (μ * Real.exp s)).comp s hy
    have h2 := ((towerPoly m).hasDerivAt (μ * Real.exp s)).comp s hy
    have h3 : HasDerivAt (fun s => Real.exp (μ * Real.exp s) * (towerPoly m).eval (μ * Real.exp s))
        _ s := h1.mul h2
    rw [h3.deriv]
    simp only [towerPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Function.comp_apply]
    ring

private theorem abs_exp_sub_one_le (y B : ℝ) (hy : |y| ≤ B) : |Real.exp y - 1| ≤ |y| * Real.exp B := by
  have h1 := Real.add_one_le_exp y
  have h2 := Real.add_one_le_exp (-y)
  have e : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos y
  have hB : Real.exp y ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self y).trans hy)
  have hB1 : 1 ≤ Real.exp B := Real.one_le_exp ((abs_nonneg y).trans hy)
  have upper : Real.exp y - 1 ≤ y * Real.exp y := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le y, abs_nonneg y]
  · rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · have : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr h
      nlinarith [abs_nonneg y]

private theorem poly_bound (P : Polynomial ℝ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, |y| ≤ R → |P.eval y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (P.continuous_eval₂ _).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun y hy => ?_⟩
  have := hB y (abs_le.mp hy)
  simp only [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- Uniform bounds for `s ≤ log T` and `|μ| ≤ M`: the multiplier is bounded, it is `1 + O(e^s)`,
and every positive-order derivative is `O(e^s)`. -/
theorem expTower_bound (m : ℕ) (M T : ℝ) (hM : 0 ≤ M) (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : ℝ, |μ| ≤ M → ∀ s : ℝ, s ≤ Real.log T →
      |expTower μ m s| ≤ C ∧ |expTower μ 0 s - 1| ≤ C * Real.exp s ∧
        (1 ≤ m → |expTower μ m s| ≤ C * Real.exp s) := by
  obtain ⟨B1, hB1, b1⟩ := poly_bound (towerPoly m) (M * T)
  obtain ⟨B2, hB2, b2⟩ := poly_bound (towerPoly (m - 1) + Polynomial.derivative (towerPoly (m - 1)))
    (M * T)
  set X := Real.exp (M * T)
  have hX : 0 < X := Real.exp_pos _
  refine ⟨X * (B1 + M * (1 + B2)), by positivity, fun μ hμ s hs => ?_⟩
  have hes : Real.exp s ≤ T := by
    calc Real.exp s ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr hs
      _ = T := Real.exp_log hT
  have hes0 := Real.exp_pos s
  set y := μ * Real.exp s with hy_def
  have hyabs : |y| = |μ| * Real.exp s := by rw [hy_def, abs_mul, abs_of_pos hes0]
  have hy1 : |y| ≤ M * Real.exp s := by rw [hyabs]; exact mul_le_mul_of_nonneg_right hμ hes0.le
  have hy2 : |y| ≤ M * T := hy1.trans (mul_le_mul_of_nonneg_left hes hM)
  have hexp : Real.exp y ≤ X := Real.exp_le_exp.mpr ((le_abs_self y).trans hy2)
  have hexp0 := Real.exp_pos y
  have form (k : ℕ) : expTower μ k s = Real.exp y * (towerPoly k).eval y := by
    rw [expTower_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [form, abs_mul, abs_of_pos hexp0]
    have := b1 y hy2
    calc Real.exp y * |(towerPoly m).eval y| ≤ X * B1 :=
          mul_le_mul hexp this (abs_nonneg _) hX.le
      _ ≤ X * (B1 + M * (1 + B2)) := by
          apply mul_le_mul_of_nonneg_left _ hX.le; nlinarith
  · rw [expTower_zero]
    have := abs_exp_sub_one_le y (M * T) hy2
    calc |Real.exp y - 1| ≤ |y| * X := this
      _ ≤ (M * Real.exp s) * X := mul_le_mul_of_nonneg_right hy1 hX.le
      _ ≤ X * (B1 + M * (1 + B2)) * Real.exp s := by
          nlinarith [mul_nonneg (mul_nonneg hX.le hes0.le) (add_nonneg hB1 (mul_nonneg hM hB2))]
  · intro hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at b2
    rw [form, towerPoly, Polynomial.eval_mul, Polynomial.eval_X, abs_mul, abs_mul, abs_of_pos hexp0]
    have hq := b2 y hy2
    calc Real.exp y * (|y| * |(towerPoly k + Polynomial.derivative (towerPoly k)).eval y|)
        ≤ X * ((M * Real.exp s) * B2) :=
          mul_le_mul hexp (mul_le_mul hy1 hq (abs_nonneg _) (by positivity)) (by positivity) hX.le
      _ ≤ X * (B1 + M * (1 + B2)) * Real.exp s := by
          have : 0 ≤ X * Real.exp s := by positivity
          nlinarith [mul_nonneg this hB1, mul_nonneg this hM]

/-! ### Integrability of test products -/

private theorem test_int {I : Set ℝ} {f : ℝ → H} (hf : LocallyIntegrableOn f I) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ I) :
    Integrable (fun s => ψ s • f s) := by
  have := (hf.integrableOn_compact_subset hs hc).continuousOn_smul hψ.continuousOn hc
  refine this.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- Linear algebra of the weak log derivative under local integrability. -/
theorem HasLogShellDerivativeOn.add' {I : Set ℝ} {f df g dg : ℝ → H}
    (hf : LocallyIntegrableOn f I) (hdf : LocallyIntegrableOn df I)
    (hg : LocallyIntegrableOn g I) (hdg : LocallyIntegrableOn dg I)
    (h₁ : HasLogShellDerivativeOn I f df) (h₂ : HasLogShellDerivativeOn I g dg) :
    HasLogShellDerivativeOn I (f + g) (df + dg) := by
  intro φ hd hc hs
  have d := hd.continuous_deriv (by simp)
  have hs' := tsupport_deriv_subset.trans hs
  simp only [Pi.add_apply, smul_add,
    integral_add (test_int hf d hc.deriv hs') (test_int hg d hc.deriv hs'),
    integral_add (test_int hdf hd.continuous hc hs) (test_int hdg hd.continuous hc hs),
    h₁ φ hd hc hs, h₂ φ hd hc hs, neg_add]

theorem HasLogShellDerivativeOn.sub_const {I : Set ℝ} {f df : ℝ → H} (c : H)
    (h : HasLogShellDerivativeOn I f df) (hf : LocallyIntegrableOn f I) :
    HasLogShellDerivativeOn I (fun s => f s - c) df := by
  intro φ hd hc hs
  by_cases hH : CompleteSpace H
  swap
  · simp [integral_of_not_completeSpace hH]
  have d := hd.continuous_deriv (by simp)
  have hint : Integrable (deriv φ) := d.integrable_of_hasCompactSupport hc.deriv
  have zero : ∫ s, deriv φ s = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (hd.differentiable (by simp) x).hasDerivAt) hint
      (hd.continuous.integrable_of_hasCompactSupport hc)
  simp only [smul_sub]
  rw [integral_sub (test_int hf d hc.deriv (tsupport_deriv_subset.trans hs)) (hint.smul_const c),
    integral_smul_const, zero, zero_smul, sub_zero, h φ hd hc hs]

theorem HasLogShellDerivativeOn.clm {I : Set ℝ} {f df : ℝ → H} (L : H →L[ℝ] H)
    (hf : LocallyIntegrableOn f I) (hdf : LocallyIntegrableOn df I)
    (h : HasLogShellDerivativeOn I f df) :
    HasLogShellDerivativeOn I (fun s => L (f s)) (fun s => L (df s)) := by
  intro φ hd hc hs
  by_cases hH : CompleteSpace H
  swap
  · simp [integral_of_not_completeSpace hH]
  have d := hd.continuous_deriv (by simp)
  simp only [← L.map_smul]
  rw [L.integral_comp_comm (test_int hf d hc.deriv (tsupport_deriv_subset.trans hs)),
    L.integral_comp_comm (test_int hdf hd.continuous hc hs), h φ hd hc hs, map_neg]

theorem HasLogShellDerivativeOn.finset_sum {ι : Type*} (S : Finset ι) {I : Set ℝ}
    {f df : ι → ℝ → H} (hf : ∀ i ∈ S, LocallyIntegrableOn (f i) I)
    (hdf : ∀ i ∈ S, LocallyIntegrableOn (df i) I)
    (h : ∀ i ∈ S, HasLogShellDerivativeOn I (f i) (df i)) :
    HasLogShellDerivativeOn I (fun s => ∑ i ∈ S, f i s) (fun s => ∑ i ∈ S, df i s) := by
  intro φ hd hc hs
  have d := hd.continuous_deriv (by simp)
  simp only [Finset.smul_sum]
  rw [integral_finsetSum S (fun i hi => test_int (hf i hi) d hc.deriv (tsupport_deriv_subset.trans hs)),
    integral_finsetSum S (fun i hi => test_int (hdf i hi) hd.continuous hc hs), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi φ hd hc hs

/-- One Leibniz step with a smooth scalar multiplier. -/
private theorem leibniz_step {I : Set ℝ} {E E' : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (hE' : deriv E = E')
    {F F' : ℝ → H} (hF : LocallyIntegrableOn F I) (hF' : LocallyIntegrableOn F' I)
    (h : HasLogShellDerivativeOn I F F') :
    HasLogShellDerivativeOn I (fun s => E s • F s) (fun s => E' s • F s + E s • F' s) := by
  intro φ hd hp hs
  subst hE'
  let A s := deriv φ s * E s
  let B s := φ s * deriv E s
  let C s := φ s * E s
  have hiA : Integrable (fun s => A s • F s) :=
    test_int hF ((hd.continuous_deriv (by simp)).mul hE.continuous) hp.deriv.mul_right
      (tsupport_mul_subset_left.trans (tsupport_deriv_subset.trans hs))
  have hiB : Integrable (fun s => B s • F s) :=
    test_int hF (hd.continuous.mul (hE.continuous_deriv (by simp))) hp.mul_right
      (tsupport_mul_subset_left.trans hs)
  have hiC : Integrable (fun s => C s • F' s) :=
    test_int hF' (hd.continuous.mul hE.continuous) hp.mul_right (tsupport_mul_subset_left.trans hs)
  have hw := h C (hd.mul hE) hp.mul_right (tsupport_mul_subset_left.trans hs)
  have der (s : ℝ) : deriv C s = A s + B s :=
    ((hd.differentiable (by simp) s).hasDerivAt.mul ((hE.differentiable (by simp)) s).hasDerivAt).deriv
  simp only [der, add_smul, integral_add hiA hiB] at hw
  simp only [smul_add, smul_smul]
  change (∫ s, A s • F s) = -∫ s, B s • F s + C s • F' s
  rw [integral_add hiB hiC]
  calc _ = ((∫ s, A s • F s) + ∫ s, B s • F s) - ∫ s, B s • F s := by abel
    _ = _ := by rw [hw]; abel

/-- Pascal's rule for the tower sums. -/
private theorem pascal (j : ℕ) (a : ℕ → ℝ) (v : ℕ → H) :
    ∑ i ∈ Finset.range (j + 1), (((j.choose i : ℝ) * a (j - i + 1)) • v i +
        ((j.choose i : ℝ) * a (j - i)) • v (i + 1)) =
      ∑ i ∈ Finset.range (j + 2), (((j + 1).choose i : ℝ) * a (j + 1 - i)) • v i := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (j + 1)]
  rw [Finset.sum_range_succ' (fun i => ((j.choose i : ℝ) * a (j - i + 1)) • v i)]
  have e1 : ∑ i ∈ Finset.range (j + 1), (((j + 1).choose (i + 1) : ℝ) * a (j + 1 - (i + 1))) • v (i + 1)
      = ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * a (j - i)) • v (i + 1) +
        ∑ i ∈ Finset.range (j + 1), ((j.choose (i + 1) : ℝ) * a (j - i)) • v (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right, add_mul, add_smul]
  have e2 : ∑ i ∈ Finset.range (j + 1), ((j.choose (i + 1) : ℝ) * a (j - i)) • v (i + 1)
      = ∑ i ∈ Finset.range j, ((j.choose (i + 1) : ℝ) * a (j - (i + 1) + 1)) • v (i + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 3
    omega
  rw [e1, e2]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  abel

/-- Leibniz rule for the weak log derivative with a smooth scalar multiplier tower. -/
theorem leibniz_tower {I : Set ℝ} (hI : IsOpen I) {N : ℕ} {E : ℕ → ℝ → ℝ}
    (hE : ∀ m, ContDiff ℝ ∞ (E m)) (hEd : ∀ m, deriv (E m) = E (m + 1)) {F : ℕ → ℝ → H}
    (hloc : ∀ j ≤ N, LocallyIntegrableOn (F j) I)
    (hw : ∀ j < N, HasLogShellDerivativeOn I (F j) (F (j + 1))) :
    ∀ j < N, HasLogShellDerivativeOn I
      (fun s => ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * E (j - i) s) • F i s)
      (fun s => ∑ i ∈ Finset.range (j + 2), (((j + 1).choose i : ℝ) * E (j + 1 - i) s) • F i s) := by
  intro j hj
  have hlc : IsLocallyClosed I := hI.isLocallyClosed
  have smulLoc (e : ℝ → ℝ) (he : Continuous e) {G : ℝ → H} (hG : LocallyIntegrableOn G I) :
      LocallyIntegrableOn (fun s => e s • G s) I := hG.continuousOn_smul hlc he.continuousOn
  have key := HasLogShellDerivativeOn.finset_sum (Finset.range (j + 1)) (I := I)
    (f := fun i s => ((j.choose i : ℝ) * E (j - i) s) • F i s)
    (df := fun i s => ((j.choose i : ℝ) * E (j - i + 1) s) • F i s +
      ((j.choose i : ℝ) * E (j - i) s) • F (i + 1) s)
    (fun i hi => smulLoc _ (continuous_const.mul (hE _).continuous)
      (hloc i (by rw [Finset.mem_range] at hi; omega)))
    (fun i hi => by
      rw [Finset.mem_range] at hi
      exact (smulLoc _ (continuous_const.mul (hE _).continuous) (hloc i (by omega))).add
        (smulLoc _ (continuous_const.mul (hE _).continuous) (hloc (i + 1) (by omega))))
    (fun i hi => by
      rw [Finset.mem_range] at hi
      refine leibniz_step (E := fun s => (j.choose i : ℝ) * E (j - i) s)
        (contDiff_const.mul (hE _)) ?_ (hloc i (by omega)) (hloc (i + 1) (by omega)) (hw i (by omega))
      funext s
      rw [deriv_const_mul _ ((hE _).differentiable (by simp) s), hEd])
  have e : (fun s => ∑ i ∈ Finset.range (j + 2), (((j + 1).choose i : ℝ) * E (j + 1 - i) s) • F i s) =
      fun s => ∑ i ∈ Finset.range (j + 1), (((j.choose i : ℝ) * E (j - i + 1) s) • F i s +
        ((j.choose i : ℝ) * E (j - i) s) • F (i + 1) s) :=
    funext fun s => (pascal j (fun k => E k s) (fun i => F i s)).symm
  rw [e]
  exact key

end ThermalCrystals.Ground.ShellRates
