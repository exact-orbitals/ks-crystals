import ThermalCrystals.Ground.LogShellWeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Localizing a one-dimensional weak derivative tower -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem test_smul {u : ℝ → H} (hu : MemLp u 2 volume)
    {φ : ℝ → ℝ} (hd : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • u x) :=
  (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd hc

private theorem HasLogShellDerivativeOn.add_global {u v du dv : ℝ → H}
    (h : HasLogShellDerivativeOn univ u du) (h' : HasLogShellDerivativeOn univ v dv)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hdu : MemLp du 2 volume) (hdv : MemLp dv 2 volume) :
    HasLogShellDerivativeOn univ (u+v) (du+dv) := by
  intro φ hd hc hs
  have d := hd.continuous_deriv (by simp)
  simp only [Pi.add_apply, smul_add, integral_add (test_smul hu d hc.deriv) (test_smul hv d hc.deriv),
    integral_add (test_smul hdu hd.continuous hc) (test_smul hdv hd.continuous hc),
    h φ hd hc hs, h' φ hd hc hs, neg_add]

/-- Multiplication by a compactly supported cutoff turns a local weak derivative into a
global derivative. The inputs are arbitrary representatives on the whole line. -/
theorem HasLogShellDerivativeOn.cut {I : Set ℝ} {u du : ℝ → H}
    (h : HasLogShellDerivativeOn I u du) (hu : MemLp u 2 volume) (hdu : MemLp du 2 volume)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ I) :
    HasLogShellDerivativeOn univ (fun s => χ s • u s)
      (fun s => deriv χ s • u s + χ s • du s) := by
  intro φ hd hp _
  let A s := deriv φ s * χ s
  let B s := φ s * deriv χ s
  let C s := φ s * χ s
  have hiA : Integrable (fun s => A s • u s) :=
    test_smul hu ((hd.continuous_deriv (by simp)).mul hχ.continuous) hc.mul_left
  have hiB : Integrable (fun s => B s • u s) :=
    test_smul hu (hd.continuous.mul (hχ.continuous_deriv (by simp))) hp.mul_right
  have hiC : Integrable (fun s => C s • du s) := test_smul hdu (hd.continuous.mul hχ.continuous) hc.mul_left
  have hw := h C (hd.mul hχ) hc.mul_left (tsupport_mul_subset_right.trans hs)
  have der (s : ℝ) : deriv C s = A s + B s :=
    ((hd.differentiable (by simp) s).hasDerivAt.mul ((hχ.differentiable (by simp)) s).hasDerivAt).deriv
  simp only [der, add_smul, integral_add hiA hiB] at hw
  simp only [smul_add, smul_smul]
  change (∫ s, A s • u s) = -∫ s, B s • u s + C s • du s
  rw [integral_add hiB hiC]
  calc _ = ((∫ s, A s • u s) + ∫ s, B s • u s) - ∫ s, B s • u s := by abel
    _ = _ := by rw [hw]; abel

/-- Recursive Leibniz expansion. Each step places the derivative on either the cutoff
or the next jet component. -/
def logCutoffTower (χ : ℝ → ℝ) (F : ℕ → ℝ → H) : ℕ → ℝ → H
  | 0 => fun s => χ s • F 0 s
  | m+1 => logCutoffTower (deriv χ) F m + logCutoffTower χ (fun j => F (j+1)) m

private theorem norm_smul_cutoff {f : ℝ → H} (hf : MemLp f 2 volume) {χ : ℝ → ℝ} (hc : Continuous χ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ s, ‖χ s‖ ≤ K) :
    MemLp (fun s => χ s • f s) 2 volume ∧ lpNorm (fun s => χ s • f s) 2 volume ≤ K * lpNorm f 2 volume := by
  have measurable : AEStronglyMeasurable (fun s => χ s • f s) volume := hc.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have bound : ∀ᵐ s ∂volume, ‖χ s • f s‖ ≤ K * ‖f s‖ :=
    ae_of_all _ fun s => (norm_smul (χ s) (f s)).le.trans (mul_le_mul_of_nonneg_right (h s) (norm_nonneg _))
  have fin : ENNReal.ofReal K * eLpNorm f 2 volume ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  refine ⟨hf.of_le_mul measurable bound, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, toReal_eLpNorm] using
    ENNReal.toReal_mono fin (eLpNorm_le_mul_eLpNorm_of_ae_le_mul measurable bound 2)

/-- Uniform L² bound for the differentiated cutoff from the uncut component bounds.
A single K bounds every cutoff derivative through the indicated order. -/
theorem logCutoffTower_bound (m : ℕ) {χ : ℝ → ℝ} {F : ℕ → ℝ → H} (hd : ContDiff ℝ ∞ χ)
    {K B : ℝ} (hK : 0 ≤ K) (hχ : ∀ j ≤ m, ∀ s, ‖iteratedDeriv j χ s‖ ≤ K)
    (hF : ∀ j ≤ m, MemLp (F j) 2 volume ∧ lpNorm (F j) 2 volume ≤ B) :
    MemLp (logCutoffTower χ F m) 2 volume ∧ lpNorm (logCutoffTower χ F m) 2 volume ≤ 2^m * K * B := by
  induction m generalizing χ F with
  | zero =>
    have h := norm_smul_cutoff (hF 0 le_rfl).1 hd.continuous hK (by simpa using hχ 0 le_rfl)
    refine ⟨h.1, ?_⟩
    simpa only [logCutoffTower, pow_zero, one_mul] using h.2.trans (mul_le_mul_of_nonneg_left (hF 0 le_rfl).2 hK)
  | succ m ih =>
    have hder : ContDiff ℝ ∞ (deriv χ) := ContDiff.deriv' (hd.of_le (by simp))
    have d := ih (χ := deriv χ) (F := F) hder
      (fun j hj s => by rw [← iteratedDeriv_succ']; exact hχ (j+1) (by omega) s)
      (fun j hj => hF j (by omega))
    have v := ih (χ := χ) (F := fun j => F (j+1)) hd (fun j hj => hχ j (by omega))
      (fun j hj => hF (j+1) (by omega))
    refine ⟨d.1.add v.1, ?_⟩
    have ineq := (lpNorm_add_le (g := logCutoffTower χ (fun j => F (j+1)) m) d.1 (by norm_num)).trans (add_le_add d.2 v.2)
    simpa only [logCutoffTower, pow_succ] using ineq.trans_eq (by ring)

/-- Simultaneous finite-order bounds for a fixed smooth compactly supported cutoff. -/
theorem exists_logCutoff_bound (p : ℕ) {χ : ℝ → ℝ} (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j ≤ p, ∀ s, ‖iteratedDeriv j χ s‖ ≤ K := by
  have compact (j : ℕ) : HasCompactSupport (iteratedDeriv j χ) := by
    induction j with
    | zero => simpa using hc
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have bound (j : ℕ) := (hd.continuous_iteratedDeriv j (by simp)).bounded_above_of_compact_support (compact j)
  induction p with
  | zero =>
    obtain ⟨C, hC⟩ := bound 0
    exact ⟨max 1 C, le_max_left _ _, fun j hj s => by simpa [Nat.eq_zero_of_le_zero hj] using (hC s).trans (le_max_right 1 C)⟩
  | succ p ih =>
    obtain ⟨K, hK, bK⟩ := ih
    obtain ⟨C, bC⟩ := bound (p+1)
    refine ⟨max K C, hK.trans (le_max_left _ _), fun j hj s => ?_⟩
    by_cases e : j=p+1
    · exact e ▸ (bC s).trans (le_max_right _ _)
    · exact (bK j (by omega) s).trans (le_max_left _ _)

theorem logCutoffTower_memLp (m : ℕ) {χ : ℝ → ℝ} {F : ℕ → ℝ → H}
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hF : ∀ j ≤ m, MemLp (F j) 2 volume) :
    MemLp (logCutoffTower χ F m) 2 volume := by
  obtain ⟨K,hK,bK⟩ := exists_logCutoff_bound m hd hc
  let B := ∑ j ∈ Finset.range (m+1), lpNorm (F j) 2 volume
  have bF j (hj : j ≤ m) : lpNorm (F j) 2 volume ≤ B :=
    Finset.single_le_sum (f := fun j => lpNorm (F j) 2 volume) (fun _ _ => lpNorm_nonneg)
      (Finset.mem_range.mpr (by omega))
  exact (logCutoffTower_bound m hd (by linarith : 0 ≤ K) bK (fun j hj => ⟨hF j hj,bF j hj⟩)).1

/-- Every localized component is the weak derivative of its predecessor on the whole line. -/
theorem logCutoffTower_weak (m : ℕ) {I : Set ℝ} {χ : ℝ → ℝ} {F : ℕ → ℝ → H}
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ I)
    (hF : ∀ j ≤ m+1, MemLp (F j) 2 volume)
    (hD : ∀ j ≤ m, HasLogShellDerivativeOn I (F j) (F (j+1))) :
    HasLogShellDerivativeOn univ (logCutoffTower χ F m) (logCutoffTower χ F (m+1)) := by
  induction m generalizing χ F with
  | zero => exact (hD 0 le_rfl).cut (hF 0 (by omega)) (hF 1 le_rfl) hd hc hs
  | succ m ih =>
    have hder : ContDiff ℝ ∞ (deriv χ) := ContDiff.deriv' (hd.of_le (by simp))
    have hF' j (hj : j ≤ m+1) := hF j (by omega)
    have hD' j (hj : j ≤ m) := hD j (by omega)
    have htail j (hj : j ≤ m+1) := hF (j+1) (by omega)
    have htailD j (hj : j ≤ m) := hD (j+1) (by omega)
    exact (ih (χ := deriv χ) hder hc.deriv (tsupport_deriv_subset.trans hs) hF' hD').add_global
      (ih (F := fun j => F (j+1)) hd hc hs htail htailD)
      (logCutoffTower_memLp m hder hc.deriv (fun j hj => hF j (by omega)))
      (logCutoffTower_memLp m hd hc (fun j hj => hF (j+1) (by omega)))
      (logCutoffTower_memLp (m+1) hder hc.deriv hF')
      (logCutoffTower_memLp (m+1) hd hc htail)

/-- On a plateau, the localized jet is exactly the original jet times the plateau value. -/
theorem logCutoffTower_plateau (m : ℕ) (F : ℕ → ℝ → H) {χ : ℝ → ℝ} {s c : ℝ}
    (h : χ =ᶠ[𝓝 s] fun _ => c) : logCutoffTower χ F m s = c • F m s := by
  induction m generalizing χ F c with
  | zero => simp only [logCutoffTower, h.eq_of_nhds]
  | succ m ih =>
    have dh : deriv χ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [h.deriv] with t ht
      exact ht.trans (deriv_const t c)
    simp only [logCutoffTower, Pi.add_apply, ih _ dh, ih _ h, zero_smul, zero_add]

/-- Zero extension from a measurable chart preserves its scalar-test weak derivative there. -/
theorem HasLogShellDerivativeOn.indicator {I : Set ℝ} {f g : ℝ → H} (h : HasLogShellDerivativeOn I f g) :
    HasLogShellDerivativeOn I (I.indicator f) (I.indicator g) := by
  classical
  intro φ hd hc hs
  have eqn (d : ℝ → ℝ) (hsub : tsupport d ⊆ I) (F : ℝ → H) (s : ℝ) :
      d s • I.indicator F s = d s • F s := by
    by_cases hx : s ∈ I
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun hz => hx (hsub hz)), zero_smul, zero_smul]
  simpa only [eqn (deriv φ) (tsupport_deriv_subset.trans hs) f, eqn φ hs g] using h φ hd hc hs

end ThermalCrystals.Ground
