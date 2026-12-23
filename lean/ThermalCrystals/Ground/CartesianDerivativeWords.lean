module

public import ThermalCrystals.Ground.CartesianDerivatives
public import ThermalCrystals.EuclideanCalculus

/-!
# Iterated derivatives on `Phys` as Cartesian partials along words

Let `F : Phys → ℝ` be `C^∞` on an open set `U`. Its `n`-th derivative, a multilinear map, is bounded
by its partial derivatives of order `n`, and these do not depend on the order in which they are
taken.

* `wordDeriv w F`: the iterated `partialDeriv` along a word `w : List (Fin 3)` (the head letter is
  the outermost derivative). `partialDeriv_iteratedPartial_eq_wordDeriv` writes the Cartesian partial
  as a sorted word.
* `contDiffOn_wordDeriv`: every word derivative of `F` is `C^∞` on `U`.
* `iteratedFDeriv_basis_eq_wordDeriv`: on `U`, the `n`-th derivative evaluated on basis vectors
  `e (i 0), …, e (i (n-1))` is `wordDeriv (List.ofFn i) F`.
* `wordDeriv_perm`: permuted words give the same derivative on `U`, by Clairaut's theorem.
* `norm_le_sum_basis`: for a real continuous multilinear map `T` on `Phys`,
  `‖T‖ ≤ ∑_{i : Fin n → Fin 3} |T (e ∘ i)|`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground
open FieldWeightedJets

/-- Iterated Cartesian partial derivative along a word:
`wordDeriv [i₁, …, iₖ] F = ∂_{i₁} ⋯ ∂_{iₖ} F`. -/
def wordDeriv : List (Fin 3) → (Phys → ℝ) → Phys → ℝ
  | [], F => F
  | i :: w, F => partialDeriv i (wordDeriv w F)

@[simp] theorem wordDeriv_nil (F : Phys → ℝ) : wordDeriv [] F = F := rfl

@[simp] theorem wordDeriv_cons (i : Fin 3) (w : List (Fin 3)) (F : Phys → ℝ) :
    wordDeriv (i :: w) F = partialDeriv i (wordDeriv w F) := rfl

theorem wordDeriv_append (u v : List (Fin 3)) (F : Phys → ℝ) :
    wordDeriv (u ++ v) F = wordDeriv u (wordDeriv v F) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, wordDeriv_cons, wordDeriv_cons, ih]

theorem wordDeriv_replicate (k : ℕ) (i : Fin 3) (F : Phys → ℝ) :
    wordDeriv (List.replicate k i) F = (partialDeriv i)^[k] F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wordDeriv_cons, ih, Function.iterate_succ_apply']

/-- The sorted word of a multi-index: `γ 0` letters `0`, then `γ 1` letters `1`, then `γ 2`
letters `2`. -/
def sortedWord (γ : Fin 3 → ℕ) : List (Fin 3) :=
  List.replicate (γ 0) 0 ++ (List.replicate (γ 1) 1 ++ List.replicate (γ 2) 2)

theorem sortedWord_length (γ : Fin 3 → ℕ) : (sortedWord γ).length = ∑ i, γ i := by
  simp [sortedWord, Fin.sum_univ_three, add_assoc]

theorem iteratedPartial_eq_wordDeriv (γ : Fin 3 → ℕ) (F : Phys → ℝ) :
    iteratedPartial γ F = wordDeriv (sortedWord γ) F := by
  rw [sortedWord, wordDeriv_append, wordDeriv_append, wordDeriv_replicate, wordDeriv_replicate,
    wordDeriv_replicate]
  rfl

/-- The Cartesian partial is the word derivative along `d' :: sortedWord γ`. -/
theorem partialDeriv_iteratedPartial_eq_wordDeriv (d' : Fin 3) (γ : Fin 3 → ℕ)
    (F : Phys → ℝ) :
    partialDeriv d' (iteratedPartial γ F) = wordDeriv (d' :: sortedWord γ) F := by
  rw [wordDeriv_cons, iteratedPartial_eq_wordDeriv]

/-- The multi-index of letter counts of a word. -/
def wordCount (w : List (Fin 3)) : Fin 3 → ℕ := fun a => w.count a

/-- Every word is a permutation of the sorted word of its letter counts. -/
theorem perm_sortedWord_wordCount (w : List (Fin 3)) : w.Perm (sortedWord (wordCount w)) := by
  rw [List.perm_iff_count]
  intro a
  fin_cases a <;> simp [sortedWord, wordCount, List.count_replicate]

theorem sum_wordCount (w : List (Fin 3)) : ∑ i, wordCount w i = w.length := by
  rw [← sortedWord_length, (perm_sortedWord_wordCount w).length_eq]

section Smooth

variable {U : Set Phys} {F : Phys → ℝ}

/-- `partialDeriv` of a `C^∞` function on an open set is `C^∞` there. -/
theorem contDiffOn_partialDeriv (hU : IsOpen U) {G : Phys → ℝ} (hG : ContDiffOn ℝ ∞ G U)
    (i : Fin 3) : ContDiffOn ℝ ∞ (partialDeriv i G) U := by
  have h := hG.fderiv_of_isOpen (m := ∞) hU (by simp)
  exact h.clm_apply contDiffOn_const

/-- Every word derivative of a `C^∞` function on an open set is `C^∞` there. -/
theorem contDiffOn_wordDeriv (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (w : List (Fin 3)) :
    ContDiffOn ℝ ∞ (wordDeriv w F) U := by
  induction w with
  | nil => exact hF
  | cons i w ih => exact contDiffOn_partialDeriv hU ih i

/-- `partialDeriv` respects equality on an open set. -/
theorem partialDeriv_eqOn (hU : IsOpen U) {G H : Phys → ℝ} (h : EqOn G H U) (i : Fin 3) :
    EqOn (partialDeriv i G) (partialDeriv i H) U := by
  intro x hx
  have hev : G =ᶠ[𝓝 x] H := eventually_of_mem (hU.mem_nhds hx) h
  simp only [partialDeriv, hev.fderiv_eq]

/-- **Clairaut on an open set.** -/
theorem partialDeriv_comm (hU : IsOpen U) {G : Phys → ℝ} (hG : ContDiffOn ℝ ∞ G U)
    (a b : Fin 3) : EqOn (partialDeriv a (partialDeriv b G)) (partialDeriv b (partialDeriv a G)) U := by
  intro x hx
  have hGx : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hGx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm := (hGx.isSymmSndFDerivAt (by simp)).eq (axisVec a) (axisVec b)
  show fderiv ℝ (fun y => fderiv ℝ G y (axisVec b)) x (axisVec a) =
    fderiv ℝ (fun y => fderiv ℝ G y (axisVec a)) x (axisVec b)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm

/-- **Permutation invariance.** Permuted words give the same derivative on `U`. -/
theorem wordDeriv_perm (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {w w' : List (Fin 3)}
    (h : w.Perm w') : EqOn (wordDeriv w F) (wordDeriv w' F) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact partialDeriv_eqOn hU ih i
  | swap a b l =>
    exact partialDeriv_comm hU (contDiffOn_wordDeriv hU hF l) b a
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Basis evaluation.** On `U`, the `n`-th derivative on basis vectors is a word derivative. -/
theorem iteratedFDeriv_basis_eq_wordDeriv (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ∀ (n : ℕ) (i : Fin n → Fin 3), ∀ x ∈ U,
      iteratedFDeriv ℝ n F x (fun k => axisVec (i k)) = wordDeriv (List.ofFn i) F x := by
  intro n
  induction n with
  | zero =>
    intro i x _
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro i x hx
    have hFx : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hU.mem_nhds hx)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) x :=
      hFx.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hd,
      List.ofFn_succ, wordDeriv_cons]
    have hev : (fun y => iteratedFDeriv ℝ n F y (Fin.tail fun k => axisVec (i k)))
        =ᶠ[𝓝 x] wordDeriv (List.ofFn fun k : Fin n => i k.succ) F := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (fun k => i k.succ) y hy
    rw [hev.fderiv_eq]
    rfl

end Smooth

/-- A vector of `Phys` is the sum of its coordinates times the basis vectors. -/
theorem sum_coord_smul_physBasisVec (v : Phys) : ∑ a : Fin 3, v a • axisVec a = v := by
  ext b
  simp [axisVec, Pi.single_apply]

/-- **Norm of a real multilinear map on `Phys` by its basis values.** -/
theorem norm_le_sum_basis {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Phys) ℝ) :
    ‖T‖ ≤ ∑ i : Fin n → Fin 3, |T (fun k => axisVec (i k))| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun k => ∑ a : Fin 3, v k a • axisVec a :=
    funext fun k => (sum_coord_smul_physBasisVec (v k)).symm
  have hexp : T v = ∑ i : Fin n → Fin 3, (∏ k, v k (i k)) * T (fun k => axisVec (i k)) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hexp, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (h0 := fun _ _ => abs_nonneg _) (h1 := fun k _ => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (v k) (i k))

end ThermalCrystals.Ground
