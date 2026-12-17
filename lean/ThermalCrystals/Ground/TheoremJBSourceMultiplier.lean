import ThermalCrystals.Ground.TwoHoleMask

/-!
# Theorem J (R-inst-B): algebra of bounded spectator multipliers

For bounded measurable real symbols `f, g` on the two-tag index space, the multiplications
`spectatorMul' S n f` satisfy:

* `spectatorMul'_add`, `spectatorMul'_smul`, `spectatorMul'_sum`, `spectatorMul'_mul`:
  linearity in the symbol and composition = product;
* `spectatorMul'_comm`: two multipliers commute;
* `inner_spectatorMul'_indicator`: if `Θ` vanishes almost everywhere off a measurable set `G`,
  then `⟨Θ, M[f] v⟩ = ⟨Θ, M[1_G f] v⟩`;
* `inner_spectatorMul'_left`: `⟨Θ, M[f] v⟩ = ⟨M[f] Θ, v⟩`.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

section
variable {S : Lattice} {n : ℕ}

/-- A bounded measurable real symbol. -/
structure BddSymbol (f : ColumnIndex' n → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ B, ∀ p, |f p| ≤ B

namespace BddSymbol

variable {f g : ColumnIndex' n → ℝ}

theorem add (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol (f + g) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨B, hB⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, A + B, fun p => (abs_add_le _ _).trans (add_le_add (hA p) (hB p))⟩

theorem mul (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol (f * g) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨B, hB⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, A * B, fun p => ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hA p) (hB p) (abs_nonneg _) ((abs_nonneg _).trans (hA p))

theorem const_mul (hf : BddSymbol f) (c : ℝ) : BddSymbol (fun p => c * f p) := by
  obtain ⟨A, hA⟩ := hf.bdd
  refine ⟨measurable_const.mul hf.meas, |c| * A, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA p) (abs_nonneg _)

theorem const (c : ℝ) : BddSymbol (fun _ : ColumnIndex' n => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem indicator (hf : BddSymbol f) {G : Set (ColumnIndex' n)} (hG : MeasurableSet G) :
    BddSymbol (G.indicator f) := by
  obtain ⟨A, hA⟩ := hf.bdd
  refine ⟨hf.meas.indicator hG, max A 0, fun p => ?_⟩
  by_cases hp : p ∈ G
  · rw [indicator_of_mem hp]; exact (hA p).trans (le_max_left _ _)
  · rw [indicator_of_notMem hp, abs_zero]; exact le_max_right _ _

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ColumnIndex' n → ℝ}
    (hF : ∀ i ∈ s, BddSymbol (F i)) : BddSymbol (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n := n) 0
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    simp only [Finset.sum_insert ha]
    exact this

theorem coe (hf : BddSymbol f) (u : ColumnSpace' S n) :
    spectatorMul' S n f u =ᵐ[columnMeasure' S n] fun p => (f p : ℂ) * u p := by
  obtain ⟨A, hA⟩ := hf.bdd
  exact spectatorMul'_coe hf.meas hA u

end BddSymbol

variable {f g : ColumnIndex' n → ℝ}

theorem spectatorMul'_add (hf : BddSymbol f) (hg : BddSymbol g) :
    spectatorMul' S n (f + g) = spectatorMul' S n f + spectatorMul' S n g := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(hf.add hg).coe (S := S) u, hf.coe (S := S) u, hg.coe (S := S) u,
    Lp.coeFn_add (spectatorMul' S n f u) (spectatorMul' S n g u)] with p h h1 h2 h3
  rw [add_apply, h3, Pi.add_apply, h, h1, h2, Pi.add_apply]
  push_cast; ring

theorem spectatorMul'_smul (hf : BddSymbol f) (c : ℝ) :
    spectatorMul' S n (fun p => c * f p) = (c : ℂ) • spectatorMul' S n f := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(hf.const_mul c).coe (S := S) u, hf.coe (S := S) u,
    Lp.coeFn_smul (c : ℂ) (spectatorMul' S n f u)] with p h h1 h2
  rw [smul_apply, h2, Pi.smul_apply, h, h1, smul_eq_mul]
  push_cast; ring

theorem spectatorMul'_const (c : ℝ) :
    spectatorMul' S n (fun _ => c) = (c : ℂ) • ContinuousLinearMap.id ℂ _ := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(BddSymbol.const (n := n) c).coe (S := S) u,
    Lp.coeFn_smul (c : ℂ) u] with p h h2
  rw [smul_apply, ContinuousLinearMap.id_apply, h2, Pi.smul_apply, h,
    smul_eq_mul]

theorem spectatorMul'_zero : spectatorMul' S n (fun _ => 0) = 0 := by
  rw [spectatorMul'_const, Complex.ofReal_zero]; ext1 u; simp

theorem spectatorMul'_sum {ι : Type*} (s : Finset ι) {F : ι → ColumnIndex' n → ℝ}
    (hF : ∀ i ∈ s, BddSymbol (F i)) :
    spectatorMul' S n (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, spectatorMul' S n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using spectatorMul'_zero (S := S) (n := n)
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := BddSymbol.sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ← ih fun i hi => hF i (Finset.mem_insert_of_mem hi),
      ← spectatorMul'_add h1 h2]
    congr 1
    funext p
    simp [Finset.sum_insert ha]

theorem spectatorMul'_mul (hf : BddSymbol f) (hg : BddSymbol g) :
    spectatorMul' S n (f * g) = (spectatorMul' S n f).comp (spectatorMul' S n g) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(hf.mul hg).coe (S := S) u, hf.coe (S := S) (spectatorMul' S n g u),
    hg.coe (S := S) u] with p h h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h, h2, Pi.mul_apply]
  push_cast; ring

theorem spectatorMul'_comm (hf : BddSymbol f) (hg : BddSymbol g) (u : ColumnSpace' S n) :
    spectatorMul' S n f (spectatorMul' S n g u) = spectatorMul' S n g (spectatorMul' S n f u) := by
  have h1 := congrArg (fun T => T u) (spectatorMul'_mul (S := S) hf hg)
  have h2 := congrArg (fun T => T u) (spectatorMul'_mul (S := S) hg hf)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2, mul_comm]

theorem inner_spectatorMul'_left (hf : BddSymbol f) (Θ v : ColumnSpace' S n) :
    inner ℂ Θ (spectatorMul' S n f v) = inner ℂ (spectatorMul' S n f Θ) v := by
  obtain ⟨A, hA⟩ := hf.bdd
  exact ((isSelfAdjoint_spectatorMul' hf.meas hA).isSymmetric Θ v).symm

/-- **Support cut.** If `Θ` vanishes almost everywhere off `G`, the symbol may be cut to `G`. -/
theorem inner_spectatorMul'_indicator (hf : BddSymbol f) {G : Set (ColumnIndex' n)}
    (hG : MeasurableSet G) {Θ : ColumnSpace' S n}
    (hΘ : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ G) (v : ColumnSpace' S n) :
    inner ℂ Θ (spectatorMul' S n f v) = inner ℂ Θ (spectatorMul' S n (G.indicator f) v) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coe (S := S) v, (hf.indicator hG).coe (S := S) v, hΘ] with p h1 h2 h3
  rw [h1, h2]
  by_cases hp : p ∈ G
  · rw [indicator_of_mem hp]
  · have : Θ p = 0 := by by_contra h; exact hp (h3 h)
    simp [this]

end

end ThermalCrystals.Ground
