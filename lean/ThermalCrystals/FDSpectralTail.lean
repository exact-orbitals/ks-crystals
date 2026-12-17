import ThermalCrystals.OperatorLayerDensity
import ThermalCrystals.H1Basics
import ThermalCrystals.OperatorLayerSorting

/-! Uniform energy-cutoff tails on the given weak eigenbasis. The lower quadratic-form
comparison is required of the actual potential and quasi-momentum. -/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.FDSpectralTail

variable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}

/-- Attach summable occupations to the same representatives in the weak eigenbasis. -/
private def matrix (E : Eigenbasis L v κ) (n : ℕ → ℝ) (h0 : ∀ i, 0 ≤ n i)
    (h2 : ∀ i, n i ≤ 2) (hs : Summable n) : DensityMatrix where
  φ := E.φ
  n := n
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg := h0
  occ_le_two := h2
  trace_summable := hs

private theorem exp_mean_le {ι : Type*} {w k : ι → ℝ} {x : ℝ}
    (h0 : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (hk : HasSum (fun i => k i * w i) x)
    (he : Summable (fun i => Real.exp (k i) * w i)) :
    Real.exp x ≤ ∑' i, Real.exp (k i) * w i := by
  have hl := ((hk.sub (hw.mul_left x)).add hw).mul_left (Real.exp x)
  have hleft : Real.exp x * ((x - x * 1) + 1) = Real.exp x := by ring
  rw [← hleft]
  rw [← hl.tsum_eq]
  apply hl.summable.tsum_le_tsum _ he
  intro i
  change Real.exp x * (k i * w i - x * w i + w i) ≤ _
  calc
    _ = (Real.exp x * ((k i - x) + 1)) * w i := by ring
    _ ≤ (Real.exp x * Real.exp (k i - x)) * w i := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)) (h0 i)
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The real Fourier kinetic series equals the diagonal kinetic form at a chosen fibre. -/
theorem kinetic_fourier_hasSum (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemH1 f) :
    HasSum (fun m => L.kin κ m * ‖coeff f m‖ ^ 2)
      (kinForm L κ f f).re := by
  have h := (summable_kinForm L κ hf hf).hasSum
  have h' := Complex.reCLM.hasSum h
  convert h' using 1
  · funext m
    change _ = ((L.kin κ m : ℂ) * (starRingEnd ℂ _ * _)).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rfl

/-- A lower form comparison gives a heat trace bound uniform over all the indicated
weak eigenbases, potentials, and quasi-momenta. No ordering of eigenvectors is needed. -/
theorem heat_trace_uniform (L : Lattice) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ {v : Cell → ℝ} {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ,
      (∀ i, a * (kinForm L κ (E.φ i) (E.φ i)).re ≤ E.ε i + b) →
      Summable (fun i => Real.exp (-t * E.ε i)) ∧ (∑' i, Real.exp (-t * E.ε i)) ≤ C := by
  obtain ⟨M, hM⟩ := tsum_exp_neg_kin_le L (mul_pos ht ha)
  refine ⟨Real.exp (t*b) * M, ?_⟩
  intro v κ hκ E hbound
  let γ := matrix E 0 (by simp) (by simp) summable_zero
  let w (i : ℕ) (m : Fin 3 → ℤ) := ‖coeff (E.φ i) m‖ ^ 2
  let g (m : Fin 3 → ℤ) := Real.exp (-(t*a * L.kin κ m))
  have hg := (hM κ hκ).1
  have w_nonneg (i m) : 0 ≤ w i m := sq_nonneg _
  have hrow (i) : HasSum (w i) 1 := by
    have h := parseval (γ.memL2 i)
    rw [γ.orbital_integral_norm_sq] at h
    exact h
  have hcol (s : Finset ℕ) (m) : ∑ i ∈ s, w i m ≤ 1 := by
    let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
    have he (i) : w i m = ‖inner ℂ (γ.vector i) e‖ ^ 2 := by
      change ‖coeff (γ.φ i) m‖ ^ 2 = _
      rw [γ.coeff_eq_inner_vector, norm_inner_symm]
      rfl
    have hn : ‖e‖ = 1 := (UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one m
    simpa only [he, hn, one_pow] using γ.orthonormal_vector.sum_inner_products_le (s := s) e
  have hprod (i) : Summable (fun m => g m * w i m) := by
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (Real.exp_nonneg _) (w_nonneg i m)) _ hg
    intro m
    have h := hcol {i} m
    simp only [Finset.sum_singleton] at h
    exact mul_le_of_le_one_right (Real.exp_nonneg _) h
  have horb (i) : Real.exp (-t * E.ε i) ≤ Real.exp (t*b) * ∑' m, g m * w i m := by
    let K := (kinForm L κ (E.φ i) (E.φ i)).re
    have hwk : HasSum (fun m => -(t*a*L.kin κ m) * w i m) (-(t*a*K)) := by
      convert (kinetic_fourier_hasSum L κ (E.eigen i).1.1).mul_left (-(t*a)) using 1
      · funext m; dsimp [w]; ring
      · dsimp [K]; ring
    have hj := exp_mean_le (w_nonneg i) (hrow i) hwk (hprod i)
    calc
      Real.exp (-t * E.ε i) ≤ Real.exp (t*b + -(t*a*K)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (hbound i) ht.le
        change t * (a * K) ≤ _ at h
        linarith only [h]
      _ = Real.exp (t*b) * Real.exp (-(t*a*K)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (Real.exp_nonneg _)
  have hfin (s : Finset ℕ) : ∑ i ∈ s, Real.exp (-t * E.ε i) ≤ Real.exp (t*b) * M := by
    calc
      _ ≤ ∑ i ∈ s, Real.exp (t*b) * ∑' m, g m * w i m := Finset.sum_le_sum fun i _ => horb i
      _ = Real.exp (t*b) * ∑' m, ∑ i ∈ s, g m * w i m := by
        rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun i _ => hprod i)]
      _ ≤ Real.exp (t*b) * ∑' m, g m := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply (summable_sum (s := s) fun i _ => hprod i).tsum_le_tsum _ hg
        intro m
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (hcol s m)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM κ hκ).2 (Real.exp_nonneg _)
  exact ⟨summable_of_sum_le (fun i => Real.exp_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun i => Real.exp_nonneg _) hfin⟩

/-- Uniform exponentially small mass above an energy cutoff for every mesh, potential
and eigenbasis with the common form constants. Here the spin degeneracy is two. -/
theorem fd_tail_uniform (L : Lattice) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (b μ : ℝ) :
    ∃ C : ℝ, ∀ {v : Cell → ℝ} {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ,
      (∀ i, a * (kinForm L κ (E.φ i) (E.φ i)).re ≤ E.ε i + b) →
      Summable (fun i => fd β μ (E.ε i)) ∧ ∀ R : ℝ,
        (∑' i, if R ≤ E.ε i then fd β μ (E.ε i) else 0) ≤
          C * Real.exp (-(β / 2 * R)) := by
  obtain ⟨M, hM⟩ := heat_trace_uniform L (half_pos hβ) ha b
  refine ⟨(2 * Real.exp (β*μ)) * M, ?_⟩
  intro v κ hκ E hbound
  have ht := hM hκ E hbound
  let A := 2 * Real.exp (β*μ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsplit (x : ℝ) : fd β μ x ≤ A * Real.exp (-(β/2*x)) * Real.exp (-(β/2*x)) := by
    apply (fd_le_two_exp _ _ _).trans_eq
    have he : Real.exp (-(β*x)) = Real.exp (-(β/2*x)) * Real.exp (-(β/2*x)) := by
      rw [← Real.exp_add]; congr 1; ring
    change A * Real.exp (-(β*x)) = _
    rw [he, mul_assoc A]
  have hpoint (R : ℝ) (i) (hi : R ≤ E.ε i) : fd β μ (E.ε i) ≤
      (A * Real.exp (-(β/2*R))) * Real.exp (-(β/2)*E.ε i) := by
    calc
      _ ≤ _ := hsplit _
      _ ≤ _ := by
        rw [neg_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hA
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hi (half_pos hβ).le))
  have hlow (i) : -b ≤ E.ε i := by
    have hk := (kinForm_self_nonneg L κ (E.eigen i).1.1).2
    linarith [mul_nonneg ha.le hk, hbound i]
  refine ⟨Summable.of_nonneg_of_le (fun i => (fd_pos β μ _).le)
    (fun i => hpoint (-b) i (hlow i)) (ht.1.mul_left _), ?_⟩
  intro R
  let n (i : ℕ) := if R ≤ E.ε i then fd β μ (E.ε i) else 0
  have hn0 (i) : 0 ≤ n i := by dsimp [n]; split <;> simp [le_of_lt (fd_pos β μ _)]
  have hn (i) : n i ≤ A * Real.exp (-(β/2*R)) * Real.exp (-(β/2)*E.ε i) := by
    dsimp [n]
    split
    next hi => exact hpoint R i hi
    next => positivity
  have hs := Summable.of_nonneg_of_le hn0 hn (ht.1.mul_left _)
  calc
    ∑' i, n i ≤ _ := hs.tsum_le_tsum hn (ht.1.mul_left _)
    _ = (A * Real.exp (-(β/2*R))) * ∑' i, Real.exp (-(β/2)*E.ε i) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hA (Real.exp_nonneg _))
    _ = _ := by dsimp [A]; ring

end ThermalCrystals.FDSpectralTail
