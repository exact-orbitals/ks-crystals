module

public import ThermalCrystals.DensityMatrixDensity
public import ThermalCrystals.H1Basics
public import ThermalCrystals.DensityMatrixSorting

/-! Heat traces, uniform for all Bloch fibres whose form bounds a fixed fraction of the kinetic
energy from above. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.FDSpectralTail

variable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}

/-- The density matrix with orbitals `E.φ` and occupations `n`. -/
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

/-- If `a` times the kinetic energy of each orbital is at most `εᵢ + b`, then `Σᵢ e^(-tεᵢ)` is
bounded, uniformly in the potential and the quasimomentum. -/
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

end ThermalCrystals.FDSpectralTail
