import ThermalCrystals.QuotientProducts
import ThermalCrystals.QuotientCovGradient

/-!
# Covariant weak derivatives of bounded periodic H¹ products

The factors may belong to different Bloch fibres. Their momenta add, and complex
conjugation reverses the momentum. Equalities are on the normalized cell a.e.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

private theorem momentum_add (L : Lattice) (κ θ : Fin 3 → ℝ) (n k : Fin 3 → ℤ) :
    L.momentum (κ+θ) n = L.momentum κ k + L.momentum θ (n-k) := by
  have h : (fun j => (n j : ℝ) + (κ+θ) j) =
      (fun j => (k j : ℝ) + κ j) + (fun j => ((n-k) j : ℝ) + θ j) := by
    funext j
    simp
    ring
  unfold Lattice.momentum
  rw [h, Matrix.mulVec_add, smul_add]

private theorem momentum_neg (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    L.momentum κ (-n) = -L.momentum (-κ) n := by
  have h : (fun j => ((-n) j : ℝ) + κ j) = -(fun j => (n j : ℝ) + (-κ) j) := by
    funext j
    simp
    ring
  unfold Lattice.momentum
  rw [h, Matrix.mulVec_neg, smul_neg]

private theorem ae_of_coeff {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (hc : ∀ n, coeff f n = coeff g n) : f =ᵐ[μcell] g := by
  have heq : cellToLp hf = cellToLp hg := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    simpa only [← coeff_eq_repr] using hc n
  exact hf.coeFn_toLp.symm.trans (heq ▸ hg.coeFn_toLp : (cellToLp hf : Cell → ℂ) =ᵐ[μcell] g)

/-- Weak Leibniz rule on the two Bloch fibres, with their momenta added. -/
theorem covGrad_mul_add (L : Lattice) (κ θ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) (hfB : MemLp f ∞ μcell) (hgB : MemLp g ∞ μcell) (i : Fin 3) :
    (covGrad L (κ+θ) (memH1_mul hf hg hfB hgB) i : Cell → ℂ) =ᵐ[μcell]
      fun x => covGrad L κ hf i x * g x + f x * covGrad L θ hg i x := by
  have hdf := Lp.memLp (covGrad L κ hf i)
  have hdg := Lp.memLp (covGrad L θ hg i)
  have hr : MemLp (fun x => covGrad L κ hf i x * g x + f x * covGrad L θ hg i x) 2 μcell :=
    (hdf.fun_mul (r := 2) hgB).add (hfB.fun_mul (r := 2) hdg)
  apply ae_of_coeff (Lp.memLp (covGrad L (κ+θ) (memH1_mul hf hg hfB hgB) i)) hr
  intro n
  rw [coeff_covGrad]
  symm
  apply coeff_mul_rule_L1 hf.1 hg.1 hdf hdg
    (coeff_covGrad L κ hf i) (coeff_covGrad L θ hg i) (c := fun m => Complex.I * (L.momentum (κ+θ) m i : ℂ)) _ n
  intro m k
  rw [momentum_add L κ θ m k]
  simp [mul_add]

/-- A periodic multiplier times an orbital in the κ fibre. -/
theorem covGrad_mul (L : Lattice) (κ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) (hfB : MemLp f ∞ μcell) (hgB : MemLp g ∞ μcell) (i : Fin 3) :
    (covGrad L κ (memH1_mul hf hg hfB hgB) i : Cell → ℂ) =ᵐ[μcell]
      fun x => covGrad L 0 hf i x * g x + f x * covGrad L κ hg i x := by
  simpa only [zero_add] using covGrad_mul_add L 0 κ hf hg hfB hgB i

/-- Conjugation reverses the fibre in the physical weak covariant gradient. -/
theorem covGrad_conj (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) :
    (covGrad L (-κ) (memH1_conj hf) i : Cell → ℂ) =ᵐ[μcell]
      fun x => conj (covGrad L κ hf i x) := by
  have hc : MemLp (fun x => conj (covGrad L κ hf i x)) 2 μcell := (Lp.memLp (covGrad L κ hf i)).star
  apply ae_of_coeff (Lp.memLp (covGrad L (-κ) (memH1_conj hf) i)) hc
  intro n
  rw [coeff_conjugate,coeff_covGrad,coeff_covGrad,coeff_conjugate,momentum_neg]
  simp

end ThermalCrystals.Quotient
