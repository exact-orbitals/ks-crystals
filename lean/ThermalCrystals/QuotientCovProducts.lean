module

public import ThermalCrystals.QuotientProducts
public import ThermalCrystals.QuotientCovGradient
public import ThermalCrystals.FourierCoefficients
public import ThermalCrystals.PeriodicGreenSymbol

/-!
# The covariant derivative of products

The factors may have different quasi-momenta. The quasi-momenta add, and complex conjugation
changes the sign. The functions are bounded and in H¹. -/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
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

/-- The Leibniz rule for a product of functions with quasi-momenta `κ` and `θ`. -/
theorem covGrad_mul_add (L : Lattice) (κ θ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) (hfB : MemLp f ∞ μcell) (hgB : MemLp g ∞ μcell) (i : Fin 3) :
    (covGrad L (κ+θ) (memH1_mul hf hg hfB hgB) i : Cell → ℂ) =ᵐ[μcell]
      fun x => covGrad L κ hf i x * g x + f x * covGrad L θ hg i x := by
  have hdf := Lp.memLp (covGrad L κ hf i)
  have hdg := Lp.memLp (covGrad L θ hg i)
  have hr : MemLp (fun x => covGrad L κ hf i x * g x + f x * covGrad L θ hg i x) 2 μcell :=
    (hdf.fun_mul (r := 2) hgB).add (hfB.fun_mul (r := 2) hdg)
  apply eq_ae_of_coeff (Lp.memLp (covGrad L (κ+θ) (memH1_mul hf hg hfB hgB) i)) hr
  intro n
  rw [coeff_covGrad]
  symm
  apply coeff_mul_rule_L1 hf.1 hg.1 hdf hdg
    (coeff_covGrad L κ hf i) (coeff_covGrad L θ hg i) (c := fun m => Complex.I * (L.momentum (κ+θ) m i : ℂ)) _ n
  intro m k
  rw [momentum_add L κ θ m k]
  simp [mul_add]

/-- The Leibniz rule for a periodic function times a function with quasi-momentum `κ`. -/
theorem covGrad_mul (L : Lattice) (κ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) (hfB : MemLp f ∞ μcell) (hgB : MemLp g ∞ μcell) (i : Fin 3) :
    (covGrad L κ (memH1_mul hf hg hfB hgB) i : Cell → ℂ) =ᵐ[μcell]
      fun x => covGrad L 0 hf i x * g x + f x * covGrad L κ hg i x := by
  simpa only [zero_add] using covGrad_mul_add L 0 κ hf hg hfB hgB i

/-- The covariant derivative of the complex conjugate. -/
theorem covGrad_conj (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) :
    (covGrad L (-κ) (memH1_conj hf) i : Cell → ℂ) =ᵐ[μcell]
      fun x => conj (covGrad L κ hf i x) := by
  have hc : MemLp (fun x => conj (covGrad L κ hf i x)) 2 μcell := (Lp.memLp (covGrad L κ hf i)).star
  apply eq_ae_of_coeff (Lp.memLp (covGrad L (-κ) (memH1_conj hf) i)) hc
  intro n
  rw [coeff_conj,coeff_covGrad,coeff_covGrad,coeff_conj,momentum_neg]
  simp

end ThermalCrystals.Quotient
