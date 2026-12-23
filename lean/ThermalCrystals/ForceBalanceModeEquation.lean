module

public import ThermalCrystals.GibbsForceModes
public import ThermalCrystals.FourierCoefficients

/-! # The Fourier coefficients of `Δρ + 4 V ρ` -/

@[expose] public noncomputable section
open MeasureTheory Complex
namespace ThermalCrystals.Interacting
local notation "Mode" => Fin 3 → ℤ

/-- The Fourier coefficient of `Δρ + 4 V ρ`. -/
theorem forceMode_four (L : Lattice) (V d : Cell → ℝ) (m : Mode) :
    forceMode L V d m = (L.lapSymbol m:ℂ)*coeff (fun x => (d x:ℂ)) m +
      4*coeff (fun x => ((V x*d x:ℝ):ℂ)) m := by
  unfold forceMode
  congr 1
  unfold coeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  push_cast
  ring

/-- If the gradient of `Δρ + 4 V ρ` is `F`, then its Laplacian is the divergence of `F`. -/
theorem laplacian_remainder_divergence (L : Lattice) (V d : Cell → ℝ) (F : Fin 3 → Cell → ℂ)
    (m : Mode) (gradient : ∀ j, (I*(L.momentum 0 m j:ℂ))*forceMode L V d m = coeff (F j) m) :
    (L.lapSymbol m:ℂ)*forceMode L V d m = ∑ j, (I*(L.momentum 0 m j:ℂ))*coeff (F j) m := by
  let p (j : Fin 3) := I*(L.momentum 0 m j:ℂ)
  have lap : (L.lapSymbol m:ℂ) = ∑ j, p j ^ 2 := by
    simp only [Lattice.lapSymbol,Lattice.kin,p,mul_pow,Complex.I_sq,neg_one_mul,
      Finset.sum_neg_distrib,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_sum,Complex.ofReal_pow]
    ring
  simp only [←gradient,lap,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [p]
  ring

end ThermalCrystals.Interacting
