import ThermalCrystals.QuotientDivision

/-! Reciprocal-density test for the free-gas segment of the continuum homotopy. -/

open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open ThermalCrystals.Quotient

/-- The weak Fourier Laplacian tested against the reciprocal of the density.
The right side is the squared norm of its logarithmic gradient in physical
Cartesian coordinates, integrated against normalized Haar measure. -/
theorem reciprocal_laplacian {L : Lattice} {r g : Cell → ℝ} (h : IsLaplacian L r g)
    (hr : MemH1 (fun x => (r x : ℂ))) (hg : MemLp g 2 μcell)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ r x) :
    (∫ x, g x / r x ∂μcell) =
      ∑ i, ∫ x, ‖covGrad L 0 hr i x‖ ^ 2 / (r x)^2 ∂μcell := by
  let R := fun x => (r x : ℂ)
  let U := fun x => (r x : ℂ)⁻¹
  have hu : MemH1 U := memH1_inv_of_floor hr hm floor
  have pairing : inner2 (fun x => (g x : ℂ)) U = -2 * kinForm L 0 R U := by
    trans (∑' n, conj (coeff (fun x => (g x : ℂ)) n) * coeff U n)
    · exact (hasSum_coeff_pair (f:=fun x => (g x:ℂ)) (g:=U) hg.ofReal hu.1).tsum_eq.symm
    rw [kinForm, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [h.2.2 n]
    simp [R, Lattice.lapSymbol, map_mul, show conj (2:ℂ) = 2 from map_ofNat _ 2]
    ring
  have left : inner2 (fun x => (g x : ℂ)) U = Complex.ofReal (∫ x, g x / r x ∂μcell) := by
    rw [← integral_complex_ofReal]
    unfold inner2
    apply integral_congr_ae
    filter_upwards with x
    simp [U, div_eq_mul_inv]
  have right (i : Fin 3) : inner2 (covGrad L 0 hr i) (covGrad L 0 hu i) =
      -Complex.ofReal (∫ x, ‖covGrad L 0 hr i x‖^2 / (r x)^2 ∂μcell) := by
    rw [← Complex.ofReal_neg, ← integral_neg, ← integral_complex_ofReal]
    unfold inner2
    apply integral_congr_ae
    filter_upwards [covGrad_inv_of_floor L hr hm floor i] with x hx
    change covGrad L 0 hu i x = _ at hx
    rw [hx]
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      neg_div, mul_neg, ← mul_div_assoc, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [← left, pairing, kinForm_eq_covGrad L 0 hr hu]
  simp only [right, Finset.sum_neg_distrib, Complex.ofReal_sum]
  ring

theorem reciprocal_laplacian_nonneg {L : Lattice} {r g : Cell → ℝ} (h : IsLaplacian L r g)
    (hr : MemH1 (fun x => (r x : ℂ))) (hg : MemLp g 2 μcell)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ r x) :
    0 ≤ ∫ x, g x / r x ∂μcell := by
  rw [reciprocal_laplacian h hr hg hm floor]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity

end ThermalCrystals.ContinuumTarget
