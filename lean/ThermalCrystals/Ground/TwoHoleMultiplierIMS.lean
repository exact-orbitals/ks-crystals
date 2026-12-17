import ThermalCrystals.Ground.TwoHoleFrozenForm

/-! # Single-multiplier localization on the physical H¹ form domain -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.GateKinetic

open PhysicalBoundary
open private weakD_mult mult_comm from ThermalCrystals.SmoothGateKinetic
open private kin_of_gradient_coeff from ThermalCrystals.SectorKinetic

variable {N : ℕ} {S : Lattice} {g : Rep N}

/-- Continuous first physical derivatives, including through the periodic seams. The
configuration torus is compact, so the multiplier and its derivatives are bounded. -/
structure FirstDerivatives (S : Lattice) (g : Rep N) where
  d : Fin N → Fin 3 → Rep N
  first : ∀ i j, WardPilot.Along S i j g (d i j)

/-- A smooth gate with diagonal second derivatives has the same first derivatives. -/
def Derivatives.toFirst (G : Derivatives S g) : FirstDerivatives S g := ⟨G.d, G.first⟩

private theorem memH1_of_coeff (v : SpaceSpinL2 S N) (D : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hD : ∀ i j s m, sectorCoeff S (D i j) s m =
      sectorGradFactor S i j m * sectorCoeff S v s m) : sectorMemH1 S v := by
  intro s
  have mass (u : SpaceSpinL2 S N) := (sectorMode_orthonormal S s).inner_products_summable u
  have h := (mass v).add ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => (mass (D i j)).hasSum).summable)
  refine h.congr fun m => ?_
  change ‖sectorCoeff S v s m‖^2 + ∑ i, ∑ j, ‖sectorCoeff S (D i j) s m‖^2 = _
  simp only [hD, norm_mul, mul_pow, ← Finset.sum_mul, sectorGradFactor_normSq_sum]
  ring

/-- A C¹ multiplier maps H¹ to H¹ and obeys the weak Cartesian product rule there. -/
theorem FirstDerivatives.mult_H1 (G : FirstDerivatives S g) (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) :
    sectorMemH1 S (mult S g u) ∧ ∀ i j, hardySectorGradient S (mult S g u) i j =
      mult S (G.d i j) u + mult S g (hardySectorGradient S u i j) := by
  let D i j := mult S (G.d i j) u + mult S g (hardySectorGradient S u i j)
  have hc (i j s m) : sectorCoeff S (D i j) s m =
      sectorGradFactor S i j m * sectorCoeff S (mult S g u) s m :=
    weakD_mult S i j g _ (G.first i j) u _ (sectorCoeff_hardySectorGradient S u hu i j) s m
  have hv := memH1_of_coeff (mult S g u) D hc
  exact ⟨hv, fun i j => sector_ext_coeff S fun s m =>
    (sectorCoeff_hardySectorGradient S _ hv i j s m).trans (hc i j s m).symm⟩

private theorem kin_by_first {u v : SpaceSpinL2 S N}
    (hu : sectorMemH1 S u) (hv : sectorMemH1 S v) : sectorKin S u v =
      (1/2 : ℂ) * ∑ i, ∑ j, inner ℂ (hardySectorGradient S u i j) (hardySectorGradient S v i j) :=
  kin_of_gradient_coeff S u v _ _ (sectorCoeff_hardySectorGradient S u hu)
    (sectorCoeff_hardySectorGradient S v hv)

/-- The H¹ localization identity for one real multiplier, with the physical factor ½. -/
theorem FirstDerivatives.ims (G : FirstDerivatives S g) (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) :
    (sectorKin S (mult S g u) (mult S g u)).re =
      (sectorKin S u (mult S g (mult S g u))).re +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖mult S (G.d i j) u‖ ^ 2 := by
  obtain ⟨hgu, first⟩ := G.mult_H1 u hu
  obtain ⟨hggu, second⟩ := G.mult_H1 _ hgu
  have row (i j) :
      (inner ℂ (hardySectorGradient S (mult S g u) i j) (hardySectorGradient S (mult S g u) i j)).re =
      (inner ℂ (hardySectorGradient S u i j) (hardySectorGradient S (mult S g (mult S g u)) i j)).re +
        ‖mult S (G.d i j) u‖ ^ 2 := by
    let A := mult S (G.d i j) u
    let B := mult S g (hardySectorGradient S u i j)
    rw [second, first, mult_comm S (G.d i j) g u]
    rw [inner_add_right (hardySectorGradient S u i j), ← mult_symm S g (hardySectorGradient S u i j),
      ← mult_symm S g (hardySectorGradient S u i j)]
    change (inner ℂ (A + B) (A + B)).re = (inner ℂ B A + inner ℂ B (A + B)).re + ‖A‖^2
    simp only [inner_add_left, inner_add_right, Complex.add_re]
    have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) A B)
    simp only [Complex.conj_re] at h
    have hs : (inner ℂ A A).re = ‖A‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) A
    linarith only [h, hs]
  rw [kin_by_first hgu hgu, kin_by_first hu hggu]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.re_ofReal_mul, Complex.re_sum, row, Finset.sum_add_distrib, mul_add]

/-- The absolute mixed form is summable whenever both diagonal energies are summable. -/
theorem norm_sectorKin_le_energy {u v : SpaceSpinL2 S N} (hu : sectorMemH1 S u)
    (hv : sectorMemH1 S v) : ‖sectorKin S u v‖ ≤ (sectorKin S u u).re + (sectorKin S v v).re := by
  let U := hardySectorGradient S u
  let V := hardySectorGradient S v
  have product (a b : ℝ) : a * b ≤ a^2 + b^2 := by nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]
  have row (i j) : ‖inner ℂ (U i j) (V i j)‖ ≤ ‖U i j‖ ^ 2 + ‖V i j‖ ^ 2 :=
    (norm_inner_le_norm (U i j) (V i j)).trans (product _ _)
  have sum : ‖∑ i, ∑ j, inner ℂ (U i j) (V i j)‖ ≤
      (∑ i, ∑ j, ‖U i j‖ ^ 2) + ∑ i, ∑ j, ‖V i j‖ ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => row i j))
  rw [kin_by_first hu hv, norm_mul, norm_div]
  norm_num only [norm_one, Complex.norm_ofNat]
  change 1 / 2 * ‖∑ i, ∑ j, inner ℂ (U i j) (V i j)‖ ≤ _
  have hU : (∑ i, ∑ j, ‖U i j‖ ^ 2) = _ := hardySectorGradient_total S u hu
  have hV : (∑ i, ∑ j, ‖V i j‖ ^ 2) = _ := hardySectorGradient_total S v hv
  linarith only [sum, hU, hV]

/-- A sector energy estimate for summing the product rule over an ensemble. -/
theorem FirstDerivatives.kinetic_le (G : FirstDerivatives S g) (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) : (sectorKin S (mult S g u) (mult S g u)).re ≤
      (∑ i, ∑ j, ‖mult S (G.d i j) u‖^2) + 2 * ‖mult S g‖^2 * (sectorKin S u u).re := by
  obtain ⟨hv, prod⟩ := G.mult_H1 u hu
  have row (i j) : ‖hardySectorGradient S (mult S g u) i j‖^2 ≤
      2 * ‖mult S (G.d i j) u‖^2 + (2 * ‖mult S g‖^2) * ‖hardySectorGradient S u i j‖^2 := by
    let a := ‖mult S (G.d i j) u‖
    let b := ‖mult S g‖ * ‖hardySectorGradient S u i j‖
    have h : ‖hardySectorGradient S (mult S g u) i j‖ ≤ a + b := by
      rw [prod i j]
      apply (norm_add_le _ _).trans
      exact add_le_add_right ((mult S g).le_opNorm (hardySectorGradient S u i j)) a
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    dsimp only [a,b] at *
    nlinarith only [hh, sq_nonneg (‖mult S (G.d i j) u‖ - ‖mult S g‖ * ‖hardySectorGradient S u i j‖)]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => row i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hardySectorGradient_total S _ hv,
    hardySectorGradient_total S _ hu] at sum
  linarith only [sum]

end ThermalCrystals.GateKinetic
