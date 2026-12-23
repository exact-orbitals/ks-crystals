module

public import ThermalCrystals.FreeElectrons

/-!
# Fourier modes and coefficients on the cell

The Fourier modes are characters. The coefficients are linear, conjugation reflects the index, and
they are bounded by the `L¹` norm. The momentum of the mode `n` is linear in `n`, and the symbol of
the Laplacian is even and vanishes only for `n = 0`.
-/

open MeasureTheory
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals

theorem mFourier_add (n : FourierMode) (x y : Cell) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]

/-- The Fourier coefficients of a translate. -/
theorem coeff_translate (f : Cell → ℂ) (v : Cell) (n : FourierMode) :
    coeff (fun x => f (x - v)) n = UnitAddTorus.mFourier (-n) v * coeff f n := by
  unfold coeff
  rw [← integral_add_right_eq_self (μ := μcell) (fun x => UnitAddTorus.mFourier (-n) x * f (x - v)) v]
  simp only [add_sub_cancel_right, mFourier_add]
  rw [← integral_const_mul]
  congr 1; funext x; ring

/-! ## Coefficients -/

theorem coeff_zero_eq_integral (f : Cell → ℂ) : coeff f 0 = ∫ θ, f θ ∂μcell := by
  simp [coeff, UnitAddTorus.mFourier_zero]

theorem coeff_const_mul (c : ℂ) (f : Cell → ℂ) (n : FourierMode) :
    coeff (fun θ => c * f θ) n = c * coeff f n := by
  simp only [coeff, mul_left_comm _ c, integral_const_mul]

theorem coeff_conj (f : Cell → ℂ) (n : FourierMode) :
    coeff (fun θ => conj (f θ)) n = conj (coeff f (-n)) := by
  unfold coeff
  rw [← integral_conj]
  simp only [neg_neg, map_mul, UnitAddTorus.mFourier_neg]

private theorem integrable_mFourier_mul {f : Cell → ℂ} (hf : Integrable f μcell) (n : FourierMode) :
    Integrable (fun θ => UnitAddTorus.mFourier n θ * f θ) μcell :=
  hf.bdd_mul (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
    (.of_forall fun θ => (norm_mFourier_apply n θ).le)

theorem coeff_add_of_integrable {f g : Cell → ℂ} (hf : Integrable f μcell)
    (hg : Integrable g μcell) (n : FourierMode) :
    coeff (fun θ => f θ + g θ) n = coeff f n + coeff g n := by
  simp only [coeff, mul_add]
  exact integral_add (integrable_mFourier_mul hf _) (integrable_mFourier_mul hg _)

theorem coeff_sub_of_integrable {f g : Cell → ℂ} (hf : Integrable f μcell)
    (hg : Integrable g μcell) (n : FourierMode) :
    coeff (fun θ => f θ - g θ) n = coeff f n - coeff g n := by
  simp only [coeff, mul_sub]
  exact integral_sub (integrable_mFourier_mul hf _) (integrable_mFourier_mul hg _)

theorem coeff_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Cell → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μcell) (n : FourierMode) :
    coeff (fun θ => ∑ i ∈ s, f i θ) n = ∑ i ∈ s, coeff (f i) n := by
  simp only [coeff, Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_mFourier_mul (hf i hi) _

theorem norm_coeff_le (f : Cell → ℂ) (n : FourierMode) : ‖coeff f n‖ ≤ ∫ θ, ‖f θ‖ ∂μcell := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext θ
  rw [norm_mul, norm_mFourier_apply, one_mul]

/-- The weight `1 + |n|²` of the mode `n` in the `H¹` norm. -/
def modeWeight (n : FourierMode) : ℝ := 1 + ∑ i, (n i : ℝ) ^ 2

theorem one_le_modeWeight (n : FourierMode) : 1 ≤ modeWeight n := by
  unfold modeWeight
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((n i : ℝ))]

theorem modeWeight_pos (n : FourierMode) : 0 < modeWeight n := by
  linarith [one_le_modeWeight n]

/-! ## Momenta -/

/-- The factor `i pⱼ` by which the derivative along the axis `j` acts on the mode `n`. -/
def momentumFactor (L : Lattice) (n : FourierMode) (j : Fin 3) : ℂ :=
  Complex.I * (L.momentum 0 n j : ℂ)

theorem momentum_zero_neg (L : Lattice) (n : FourierMode) :
    L.momentum 0 (-n) = -L.momentum 0 n := by
  funext i
  simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

theorem momentum_zero_neg_apply (L : Lattice) (n : FourierMode) (j : Fin 3) :
    L.momentum 0 (-n) j = -L.momentum 0 n j := by
  rw [momentum_zero_neg, Pi.neg_apply]

theorem momentum_zero_add (L : Lattice) (n k : FourierMode) :
    L.momentum 0 (n + k) = L.momentum 0 n + L.momentum 0 k := by
  have h : (fun a => (((n + k) a : ℤ) : ℝ)) = (fun a => (n a : ℝ)) + fun a => (k a : ℝ) := by
    ext; simp
  simp only [Lattice.momentum, Pi.zero_apply, add_zero, h, Matrix.mulVec_add, smul_add]

theorem kin_zero_nonneg (L : Lattice) (n : FourierMode) : 0 ≤ L.kin 0 n := by
  unfold Lattice.kin; positivity

theorem lapSymbol_neg (L : Lattice) (n : FourierMode) : L.lapSymbol (-n) = L.lapSymbol n := by
  simp [Lattice.lapSymbol, Lattice.kin, momentum_zero_neg]

theorem lapSymbol_ne_zero (L : Lattice) {n : FourierMode} (hn : n ≠ 0) : L.lapSymbol n ≠ 0 := by
  intro hz
  have hs : (∑ i, (L.momentum 0 n i) ^ 2) = 0 := by
    simpa [Lattice.lapSymbol, Lattice.kin] using hz
  have hm : (Matrix.transpose L.A⁻¹).mulVec (fun i => (n i : ℝ)) = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (L.momentum 0 n j))).mp hs i (Finset.mem_univ _)
    simpa [Lattice.momentum, Real.pi_ne_zero] using sq_eq_zero_iff.mp hi
  have h := congrArg (Matrix.transpose L.A).mulVec hm
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  apply hn
  funext i
  have hi : (n i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

end ThermalCrystals
