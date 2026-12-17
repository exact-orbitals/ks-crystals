import ThermalCrystals.Laplacian
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.WeakDensityFloor

/-! The constant mass correction in the direct continuum inverse.
The forward and prescribed densities are physical densities. Their mismatch
is integrated against physical volume, including for a non-unit lattice. -/

open MeasureTheory Filter
noncomputable section
namespace ThermalCrystals.ContinuumTarget

/-- The scalar added to the fixed-point map uses physical mass. -/
def massError (L : Lattice) (r d : Cell → ℝ) : ℝ :=
  ∫ x, r x - d x ∂cellMeasure L

/-- Zero-chemical-level fixed-point map at a prescribed Laplacian. The
spectral energy density uses the same gauge as the potential. -/
def correctedPotential (L : Lattice) (c : ℝ) (d g r e τ : Cell → ℝ) (x : Cell) : ℝ :=
  (g x / 4 + e x - τ x) / r x + c * massError L r d

private theorem lapSymbol_ne_zero (L : Lattice) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    L.lapSymbol n ≠ 0 := by
  intro h
  have hs : (∑ i, (L.momentum 0 n i) ^ 2) = 0 := by
    unfold Lattice.lapSymbol Lattice.kin at h
    linarith
  have hm : L.momentum 0 n = 0 := by
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (L.momentum 0 n j))).mp hs i (Finset.mem_univ i))
  have hw : (Matrix.transpose L.A⁻¹).mulVec (fun i => (n i : ℝ)) = 0 := by
    simpa [Lattice.momentum, Real.pi_ne_zero] using hm
  have hu := congrArg (Matrix.transpose L.A).mulVec hw
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hu
  apply hn
  funext i
  change n i = 0
  have hi : (n i : ℝ) = 0 := congrFun hu i
  exact_mod_cast hi

theorem laplacian_mean_zero {L : Lattice} {r g : Cell → ℝ} (h : IsLaplacian L r g) :
    (∫ x, g x ∂μcell) = 0 := by
  have h₀ := h.2.2 (0 : Fin 3 → ℤ)
  have hsym : L.lapSymbol 0 = 0 := by
    simp [Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]
  simpa [hsym, coeff, UnitAddTorus.mFourier_zero, integral_complex_ofReal] using h₀

/-- A zero-mean periodic harmonic distribution vanishes. Only integrability
is used, so this also applies to differences of continuous target densities. -/
theorem harmonic_ae_zero {L : Lattice} {f g : Cell → ℝ} (h : IsLaplacian L f g)
    (hg : g =ᵐ[μcell] 0) (hm : (∫ x, f x ∂μcell) = 0) : f =ᵐ[μcell] 0 := by
  have hz := Uniqueness.ae_zero_of_coeff_zero h.1.ofReal (fun n => by
    by_cases hn : n = 0
    · subst n
      simp [coeff, UnitAddTorus.mFourier_zero, integral_complex_ofReal, hm]
    · have hi : coeff (fun x => (g x : ℂ)) n = 0 := by
        unfold coeff
        calc
          _ = ∫ _ : Cell, (0 : ℂ) ∂μcell := by
            apply integral_congr_ae
            filter_upwards [hg] with x hx
            change g x = 0 at hx
            simp [hx]
          _ = 0 := by simp
      rw [h.2.2 n] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr (lapSymbol_ne_zero L hn)))
  filter_upwards [hz] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- At an actual fixed point the orbital equation first forces the physical
mass error to vanish, then forces equality with the prescribed density. -/
theorem fixedPoint_density {L : Lattice} {c : ℝ} (hc : 0 < c)
    {r d gᵣ g v e τ : Cell → ℝ} (hr : IsLaplacian L r gᵣ) (hd : IsLaplacian L d g)
    (hpos : ∀ᵐ x ∂μcell, 0 < r x) (hrmass : 0 < ∫ x, r x ∂μcell)
    (orbital : ∀ᵐ x ∂μcell, gᵣ x / 4 = v x * r x + τ x - e x)
    (fixed : v =ᵐ[μcell] correctedPotential L c d g r e τ) :
    massError L r d = 0 ∧ r =ᵐ[μcell] d := by
  have diff : IsLaplacian L (fun x => r x - d x) (fun x => gᵣ x - g x) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using isLaplacian_add hr (isLaplacian_smul (-1) hd)
  have equation : (fun x => gᵣ x - g x) =ᵐ[μcell] fun x => (4 * c * massError L r d) * r x := by
    filter_upwards [hpos, orbital, fixed] with x hx hο hφ
    change v x = (g x / 4 + e x - τ x) / r x + c * massError L r d at hφ
    rw [hφ, add_mul, div_mul_cancel₀ _ hx.ne'] at hο
    linarith only [hο]
  have hmean := laplacian_mean_zero diff
  rw [integral_congr_ae equation, integral_const_mul] at hmean
  have hmass : massError L r d = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hmean).resolve_right hrmass.ne')).resolve_left (by positivity)
  refine ⟨hmass, ?_⟩
  have hm : (∫ x, r x - d x ∂μcell) = 0 := by
    rw [massError, cellMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul] at hmass
    exact (mul_eq_zero.mp hmass).resolve_left (vol_pos L).ne'
  have hz := harmonic_ae_zero diff (by
    filter_upwards [equation] with x hx
    simpa [hmass] using hx) hm
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

end ThermalCrystals.ContinuumTarget
