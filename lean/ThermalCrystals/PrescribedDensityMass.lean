module

public import ThermalCrystals.Laplacian
public import ThermalCrystals.Uniqueness.Fourier
public import ThermalCrystals.ReferenceMeasure
public import ThermalCrystals.FourierCoefficients

/-! The constant added to the fixed-point map so that a fixed point has the prescribed mass. -/

open MeasureTheory Filter
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity

/-- The difference `∫ (r - d)` of the masses, with respect to the volume of the cell. -/
def massError (L : Lattice) (r d : Cell → ℝ) : ℝ :=
  ∫ x, r x - d x ∂cellMeasure L

/-- The fixed-point map at chemical potential zero: the potential given by the orbital identity
with the prescribed Laplacian `g`, plus a multiple of the mass difference. -/
def correctedPotential (L : Lattice) (c : ℝ) (d g r e τ : Cell → ℝ) (x : Cell) : ℝ :=
  (g x / 4 + e x - τ x) / r x + c * massError L r d

/-- A periodic Laplacian has mean zero. -/
theorem laplacian_mean_zero {L : Lattice} {r g : Cell → ℝ} (h : IsLaplacian L r g) :
    (∫ x, g x ∂μcell) = 0 := by
  have h₀ := h.2.2 (0 : Fin 3 → ℤ)
  have hsym : L.lapSymbol 0 = 0 := by
    simp [Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]
  simpa [hsym, coeff, UnitAddTorus.mFourier_zero, integral_complex_ofReal] using h₀

/-- A periodic harmonic function of mean zero vanishes. -/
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

/-- At a fixed point the density is the prescribed one. The orbital identity first shows that the
masses agree. -/
theorem fixedPoint_density {L : Lattice} {c : ℝ} (hc : 0 < c)
    {r d gᵣ g v e τ : Cell → ℝ} (hr : IsLaplacian L r gᵣ) (hd : IsLaplacian L d g)
    (hpos : ∀ᵐ x ∂μcell, 0 < r x) (hrmass : 0 < ∫ x, r x ∂μcell)
    (orbital : ∀ᵐ x ∂μcell, gᵣ x / 4 = v x * r x + τ x - e x)
    (fixed : v =ᵐ[μcell] correctedPotential L c d g r e τ) :
    r =ᵐ[μcell] d := by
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
  have hm : (∫ x, r x - d x ∂μcell) = 0 := by
    rw [massError, cellMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul] at hmass
    exact (mul_eq_zero.mp hmass).resolve_left (vol_pos L).ne'
  have hz := harmonic_ae_zero diff (by
    filter_upwards [equation] with x hx
    simpa [hmass] using hx) hm
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

end ThermalCrystals.PrescribedDensity
