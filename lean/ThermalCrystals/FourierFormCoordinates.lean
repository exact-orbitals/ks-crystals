import ThermalCrystals.Passage
import ThermalCrystals.PassageLpShift
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Hilbert coordinates for the physical cell form domain

A square-summable coefficient sequence represents an H¹ vector after division
by the square root of the inhomogeneous Fourier weight. Synthesis is a compact
complex-linear injection into the fixed physical cell L² space. Its range is
exactly the Fourier H¹ domain of the Bloch forms.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.Passage

/-- Ordinary complex ℓ² coordinates for the reduced Fourier H¹ form domain. -/
abbrev FourierH1 := lp (fun _ : Fin 3 → ℤ => ℂ) 2

local notation "H" => Lp ℂ 2 μcell
local notation "w" => (fun n : Fin 3 → ℤ => (1:ℝ) + ∑ i, (n i : ℝ)^2)

private theorem root_pos (n : Fin 3 → ℤ) : 0 < Real.sqrt (w n) := by positivity

private theorem inv_sqrt_weight_le_one (n : Fin 3 → ℤ) : (Real.sqrt (w n))⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  simp only [one_pow, le_add_iff_nonneg_right]
  positivity

/-- Synthesis into the actual physical L² space using the Haar Fourier basis. -/
def h1Synthesis : FourierH1 →L[ℂ] H :=
  let T (n : Fin 3 → ℤ) : ℂ →L[ℂ] ℂ := ((Real.sqrt (w n))⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let b := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hb (n) : ‖T n‖ ≤ 1 := by
    simpa [T, norm_smul, abs_of_nonneg (root_pos n).le] using inv_sqrt_weight_le_one n
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (lp.mapCLM 2 T zero_le_one hb)

/-- Formula for the reduced Fourier coefficient of a synthesized H¹ vector. -/
theorem coeff_h1Synthesis (u : FourierH1) (n : Fin 3 → ℤ) :
    coeff (h1Synthesis u : H) n = ((Real.sqrt (w n))⁻¹ : ℂ) * u n := by
  rw [coeff_coeFn_eq_repr]
  change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm _)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem weight_coeff_sq (u : FourierH1) (n : Fin 3 → ℤ) :
    w n * ‖coeff (h1Synthesis u : H) n‖^2 = ‖u n‖^2 := by
  have hn := root_pos n
  have hsq : (Real.sqrt (w n))^2 = w n := Real.sq_sqrt (by positivity)
  rw [coeff_h1Synthesis, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, mul_pow]
  field_simp [hn.ne']
  nlinarith only [hsq]

/-- The Hilbert norm in Fourier coordinates is exactly the physical H¹ energy. -/
theorem h1Synthesis_energy (u : FourierH1) : cellEnergy (h1Synthesis u : H) = ‖u‖^2 := by
  unfold cellEnergy
  simp_rw [weight_coeff_sq]
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u).symm

theorem h1Synthesis_memH1 (u : FourierH1) : MemH1 (h1Synthesis u : H) := by
  refine ⟨Lp.memLp _, ?_⟩
  simp_rw [weight_coeff_sq]
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.property

/-- Every actual raw H¹ representative comes from Fourier coordinates up to
Haar-a.e. equality. Its L² class is attained exactly. -/
theorem exists_h1Synthesis {f : Cell → ℂ} (hf : MemH1 f) :
    ∃ u : FourierH1, h1Synthesis u = cellToLp hf.1 := by
  let a (n : Fin 3 → ℤ) := (Real.sqrt (w n) : ℂ) * coeff f n
  have hs (n) : ‖a n‖^2 = w n * ‖coeff f n‖^2 := by
    simp [a, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ w n)]
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hs] using hf.2
  let u : FourierH1 := ⟨a, ha⟩
  refine ⟨u, (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective ?_⟩
  apply lp.ext
  funext n
  rw [← coeff_coeFn_eq_repr, ← coeff_eq_repr hf.1, coeff_h1Synthesis]
  change _ * ((Real.sqrt (w n) : ℂ) * coeff f n) = _
  have hne : (Real.sqrt (w n) : ℂ) ≠ 0 := by exact_mod_cast (root_pos n).ne'
  field_simp

/-- The cell Rellich theorem applies to the image of the closed Fourier
coordinate unit ball. -/
theorem h1Synthesis_compact : IsCompactOperator h1Synthesis := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact h1Synthesis.toLinearMap zero_lt_one).mpr
  refine ⟨_, isCompact_h1_ball 1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨h1Synthesis_memH1 u, ?_⟩
  change cellEnergy (h1Synthesis u : H) ≤ 1
  rw [h1Synthesis_energy]
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  nlinarith [norm_nonneg u]

end ThermalCrystals.Passage
