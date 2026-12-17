import ThermalCrystals.SectorKinetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Physical translation rate for a many-body column

Parseval uses the spin-resolved orthonormal modes in physical configuration
volume. The shift length is Cartesian, including on a non-orthogonal lattice.
-/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate Topology

namespace ThermalCrystals.SharedWard

variable {N : ℕ}

theorem phase_axis_exp (S : Lattice) (n : SectorFreq N) (i : Fin N) (j : Fin 3) (t : ℝ) :
    sectorPhase S n (sectorAxis i j t) = exp (I * ((t * S.momentum 0 (n i) j : ℝ) : ℂ)) := by
  rw [sectorPhase_axis, Uniqueness.lift_mFourier_exp]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [PiLp.smul_apply]
    ring
  · intro k _ hk
    simp [PiLp.smul_apply, hk]
  · simp

private theorem mass_sum (S : Lattice) (u : SpaceSpinL2 S N) :
    HasSum (fun a : SectorSpin N × SectorFreq N => ‖sectorCoeff S u a.1 a.2‖^2) (‖u‖^2) := by
  have ip : (inner ℂ u u).re = ‖u‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖u‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ip] using Complex.hasSum_re (sector_parseval S u u)

private theorem energy_sum (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    HasSum (fun a : SectorSpin N × SectorFreq N => sectorSymbol S a.2 * ‖sectorCoeff S u a.1 a.2‖^2)
      (sectorKin S u u).re := by
  have hs (s : SectorSpin N) : Summable fun n => sectorSymbol S n * ‖sectorCoeff S u s n‖^2 := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _)) _ (hu s)
    intro n
    gcongr
    linarith [sectorSymbol_nonneg S n]
  have h := (summable_prod_of_nonneg (f := fun a : SectorSpin N × SectorFreq N =>
    sectorSymbol S a.2 * ‖sectorCoeff S u a.1 a.2‖^2)
    (fun a => mul_nonneg (sectorSymbol_nonneg S a.2) (sq_nonneg _))).mpr ⟨hs, (hasSum_fintype _).summable⟩
  convert h.hasSum using 1
  rw [h.tsum_prod' hs, tsum_fintype]
  simp [sectorKin, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum, ← Complex.ofReal_sum]

private theorem axis_coefficient_bound (S : Lattice) (u : SpaceSpinL2 S N)
    (i : Fin N) (j : Fin 3) (t : ℝ) (s : SectorSpin N) (n : SectorFreq N) :
    ‖sectorCoeff S (sectorTranslate S (sectorAxis i j t) u - u) s n‖^2 ≤
      t^2 * S.momentum 0 (n i) j ^ 2 * ‖sectorCoeff S u s n‖^2 := by
  have bd := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*S.momentum 0 (n i) j)
  rw [← phase_axis_exp] at bd
  have coef : sectorCoeff S (sectorTranslate S (sectorAxis i j t) u - u) s n =
      (sectorPhase S n (sectorAxis i j t)-1) * sectorCoeff S u s n := by
    rw [show sectorCoeff S (sectorTranslate S (sectorAxis i j t) u - u) s n =
      sectorCoeff S (sectorTranslate S (sectorAxis i j t) u) s n - sectorCoeff S u s n from
      inner_sub_right .., sectorCoeff_translate]
    ring
  rw [coef, norm_mul, mul_pow]
  calc
    _ ≤ ‖t*S.momentum 0 (n i) j‖^2 * ‖sectorCoeff S u s n‖^2 := by gcongr
    _ = _ := by simp [Real.norm_eq_abs,mul_pow]

/-- All particle and direction increments together cost one kinetic energy.
The bound has no factor proportional to the number of particles. -/
theorem sector_all_axis_displacements (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u)
    (t : ℝ) : (∑ i : Fin N, ∑ j : Fin 3, ‖sectorTranslate S (sectorAxis i j t) u - u‖^2) ≤
        (2*t^2) * (sectorKin S u u).re := by
  have left := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      mass_sum S (sectorTranslate S (sectorAxis i j t) u - u)
  apply hasSum_le _ left ((energy_sum S u hu).mul_left (2*t^2))
  intro ⟨s,n⟩
  calc
    _ ≤ ∑ i : Fin N, ∑ j : Fin 3, t^2*S.momentum 0 (n i) j^2*‖sectorCoeff S u s n‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => axis_coefficient_bound S u i j t s n
    _ = _ := by
      simp [sectorSymbol, Lattice.kin, ← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- Spectral derivative of a translated H¹ ket against an arbitrary physical L² bra. -/
def axisPairDerivative (S : Lattice) (v u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) : ℂ :=
  ∑' a : SectorSpin N × SectorFreq N, conj (sectorCoeff S v a.1 a.2) *
    (I * (S.momentum 0 (a.2 i) j : ℂ) * sectorCoeff S u a.1 a.2)

/-- Differentiating the weak pairing needs a derivative only on the translated
ket; the bra may contain the free kinetic operator on a Gibbs eigenfunction. -/
theorem sector_axis_pair_deriv (S : Lattice) (v u : SpaceSpinL2 S N) (hu : sectorMemH1 S u)
    (i : Fin N) (j : Fin 3) :
    HasDerivAt (fun t => inner ℂ v (sectorTranslate S (sectorAxis i j t) u))
      (axisPairDerivative S v u i j) 0 := by
  let p (a : SectorSpin N × SectorFreq N) := S.momentum 0 (a.2 i) j
  let c (a : SectorSpin N × SectorFreq N) := conj (sectorCoeff S v a.1 a.2) * sectorCoeff S u a.1 a.2
  let g a (t : ℝ) := c a * exp (I * ((t*p a : ℝ):ℂ))
  let dg a (t : ℝ) := g a t * (I * (p a : ℂ))
  have series (t : ℝ) : HasSum (fun a => g a t) (inner ℂ v (sectorTranslate S (sectorAxis i j t) u)) := by
    apply (sector_parseval S v (sectorTranslate S (sectorAxis i j t) u)).congr_fun
    rintro ⟨s,n⟩
    simp only [g,c,p,sectorCoeff_translate,phase_axis_exp]
    ring
  have ident : (fun t => ∑' a, g a t) = fun t => inner ℂ v (sectorTranslate S (sectorAxis i j t) u) :=
    funext fun t => (series t).tsum_eq
  have deriv (a t) : HasDerivAt (g a) (dg a t) t := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (p a:ℂ)).const_mul I).cexp
    convert h.const_mul (c a) using 1 <;> simp [g,dg]; ring
  let z (a : SectorSpin N × SectorFreq N) := ‖sectorCoeff S v a.1 a.2‖^2 +
    2 * (sectorSymbol S a.2 * ‖sectorCoeff S u a.1 a.2‖^2)
  have sz : Summable z := (mass_sum S v).summable.add ((energy_sum S u hu).summable.mul_left 2)
  have bd (a t) : ‖dg a t‖ ≤ z a := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun k => S.kin 0 (a.2 k))
      (fun k _ => by unfold Lattice.kin; positivity) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun k => S.momentum 0 (a.2 i) k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    change _ ≤ sectorSymbol S a.2 at h₁
    unfold Lattice.kin at h₁
    have hp : p a ^ 2 ≤ 2 * sectorSymbol S a.2 := by dsimp only [p]; linarith
    have hs := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖sectorCoeff S u a.1 a.2‖)
    simp [dg,g,c,z,Complex.norm_exp,Real.norm_eq_abs]
    nlinarith [sq_abs (p a),sq_nonneg (‖sectorCoeff S v a.1 a.2‖ - ‖sectorCoeff S u a.1 a.2‖ * |p a|),
      sq_nonneg (‖sectorCoeff S u a.1 a.2‖ * p a),sq_nonneg ‖sectorCoeff S v a.1 a.2‖]
  have hd := hasDerivAt_tsum sz deriv bd (series 0).summable (0:ℝ)
  rw [ident] at hd
  convert hd using 1
  apply tsum_congr
  intro a
  simp [dg,g,c,p]
  ring

/-- Move a tagged translation from the ket to the bra by reversing its sign. -/
theorem axis_pair_flip (S : Lattice) (v u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) (t : ℝ) :
    inner ℂ v (sectorTranslate S (sectorAxis i j t) u) =
      conj (inner ℂ u (sectorTranslate S (sectorAxis i j (-t)) v)) := by
  apply (sector_parseval S v (sectorTranslate S (sectorAxis i j t) u)).unique
  apply ((RCLike.hasSum_conj' ℂ).mpr (sector_parseval S u (sectorTranslate S (sectorAxis i j (-t)) v))).congr_fun
  rintro ⟨s,n⟩
  simp [sectorCoeff_translate, phase_axis_exp, ← Complex.exp_conj]
  ring

end ThermalCrystals.SharedWard
