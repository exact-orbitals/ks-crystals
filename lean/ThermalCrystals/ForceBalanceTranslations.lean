module

public import ThermalCrystals.SectorKinetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Translations of one electron

The matrix elements of an `H¹` function translated in one electron are differentiable. This is
proved with Parseval's identity. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate Topology

namespace ThermalCrystals.ForceBalance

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

/-- The derivative at zero of the matrix element of `v` with `u` translated in electron `i`, as a
Fourier sum. -/
def axisPairDerivative (S : Lattice) (v u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) : ℂ :=
  ∑' a : SectorSpin N × SectorFreq N, conj (sectorCoeff S v a.1 a.2) *
    (I * (S.momentum 0 (a.2 i) j : ℂ) * sectorCoeff S u a.1 a.2)

/-- The matrix element is differentiable at zero. Only `u` must be in `H¹`; `v` is any square
integrable function. -/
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
  have sz : Summable z := (hasSum_norm_sectorCoeff_sq S v).summable.add ((energy_sum S u hu).summable.mul_left 2)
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

/-- A translation can be moved to the other factor with the opposite sign. -/
theorem axis_pair_flip (S : Lattice) (v u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) (t : ℝ) :
    inner ℂ v (sectorTranslate S (sectorAxis i j t) u) =
      conj (inner ℂ u (sectorTranslate S (sectorAxis i j (-t)) v)) := by
  apply (sector_parseval S v (sectorTranslate S (sectorAxis i j t) u)).unique
  apply ((RCLike.hasSum_conj' ℂ).mpr (sector_parseval S u (sectorTranslate S (sectorAxis i j (-t)) v))).congr_fun
  rintro ⟨s,n⟩
  simp [sectorCoeff_translate, phase_axis_exp, ← Complex.exp_conj]
  ring

end ThermalCrystals.ForceBalance
