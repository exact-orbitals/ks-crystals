module

public import ThermalCrystals.QuotientCovGradient
public import ThermalCrystals.CriticalCellSobolev

/-! # The gradient of a density with Laplacian in L² is in L⁶ -/

@[expose] public noncomputable section
open MeasureTheory Complex Filter
open scoped ENNReal
namespace ThermalCrystals.Quotient

/-- The constant that bounds the weighted Fourier coefficients of the gradient by those of the
density and its Laplacian. -/
def densityGradFactor (L : Lattice) : ℝ := 7 + (2 * kinCoercConst L)⁻¹

private theorem factor_pos (L : Lattice) : 0 < densityGradFactor L := by
  have := kinCoercConst_pos L
  unfold densityGradFactor
  positivity

private theorem frequency_bound (L : Lattice) (n : Fin 3 → ℤ) (i : Fin 3) :
    (1 + ∑ j : Fin 3, (n j : ℝ)^2) * (L.momentum 0 n i)^2 ≤
      densityGradFactor L * (1 + (L.lapSymbol n)^2) := by
  let s := ∑ j : Fin 3, (L.momentum 0 n j)^2
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : (L.momentum 0 n i)^2 ≤ s := Finset.single_le_sum
    (f := fun j => (L.momentum 0 n j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he : L.lapSymbol n = -s := by simp [Lattice.lapSymbol, Lattice.kin, s]
  have hlo := kin_ge_of_mem_BZ L (κ := 0) (by simp [BZ, Set.mem_pi]) n
  change c * (∑ j : Fin 3, (n j : ℝ)^2) - 6*c ≤ (1/2)*s at hlo
  have hw : 1 + ∑ j : Fin 3, (n j : ℝ)^2 ≤ 7 + s / (2*c) := by
    have hh : (1 + ∑ j : Fin 3, (n j : ℝ)^2) - 7 ≤ s / (2*c) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
      linarith
    linarith
  have hinv : 0 < (2*c)⁻¹ := by positivity
  change _ ≤ (7+(2*c)⁻¹) * (1+(L.lapSymbol n)^2)
  rw [he, neg_sq]
  calc
    _ ≤ (7 + s / (2*c)) * s :=
      mul_le_mul hw hi (sq_nonneg _) (by positivity)
    _ ≤ _ := by rw [div_eq_mul_inv]; nlinarith only [sq_nonneg (s-1), hinv.le]

private theorem coeff_lap_sq (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (n : Fin 3 → ℤ) :
    ‖coeff (fun x => (g x : ℂ)) n‖^2 = (L.lapSymbol n)^2 * ‖coeff (fun x => (ρ x : ℂ)) n‖^2 := by
  rw [h.2.2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem hasSum_density (f : Cell → ℝ) (hf : MemLp f 2 μcell) :
    HasSum (fun n => ‖coeff (fun x => (f x : ℂ)) n‖^2) (lpNorm f 2 μcell ^ 2) := by
  have hn : lpNorm f 2 μcell ^ 2 = ∫ x, ‖f x‖^2 ∂μcell := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
    norm_num
  rw [hn]
  have hh := @parseval (fun x => (f x : ℂ)) (Complex.ofRealCLM.comp_memLp' hf)
  simpa only [Complex.norm_real] using hh

private theorem weighted_gradient_bound (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (i : Fin 3) (n : Fin 3 → ℤ) :
    (1 + ∑ j : Fin 3, (n j : ℝ)^2) * ((L.momentum 0 n i)^2 * ‖coeff (fun x => (ρ x : ℂ)) n‖^2) ≤
    densityGradFactor L * (‖coeff (fun x => (ρ x : ℂ)) n‖^2 + ‖coeff (fun x => (g x : ℂ)) n‖^2) := by
  rw [coeff_lap_sq L h]
  calc
    _ = ((1 + ∑ j : Fin 3, (n j : ℝ)^2) * (L.momentum 0 n i)^2) * ‖coeff (fun x => (ρ x : ℂ)) n‖^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (frequency_bound L n i) (sq_nonneg _)).trans_eq (by ring)

/-- A function in `L²` with Laplacian in `L²` is in H¹. -/
theorem memH1_of_isLaplacian_L2 (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) : MemH1 (fun x => (ρ x : ℂ)) := by
  apply memH1_of_summable_gradient_sq L (Complex.ofRealCLM.comp_memLp' hρ)
  intro i
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (((hasSum_density ρ hρ).add (hasSum_density g hg)).mul_left (densityGradFactor L)).summable
  apply le_trans _ (weighted_gradient_bound L h i n)
  exact le_mul_of_one_le_left (by positivity) (by have := Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin 3 => (n j : ℝ)^2) (fun j _ => sq_nonneg _); linarith)

/-- The partial derivatives of a function `ρ` with Laplacian `g`, both in `L²`, are in H¹ and in
`L⁶`, with `L⁶` norm at most a constant times `‖ρ‖₂ + ‖g‖₂`. -/
theorem density_gradient_L6 :
    ∃ C₆ > (0 : ℝ), ∀ (L : Lattice) (ρ g : Cell → ℝ) (h : IsLaplacian L ρ g)
      (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) (i : Fin 3),
      let d := covGrad L 0 (memH1_of_isLaplacian_L2 L h hρ hg) i
      MemH1 (d : Cell → ℂ) ∧ MemLp (d : Cell → ℂ) 6 μcell ∧
      lpNorm (d : Cell → ℂ) 6 μcell ≤ C₆ * Real.sqrt (densityGradFactor L) *
        (lpNorm ρ 2 μcell + lpNorm g 2 μcell) := by
  obtain ⟨C,hC,hsob⟩ := fourier_h1_lpNorm_six
  refine ⟨C,hC,?_⟩
  intro L ρ g h hρ hg i
  let d := covGrad L 0 (memH1_of_isLaplacian_L2 L h hρ hg) i
  let E (n : Fin 3 → ℤ) := (1 + ∑ j : Fin 3, (n j : ℝ)^2) * ‖coeff d n‖^2
  have hb := ((hasSum_density ρ hρ).add (hasSum_density g hg)).mul_left (densityGradFactor L)
  have hle (n : Fin 3 → ℤ) : E n ≤ densityGradFactor L *
      (‖coeff (fun x => (ρ x : ℂ)) n‖^2 + ‖coeff (fun x => (g x : ℂ)) n‖^2) := by
    simpa only [E,d,coeff_covGrad,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs] using (weighted_gradient_bound L h i n)
  have hsum : Summable E := Summable.of_nonneg_of_le (fun n => by dsimp [E]; positivity) hle hb.summable
  have hd : MemH1 (d : Cell → ℂ) := ⟨Lp.memLp d,hsum⟩
  obtain ⟨h6,hb6⟩ := hsob d hd
  refine ⟨hd,h6,?_⟩
  have he := (hsum.tsum_le_tsum hle hb.summable).trans_eq hb.tsum_eq
  have hnorm : Real.sqrt (lpNorm ρ 2 μcell ^ 2 + lpNorm g 2 μcell ^ 2) ≤
      lpNorm ρ 2 μcell + lpNorm g 2 μcell := by
    apply Real.sqrt_le_iff.mpr
    have hρn : 0 ≤ lpNorm ρ 2 μcell := lpNorm_nonneg
    have hgn : 0 ≤ lpNorm g 2 μcell := lpNorm_nonneg
    exact ⟨by positivity, by nlinarith [mul_nonneg hρn hgn]⟩
  apply hb6.trans
  change C * Real.sqrt (∑' n, E n) ≤ _
  calc
    _ ≤ C * Real.sqrt (densityGradFactor L * (lpNorm ρ 2 μcell ^ 2 + lpNorm g 2 μcell ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hC.le
    _ ≤ _ := by
      rw [Real.sqrt_mul (factor_pos L).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end ThermalCrystals.Quotient
