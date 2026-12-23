module

public import ThermalCrystals.Uniqueness.Coercivity
public import ThermalCrystals.CriticalCellSobolev
public import ThermalCrystals.KineticPoincare
public import ThermalCrystals.Uniqueness.FourierFinite
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.MeasurableEigen

/-! # The inverse of the Laplacian applied to a derivative -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.ForceBalance
open Uniqueness BottomLower
local notation "Mode" => Fin 3 → ℤ

/-- The symbol of `∂_i Δ⁻¹`. It is zero at frequency zero. -/
def inverseDerivativeSymbol (L : Lattice) (i : Fin 3) (n : Mode) : ℂ :=
  Complex.I * (L.momentum 0 n i : ℂ) / (L.lapSymbol n : ℂ)

theorem inverseDerivativeSymbol_graph (L : Lattice) (i : Fin 3) (n : Mode) :
    (1 + ∑ j, (n j : ℝ)^2) * ‖inverseDerivativeSymbol L i n‖^2 ≤
      7*groundPoincareConst L + (kinCoercConst L)⁻¹ := by
  let k := L.kin 0 n
  let c := kinCoercConst L
  let P := groundPoincareConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hP : 0 < P := groundPoincareConst_pos L
  by_cases hn : n=0
  · subst n
    have hz : L.momentum 0 0 i = 0 := by simp [Lattice.momentum, Matrix.mulVec, dotProduct]
    rw [inverseDerivativeSymbol, hz]
    simpa only [Complex.ofReal_zero,mul_zero,zero_div,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      add_nonneg (mul_nonneg (by norm_num) hP.le) (inv_nonneg.mpr hc.le)
  have gap : 1 ≤ P*k := kinetic_gap L hn
  have hk : 0 < k := pos_of_mul_pos_right (zero_lt_one.trans_le gap) hP.le
  have hp : (L.momentum 0 n i)^2 ≤ 2*k := by
    have hs := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (L.momentum 0 n j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    dsimp [k,Lattice.kin]
    linarith
  have weight : 1+∑ j, (n j : ℝ)^2 ≤ (7*P+c⁻¹)*k := by
    have h := kin_ge_of_mem_BZ L (by simp [BZ,Set.mem_pi] : (0:Fin 3 → ℝ) ∈ BZ) n
    change c*(∑ j, (n j : ℝ)^2) - 6*c ≤ k at h
    have w : (∑ j, (n j : ℝ)^2)-6 ≤ k/c := (le_div_iff₀ hc).mpr (by nlinarith only [h])
    calc
      _ ≤ 7+k/c := by linarith only [w]
      _ ≤ 7*(P*k)+c⁻¹*k := by rw [div_eq_mul_inv, mul_comm k]; linarith only [gap]
      _ = _ := by ring
  change _ ≤ 7*P+c⁻¹
  rw [inverseDerivativeSymbol, norm_div, norm_mul, Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,div_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Lattice.lapSymbol]
  change _ * (_ / (-(2*k))^2) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_ne_zero (by linarith : -(2*k)≠0))]
  have hD : 0 ≤ 7*P+c⁻¹ := by positivity
  have z := mul_le_mul weight hp (sq_nonneg _) (mul_nonneg hD hk.le)
  nlinarith only [z, mul_nonneg hD (sq_nonneg k)]

/-- The finite Fourier sum of `f` with the factors `a n`. -/
def inverseDerivativeSum (s : Finset Mode) (a : Mode → ℂ) (f : Cell → ℂ) (x : Cell) : ℂ :=
  ∑ n ∈ s, (a n * coeff f n) * UnitAddTorus.mFourier n x

/-- If the factors are at most the symbol of `∂_i Δ⁻¹`, then the `L⁶` norm of the sum is at most a
constant times the `L²` norm of `f`, by Sobolev's inequality. -/
theorem inverseDerivativeSum_six (L : Lattice) (i : Fin 3) (s : Finset Mode)
    {a : Mode → ℂ} (ha : ∀ n ∈ s, ‖a n‖ ≤ ‖inverseDerivativeSymbol L i n‖)
    {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    MemLp (inverseDerivativeSum s a f) 6 μcell ∧
    lpNorm (inverseDerivativeSum s a f) 6 μcell ≤
      fourier_h1_lpNorm_six.choose * Real.sqrt (7*groundPoincareConst L+(kinCoercConst L)⁻¹) *
        ‖cellToLp hf‖ := by
  classical
  let G := inverseDerivativeSum s a f
  let D := 7*groundPoincareConst L+(kinCoercConst L)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity [groundPoincareConst_pos L,kinCoercConst_pos L]
  have hg : MemH1 G := memH1_fourier_sum s _
  obtain ⟨hm, bound⟩ := fourier_h1_lpNorm_six.choose_spec.2 _ hg
  have ms : HasSum (fun n => ‖coeff f n‖^2) (‖cellToLp hf‖^2) := by
    convert parseval hf using 1
    rw [← Uniqueness.inner2_self_re hf, ← MeasurableEigen.inner_toLp_eq_inner2 hf hf, inner_self_eq_norm_sq_to_K]
    simp [cellToLp, ← Complex.ofReal_pow]
  have point n : (1 + ∑ j, (n j : ℝ)^2)*‖coeff G n‖^2 ≤ D*‖coeff f n‖^2 := by
    change _*‖coeff (fun x => ∑ m ∈ s, (a m*coeff f m)*UnitAddTorus.mFourier m x) n‖^2 ≤ _
    rw [coeff_fourier_sum]
    by_cases hn : n∈s
    · simp only [ite_eq_left hn, norm_mul,mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2)
        (by positivity)).trans (inverseDerivativeSymbol_graph L i n)
    · simp only [ite_eq_right hn, norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
      positivity
  have energy := (hg.2.tsum_le_tsum point (ms.summable.mul_left D)).trans (ms.mul_left D).tsum_eq.le
  refine ⟨hm,bound.trans ?_⟩
  have e := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt energy) fourier_h1_lpNorm_six.choose_spec.1.le
  rwa [Real.sqrt_mul hD,Real.sqrt_sq (norm_nonneg _),← mul_assoc] at e

end ThermalCrystals.ForceBalance
