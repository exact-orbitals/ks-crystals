module

public import ThermalCrystals.ForceBalanceInverseDivergence

/-! # The bilinear form of a finite Fourier multiplier -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The bilinear form `∑ a_n f̂(n) ĝ(-n)`. -/
def multiplierPair (s : Finset Mode) (a : Mode → ℂ) (f g : Cell → ℂ) : ℂ :=
  ∑ n ∈ s, a n * coeff f n * coeff g (-n)

/-- It is the integral of the Fourier sum of `f` times `g`. -/
theorem integral_inverseDerivativeSum (s : Finset Mode) (a : Mode → ℂ)
    (f : Cell → ℂ) {g : Cell → ℂ} (hg : Integrable g μcell) :
    (∫ x, inverseDerivativeSum s a f x * g x ∂μcell) = multiplierPair s a f g := by
  simp only [inverseDerivativeSum,Finset.sum_mul,mul_assoc,multiplierPair,coeff,neg_neg]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul,integral_const_mul]
  · intro n _
    exact ((hg.bdd_mul (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_mFourier_apply n x).le)).const_mul _).const_mul _

/-- The bound on `L² × L^{6/5}`. -/
theorem multiplierPair_two_sixFifths (L : Lattice) (i : Fin 3) (s : Finset Mode)
    {a : Mode → ℂ} (ha : ∀ n ∈ s, ‖a n‖ ≤ ‖inverseDerivativeSymbol L i n‖)
    {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g (ENNReal.ofReal (6/5:ℝ)) μcell) :
    ‖multiplierPair s a f g‖ ≤
      (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
        lpNorm f 2 μcell * lpNorm g (ENNReal.ofReal (6/5:ℝ)) μcell := by
  obtain ⟨hG,hb⟩ := inverseDerivativeSum_six L i s ha hf
  let G := inverseDerivativeSum s a f
  have hpq : (6:ℝ).HolderConjugate (6/5) := by
    apply Real.holderConjugate_iff.mpr
    constructor <;> norm_num
  have hg' : Integrable g μcell := hg.integrable (by norm_num)
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ:=μcell) hpq
    (show MemLp G (ENNReal.ofReal 6) μcell by simpa [G] using hG) hg
  have lhs := norm_integral_le_integral_norm (μ:=μcell) (fun x => G x*g x)
  simp only [norm_mul] at lhs
  rw [← integral_inverseDerivativeSum s a f hg']
  apply (lhs.trans hh).trans
  rw [lpNorm_eq_integral_norm_rpow_toReal (f:=g) (by norm_num) ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6/5)]
  simp only [one_div]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  rw [cellToLp, Lp.norm_toLp, toReal_eLpNorm] at hb
  convert hb using 1
  rw [lpNorm_eq_integral_norm_rpow_toReal (p:=6) (by norm_num) (by norm_num) hG.aestronglyMeasurable]
  norm_num [G]

/-- For odd factors the form is antisymmetric. -/
theorem multiplierPair_skew (s : Finset Mode) (a : Mode → ℂ)
    (hs : ∀ n, n ∈ s ↔ -n ∈ s) (ha : ∀ n ∈ s, a (-n) = -a n) (f g : Cell → ℂ) :
    multiplierPair s a f g = -multiplierPair s a g f := by
  classical
  unfold multiplierPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_equiv (Equiv.neg Mode) (fun n => hs n)
  intro n hn
  change _ = -(a (-n) * coeff g (-n) * coeff f (- -n))
  rw [ha n hn,neg_neg]
  ring

end ThermalCrystals.ForceBalance
