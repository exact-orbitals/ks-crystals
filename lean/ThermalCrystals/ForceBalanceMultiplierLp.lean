module

public import ThermalCrystals.SimpleFunctionInterpolation
public import ThermalCrystals.ForceBalanceMultiplierPair

/-! # The inverse of the Laplacian applied to a divergence maps `L^{3/2}` to `L³`

The bound from `L²` to `L⁶` and its dual are interpolated. The constant does not depend on the
finite set of frequencies. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ
local infixr:25 " →ₛ " => SimpleFunc
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)
instance : Fact (1 ≤ p₀) := ⟨by norm_num⟩

private theorem simpleLinear (s : Finset Mode) (a : Mode → ℂ) :
    ∃ B : (Cell →ₛ ℂ) →ₗ[ℂ] (Cell →ₛ ℂ) →ₗ[ℂ] ℂ, ∀ f g, B f g = multiplierPair s a f g := by
  have hh (u : Cell →ₛ ℂ) := u.memLp_of_isFiniteMeasure 2 μcell
  refine ⟨LinearMap.mk₂ ℂ (fun f g : Cell →ₛ ℂ => multiplierPair s a f g) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
  · intro u v w
    change multiplierPair s a (⇑u+⇑v) w = _
    simp [multiplierPair,coeff_add (hh u) (hh v),mul_add,add_mul,Finset.sum_add_distrib]
  · intro c u v
    change multiplierPair s a (c • ⇑u) v = _
    simp [multiplierPair,coeff_smul,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]
  · intro u v w
    change multiplierPair s a u (⇑v+⇑w) = _
    simp [multiplierPair,coeff_add (hh v) (hh w),mul_add,Finset.sum_add_distrib]
  · intro c u v
    change multiplierPair s a u (c • ⇑v) = _
    simp [multiplierPair,coeff_smul,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

/-- The bound of the bilinear form on `L^{3/2} × L^{3/2}` for simple functions. -/
theorem multiplierPair_simple (L : Lattice) (i : Fin 3) (s : Finset Mode) (a : Mode → ℂ)
    (hs : ∀ n, n ∈ s ↔ -n ∈ s) (odd : ∀ n ∈ s, a (-n) = -a n)
    (symbol : ∀ n ∈ s, ‖a n‖ ≤ ‖inverseDerivativeSymbol L i n‖)
    (f g : Cell →ₛ ℂ) :
    ‖multiplierPair s a f g‖ ≤
      (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
        lpNorm f p₀ μcell * lpNorm g p₀ μcell := by
  obtain ⟨B,hB⟩ := simpleLinear s a
  let C := fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)
  have hC : 0 ≤ C := mul_nonneg fourier_h1_lpNorm_six.choose_spec.1.le (Real.sqrt_nonneg _)
  rw [← hB]
  apply simple_pair_three_halves μcell μcell B hC
  · intro u v
    rw [hB]
    exact multiplierPair_two_sixFifths L i s symbol (u.memLp_of_isFiniteMeasure _ _)
      (v.memLp_of_isFiniteMeasure _ _)
  · intro u v
    rw [hB,multiplierPair_skew s a hs odd u v,norm_neg]
    simpa only [mul_right_comm] using multiplierPair_two_sixFifths L i s symbol
      (v.memLp_of_isFiniteMeasure _ _) (u.memLp_of_isFiniteMeasure _ _)

private theorem coeff_continuous (n : Mode) :
    Continuous (fun f : Lp ℂ p₀ μcell => coeff f n) := by
  let p := p₀
  let : ENNReal.HolderConjugate (3:ℝ≥0∞) p := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    norm_num [p,ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_ofReal]
  let w := UnitAddTorus.mFourier (-n)
  have hw : MemLp w 3 μcell := w.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let Q := B.lpPairing μcell 3 p (hw.toLp w)
  have eq (f : Lp ℂ p μcell) : Q f = coeff f n := by
    rw [show Q f = ∫ x, B (hw.toLp w x) (f x) ∂μcell from B.lpPairing_eq_integral (hw.toLp w) f]
    exact integral_congr_ae (hw.coeFn_toLp.mono fun x hx => by simp [hx,B,w])
  exact Q.continuous.congr eq

private theorem multiplier_congr (s : Finset Mode) (a : Mode → ℂ) {f g h q : Cell → ℂ}
    (hf : f =ᵐ[μcell] h) (hg : g =ᵐ[μcell] q) : multiplierPair s a f g = multiplierPair s a h q := by
  simp only [multiplierPair,coeff_congr_ae hf,coeff_congr_ae hg]

/-- The bound of the bilinear form on `L^{3/2} × L^{3/2}`. -/
theorem multiplierPair_three_halves (L : Lattice) (i : Fin 3) (s : Finset Mode) (a : Mode → ℂ)
    (hs : ∀ n, n ∈ s ↔ -n ∈ s) (odd : ∀ n ∈ s, a (-n) = -a n)
    (symbol : ∀ n ∈ s, ‖a n‖ ≤ ‖inverseDerivativeSymbol L i n‖) {f g : Cell → ℂ}
    (hf : MemLp f p₀ μcell) (hg : MemLp g p₀ μcell) :
    ‖multiplierPair s a f g‖ ≤
      (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
        lpNorm f p₀ μcell * lpNorm g p₀ μcell := by
  let C := fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)
  let H := Lp ℂ p₀ μcell
  have cont : Continuous (fun z : H × H => multiplierPair s a z.1 z.2) := by
    apply continuous_finsetSum
    intro n _
    exact (continuous_const.mul ((coeff_continuous n).comp continuous_fst)).mul ((coeff_continuous (-n)).comp continuous_snd)
  have all (z : H × H) : ‖multiplierPair s a z.1 z.2‖ ≤ C * ‖z.1‖ * ‖z.2‖ := by
    have dense := (Lp.simpleFunc.denseRange (α:=Cell) (E:=ℂ) (μ:=μcell) (p:=p₀) ENNReal.ofReal_ne_top)
    refine (dense.prodMap dense).induction_on (p:=fun z : H × H => ‖multiplierPair s a z.1 z.2‖ ≤ C*‖z.1‖*‖z.2‖) z
      (isClosed_le cont.norm ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)) ?_
    rintro ⟨u,v⟩
    let F := Lp.simpleFunc.toSimpleFunc u
    let G := Lp.simpleFunc.toSimpleFunc v
    have hu := Lp.simpleFunc.toSimpleFunc_eq_toFun u
    have hv := Lp.simpleFunc.toSimpleFunc_eq_toFun v
    have h := multiplierPair_simple L i s a hs odd symbol F G
    change ‖multiplierPair s a (u:H) (v:H)‖ ≤ C * ‖(u:H)‖ * ‖(v:H)‖
    rw [← multiplier_congr s a hu hv]
    simpa only [C,F,G,← toReal_eLpNorm,Lp.norm_def,eLpNorm_congr_ae hu,eLpNorm_congr_ae hv] using h
  have h := all (hf.toLp f,hg.toLp g)
  rw [multiplier_congr s a hf.coeFn_toLp hg.coeFn_toLp,Lp.norm_toLp,Lp.norm_toLp,
    toReal_eLpNorm,toReal_eLpNorm] at h
  exact h

/-- The finite Fourier sum with factors at most the symbol of `∂_i Δ⁻¹` maps `L^{3/2}` to `L³`,
with a constant that does not depend on the set of frequencies. -/
theorem inverseDerivativeSum_three (L : Lattice) (i : Fin 3) (s : Finset Mode) (a : Mode → ℂ)
    (hs : ∀ n, n ∈ s ↔ -n ∈ s) (odd : ∀ n ∈ s, a (-n) = -a n)
    (symbol : ∀ n ∈ s, ‖a n‖ ≤ ‖inverseDerivativeSymbol L i n‖) {f : Cell → ℂ}
    (hf : MemLp f p₀ μcell) : MemLp (inverseDerivativeSum s a f) 3 μcell ∧
      lpNorm (inverseDerivativeSum s a f) 3 μcell ≤
        (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
          lpNorm f p₀ μcell := by
  let G := inverseDerivativeSum s a f
  let g (x : Cell) := conj (G x) * (‖G x‖:ℂ)
  let P := ∫ x, ‖G x‖^3 ∂μcell
  let C := fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)
  have cG : Continuous G := continuous_finsetSum _ fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous
  have cg : Continuous g := (Complex.continuous_conj.comp cG).mul (Complex.continuous_ofReal.comp cG.norm)
  have mG : MemLp G 3 μcell := cG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mg : MemLp g p₀ μcell := cg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Pn : 0 ≤ P := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have Gnorm : lpNorm G 3 μcell = P^(1/3:ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) cG.aestronglyMeasurable]
    norm_num [P,one_div]
  have gnorm : lpNorm g p₀ μcell = P^(2/3:ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) ENNReal.ofReal_ne_top cg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2)]
    have h (x) : ‖g x‖^(3/2:ℝ) = ‖G x‖^3 := by
      simp only [g,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),← sq,
        ← Real.rpow_natCast (‖G x‖) 2,← Real.rpow_mul (norm_nonneg _)]
      norm_num
    simp_rw [h]
    norm_num [P]
  have prod (x) : G x * g x = ((‖G x‖^3:ℝ):ℂ) := by
    rw [show G x * g x = (G x * conj (G x)) * (‖G x‖:ℂ) by unfold g; ring,
      Complex.mul_conj']
    push_cast
    ring
  have pairing : multiplierPair s a f g = (P:ℂ) := by
    rw [← integral_inverseDerivativeSum s a f (mg.integrable (by norm_num))]
    change (∫ x, G x * g x ∂μcell) = _
    simp_rw [prod]
    exact integral_complex_ofReal
  have bound := multiplierPair_three_halves L i s a hs odd symbol hf mg
  rw [pairing,Complex.norm_real,Real.norm_of_nonneg Pn,gnorm] at bound
  refine ⟨mG, ?_⟩
  change lpNorm G 3 μcell ≤ C*lpNorm f p₀ μcell
  rw [Gnorm]
  by_cases pos : P = 0
  · rw [pos,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]
    exact mul_nonneg (mul_nonneg fourier_h1_lpNorm_six.choose_spec.1.le (Real.sqrt_nonneg _)) lpNorm_nonneg
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (lt_of_le_of_ne Pn (Ne.symm pos)) (2/3:ℝ)))
  rwa [← Real.rpow_add_of_nonneg Pn (by norm_num) (by norm_num),show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]

end ThermalCrystals.ForceBalance
