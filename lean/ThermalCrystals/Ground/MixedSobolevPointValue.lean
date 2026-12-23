module

public import ThermalCrystals.Ground.EvenFourierSobolev
public import Mathlib.MeasureTheory.Integral.Prod
public import ThermalCrystals.Defs

/-! # Point evaluation of functions with mixed Sobolev derivatives -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

/-- The space `ℝ^{2d+3}` of the first variable `X`. -/
abbrev PartialWaveSpace (d : ℕ) := EuclideanSpace ℝ (Fin (2*d+3))
/-- The pairs `(X, y)` with `X ∈ ℝ^{2d+3}` and `y ∈ ℝ³`. -/
abbrev PairSpace (d : ℕ) := PartialWaveSpace d × Phys
/-- The square integrable functions on the space of pairs, used as weighted Fourier transforms. -/
abbrev WeightedFourier (d : ℕ) := Lp ℂ 2 (volume : Measure (PairSpace d))

/-- The product of the weights `(1 + |ξ|²)^(-(d+3)/2)` in `2d + 3` dimensions and `(1 + |η|²)⁻¹`
in three dimensions. -/
def mixedWeight (d : ℕ) (p : PairSpace d) : ℝ :=
  EvenFourier.weight (2*d+2) p.1 * (1+‖p.2‖^2)⁻¹

theorem mixedWeight_continuous (d : ℕ) : Continuous (mixedWeight d) := by
  unfold mixedWeight EvenFourier.weight
  have hx : Continuous (fun p : PairSpace d => (1:ℝ)+‖p.1‖^2) := continuous_const.add (continuous_fst.norm.pow 2)
  have hy : Continuous (fun p : PairSpace d => (1:ℝ)+‖p.2‖^2) := continuous_const.add (continuous_snd.norm.pow 2)
  exact (hx.rpow_const (fun p => .inl (show 1+‖p.1‖^2 ≠ 0 by positivity))).mul
    (hy.inv₀ (fun p => (show 1+‖p.2‖^2 ≠ 0 by positivity)))

theorem mixedWeight_nonneg (d : ℕ) (p : PairSpace d) : 0 ≤ mixedWeight d p :=
  mul_nonneg (EvenFourier.weight_nonneg ..) (inv_nonneg.mpr (by positivity))

/-- The product of the weights is square integrable. -/
theorem mixedWeight_memLp (d : ℕ) : MemLp (mixedWeight d) 2 volume := by
  have hx := (memLp_two_iff_integrable_sq (EvenFourier.weight_memLp (2*d+2)).aestronglyMeasurable).mp
    (EvenFourier.weight_memLp (2*d+2))
  have hy : Integrable (fun y : Phys => ((1+‖y‖^2)⁻¹)^2) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Phys) (μ := (volume : Measure Phys))
      (r := (4:ℝ)) (by norm_num [Phys])
    convert h using 1
    funext y
    rw [show (-(4:ℝ)/2) = -(2:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]
  apply (memLp_two_iff_integrable_sq (mixedWeight_continuous d).aestronglyMeasurable).mpr
  simpa only [mixedWeight,mul_pow,Measure.volume_eq_prod] using hx.mul_prod hy

/-- The conjugate plane wave times the weight. It is conjugate because the inner product is
conjugate linear in its first argument. -/
def pointKernelFun {d : ℕ} (z p : PairSpace d) : ℂ :=
  Complex.exp ((-2 * Real.pi * (inner ℝ p.1 z.1 + inner ℝ p.2 z.2) : ℝ) * Complex.I) * mixedWeight d p

theorem kernelFun_continuous {d : ℕ} (z : PairSpace d) : Continuous (pointKernelFun z) := by
  unfold pointKernelFun
  exact (by fun_prop : Continuous (fun p : PairSpace d => Complex.exp
    ((-2 * Real.pi * (inner ℝ p.1 z.1 + inner ℝ p.2 z.2) : ℝ) * Complex.I))) |>.mul
      (Complex.continuous_ofReal.comp (mixedWeight_continuous d))

theorem norm_kernelFun {d : ℕ} (z p : PairSpace d) : ‖pointKernelFun z p‖ = mixedWeight d p := by
  unfold pointKernelFun
  rw [norm_mul, Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mixedWeight_nonneg d p)]

theorem kernelFun_memLp {d : ℕ} (z : PairSpace d) : MemLp (pointKernelFun z) 2 volume := by
  apply (mixedWeight_memLp d).mono (kernelFun_continuous z).aestronglyMeasurable
  exact .of_forall (fun p => by rw [norm_kernelFun,Real.norm_eq_abs,abs_of_nonneg (mixedWeight_nonneg d p)])

/-- The conjugate plane wave times the weight, as an element of `L²`. -/
def pointKernel {d : ℕ} (z : PairSpace d) : WeightedFourier d := (kernelFun_memLp z).toLp _

private theorem norm_sq_L2 {d : ℕ} (g : WeightedFourier d) : ‖g‖^2 = ∫ ξ, ‖g ξ‖^2 := by
  have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [MeasureTheory.L2.inner_def] at eq
  simp only [inner_self_eq_norm_sq_to_K] at eq
  change (∫ x, (↑‖g x‖ : ℂ)^2) = (↑‖g‖ : ℂ)^2 at eq
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at eq
  exact (Complex.ofReal_injective eq).symm

private theorem kernel_distance {d : ℕ} (z w : PairSpace d) :
    ‖pointKernel z-pointKernel w‖^2 = ∫ p, ‖pointKernelFun z p-pointKernelFun w p‖^2 := by
  rw [norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (pointKernel z) (pointKernel w),
    (kernelFun_memLp z).coeFn_toLp,(kernelFun_memLp w).coeFn_toLp] with p hs hz hw
  change (pointKernel z p) = _ at hz
  change (pointKernel w p) = _ at hw
  change (pointKernel z - pointKernel w : WeightedFourier d) p = pointKernel z p-pointKernel w p at hs
  rw [hs,hz,hw]

/-- The evaluation vectors depend continuously on the point, by dominated convergence in `L²`. -/
theorem kernel_continuous (d : ℕ) : Continuous (pointKernel (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro w
  let D (z p : PairSpace d) := ‖pointKernelFun z p-pointKernelFun w p‖^2
  have hi := (memLp_two_iff_integrable_sq (mixedWeight_continuous d).aestronglyMeasurable).mp (mixedWeight_memLp d)
  have hc : Continuous (fun z => ∫ p, D z p) := by
    apply continuous_of_dominated (bound := fun p => 4*(mixedWeight d p)^2)
    · intro z
      exact (((kernelFun_continuous z).sub (kernelFun_continuous w)).norm.pow 2).aestronglyMeasurable
    · intro z
      filter_upwards with p
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤D z p by dsimp [D]; positivity)]
      dsimp only [D]
      have h := norm_sub_le (pointKernelFun z p) (pointKernelFun w p)
      rw [norm_kernelFun,norm_kernelFun] at h
      have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith only [ht,show (mixedWeight d p+mixedWeight d p)^2=4*(mixedWeight d p)^2 by ring]
    · exact hi.const_mul 4
    · filter_upwards with p
      have h (q : PairSpace d) : Continuous (fun z : PairSpace d => pointKernelFun z q) := by unfold pointKernelFun;fun_prop
      exact ((h p).sub continuous_const).norm.pow 2
  have ht := hc.continuousAt (x := w)
  have h0 : (∫ p, D w p) = 0 := by simp [D]
  rw [ContinuousAt,h0] at ht
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp ht
  simpa only [Function.comp_def,Real.sqrt_zero,D,←kernel_distance,Real.sqrt_sq (norm_nonneg _),dist_eq_norm] using hs

/-- The continuous function with the weighted Fourier transform `g`. -/
def representative {d : ℕ} (g : WeightedFourier d) (z : PairSpace d) : ℂ := inner ℂ (pointKernel z) g

theorem representative_continuous {d : ℕ} (g : WeightedFourier d) : Continuous (representative g) :=
  (kernel_continuous d).inner continuous_const

theorem representative_eq_integral {d : ℕ} (g : WeightedFourier d) (z : PairSpace d) :
    representative g z = ∫ p, conj (pointKernelFun z p) * g p := by
  rw [representative,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernelFun_memLp z).coeFn_toLp] with p hp
  change pointKernel z p = _ at hp
  simp [RCLike.inner_apply,hp,mul_comm]

end ThermalCrystals.Ground.MixedSobolev
