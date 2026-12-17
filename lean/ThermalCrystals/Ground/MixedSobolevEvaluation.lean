import ThermalCrystals.Ground.CriticalFourierSobolev
import Mathlib.MeasureTheory.Integral.Prod

/-! # Evaluation vectors of the mixed Bessel space in partial-wave coordinates -/

noncomputable section
open MeasureTheory Filter Topology FourierTransform
open scoped ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

abbrev Tag (d : ℕ) := EuclideanSpace ℝ (Fin (2*d+3))
abbrev Receiver := EuclideanSpace ℝ (Fin 3)
abbrev Chart (d : ℕ) := Tag d × Receiver
abbrev Row (d : ℕ) := Lp ℂ 2 (volume : Measure (Chart d))

/-- The X Bessel order is d+3 in 2d+3 dimensions, and the y order is two in dimension three. -/
def mixedWeight (d : ℕ) (p : Chart d) : ℝ :=
  CriticalFourier.weight (2*d+2) p.1 * (1+‖p.2‖^2)⁻¹

theorem mixedWeight_continuous (d : ℕ) : Continuous (mixedWeight d) := by
  unfold mixedWeight CriticalFourier.weight
  have hx : Continuous (fun p : Chart d => (1:ℝ)+‖p.1‖^2) := continuous_const.add (continuous_fst.norm.pow 2)
  have hy : Continuous (fun p : Chart d => (1:ℝ)+‖p.2‖^2) := continuous_const.add (continuous_snd.norm.pow 2)
  exact (hx.rpow_const (fun p => .inl (show 1+‖p.1‖^2 ≠ 0 by positivity))).mul
    (hy.inv₀ (fun p => (show 1+‖p.2‖^2 ≠ 0 by positivity)))

theorem mixedWeight_nonneg (d : ℕ) (p : Chart d) : 0≤mixedWeight d p :=
  mul_nonneg (CriticalFourier.weight_nonneg ..) (inv_nonneg.mpr (by positivity))

theorem mixedWeight_memLp (d : ℕ) : MemLp (mixedWeight d) 2 volume := by
  have hx := (memLp_two_iff_integrable_sq (CriticalFourier.weight_memLp (2*d+2)).aestronglyMeasurable).mp
    (CriticalFourier.weight_memLp (2*d+2))
  have hy : Integrable (fun y : Receiver => ((1+‖y‖^2)⁻¹)^2) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Receiver) (μ := (volume : Measure Receiver))
      (r := (4:ℝ)) (by norm_num [Receiver])
    convert h using 1
    funext y
    rw [show (-(4:ℝ)/2) = -(2:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]
  apply (memLp_two_iff_integrable_sq (mixedWeight_continuous d).aestronglyMeasurable).mpr
  simpa only [mixedWeight,mul_pow,Measure.volume_eq_prod] using hx.mul_prod hy

/-- The conjugate phase gives the positive-sign inverse Fourier transform when used
in the first argument of the complex Hilbert inner product. -/
def kernelFun {d : ℕ} (z p : Chart d) : ℂ :=
  Complex.exp ((-2 * Real.pi * (inner ℝ p.1 z.1 + inner ℝ p.2 z.2) : ℝ) * Complex.I) * mixedWeight d p

theorem kernelFun_continuous {d : ℕ} (z : Chart d) : Continuous (kernelFun z) := by
  unfold kernelFun
  exact (by fun_prop : Continuous (fun p : Chart d => Complex.exp
    ((-2 * Real.pi * (inner ℝ p.1 z.1 + inner ℝ p.2 z.2) : ℝ) * Complex.I))) |>.mul
      (Complex.continuous_ofReal.comp (mixedWeight_continuous d))

theorem norm_kernelFun {d : ℕ} (z p : Chart d) : ‖kernelFun z p‖ = mixedWeight d p := by
  unfold kernelFun
  rw [norm_mul, Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mixedWeight_nonneg d p)]

theorem kernelFun_memLp {d : ℕ} (z : Chart d) : MemLp (kernelFun z) 2 volume := by
  apply (mixedWeight_memLp d).mono (kernelFun_continuous z).aestronglyMeasurable
  exact .of_forall (fun p => by rw [norm_kernelFun,Real.norm_eq_abs,abs_of_nonneg (mixedWeight_nonneg d p)])

def kernel {d : ℕ} (z : Chart d) : Row d := (kernelFun_memLp z).toLp _

private theorem norm_sq_L2 {d : ℕ} (g : Row d) : ‖g‖^2 = ∫ ξ, ‖g ξ‖^2 := by
  have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [MeasureTheory.L2.inner_def] at eq
  simp only [inner_self_eq_norm_sq_to_K] at eq
  change (∫ x, (↑‖g x‖ : ℂ)^2) = (↑‖g‖ : ℂ)^2 at eq
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at eq
  exact (Complex.ofReal_injective eq).symm

private theorem kernel_distance {d : ℕ} (z w : Chart d) :
    ‖kernel z-kernel w‖^2 = ∫ p, ‖kernelFun z p-kernelFun w p‖^2 := by
  rw [norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (kernel z) (kernel w),
    (kernelFun_memLp z).coeFn_toLp,(kernelFun_memLp w).coeFn_toLp] with p hs hz hw
  change (kernel z p) = _ at hz
  change (kernel w p) = _ at hw
  change (kernel z - kernel w : Row d) p = kernel z p-kernel w p at hs
  rw [hs,hz,hw]

/-- Strong continuity of the evaluation vector, obtained by dominated convergence in L². -/
theorem kernel_continuous (d : ℕ) : Continuous (kernel (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro w
  let D (z p : Chart d) := ‖kernelFun z p-kernelFun w p‖^2
  have hi := (memLp_two_iff_integrable_sq (mixedWeight_continuous d).aestronglyMeasurable).mp (mixedWeight_memLp d)
  have hc : Continuous (fun z => ∫ p, D z p) := by
    apply continuous_of_dominated (bound := fun p => 4*(mixedWeight d p)^2)
    · intro z
      exact (((kernelFun_continuous z).sub (kernelFun_continuous w)).norm.pow 2).aestronglyMeasurable
    · intro z
      filter_upwards with p
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤D z p by dsimp [D]; positivity)]
      dsimp only [D]
      have h := norm_sub_le (kernelFun z p) (kernelFun w p)
      rw [norm_kernelFun,norm_kernelFun] at h
      have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith only [ht,show (mixedWeight d p+mixedWeight d p)^2=4*(mixedWeight d p)^2 by ring]
    · exact hi.const_mul 4
    · filter_upwards with p
      have h (q : Chart d) : Continuous (fun z : Chart d => kernelFun z q) := by unfold kernelFun;fun_prop
      exact ((h p).sub continuous_const).norm.pow 2
  have ht := hc.continuousAt (x := w)
  have h0 : (∫ p, D w p) = 0 := by simp [D]
  rw [ContinuousAt,h0] at ht
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp ht
  simpa only [Function.comp_def,Real.sqrt_zero,D,←kernel_distance,Real.sqrt_sq (norm_nonneg _),dist_eq_norm] using hs

/-- The scalar mixed Sobolev representative is the continuous Fourier inversion
of the weighted row. -/
def representative {d : ℕ} (g : Row d) (z : Chart d) : ℂ := inner ℂ (kernel z) g

theorem representative_continuous {d : ℕ} (g : Row d) : Continuous (representative g) :=
  (kernel_continuous d).inner continuous_const

theorem representative_eq_integral {d : ℕ} (g : Row d) (z : Chart d) :
    representative g z = ∫ p, conj (kernelFun z p) * g p := by
  rw [representative,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernelFun_memLp z).coeFn_toLp] with p hp
  change kernel z p = _ at hp
  simp [RCLike.inner_apply,hp,mul_comm]

end ThermalCrystals.Ground.MixedSobolev
