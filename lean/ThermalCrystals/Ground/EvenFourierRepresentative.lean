module

public import ThermalCrystals.Ground.EvenFourierLittleO

/-!
# An even function with a weighted Fourier transform in `L²`

If `g ∈ L²` and the inverse Fourier transform `u` of `weight · g` is even, then
`‖u X - u 0‖ ≤ C ‖g‖₂ ‖X‖^(3/2)`, and `u X - u 0 = o(‖X‖^(3/2))`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real FourierTransform
open scoped Topology FourierTransform SchwartzMap BoundedContinuousFunction
namespace ThermalCrystals.Ground.EvenFourier

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Fourier transform `weight · g`. -/
def spectrum (g : Space n → H) (ξ : Space n) : H := weight n ξ • g ξ

theorem integrable_spectrum {g : Space n → H} (hg : MemLp g 2 volume) : Integrable (spectrum g) volume :=
  memLp_one_iff_integrable.mp ((weight_memLp n).smul hg)

private theorem symm_integral (f : Space n → H) (hf : Integrable f) (X : Space n)
    (he : 𝓕⁻ f (-X) = 𝓕⁻ f X) :
    𝓕⁻ f X - 𝓕⁻ f 0 = ∫ ξ, (phase X ξ) • f ξ := by
  let wave (Y ξ : Space n) := Complex.exp ((2*Real.pi*inner ℝ ξ Y:ℝ)*Complex.I)
  let a (Y ξ : Space n) := wave Y ξ • f ξ
  have iw (Y : Space n) : Integrable (a Y) volume := by
    apply hf.norm.mono' ((show Measurable (wave Y) by unfold wave;fun_prop).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    filter_upwards with ξ
    simp [wave,norm_smul,Complex.norm_exp_mul_I]
  have eq (Y : Space n) : 𝓕⁻ f Y = ∫ ξ, a Y ξ := Real.fourierInv_eq' f Y
  have eq0 : 𝓕⁻ f 0 = ∫ ξ, f ξ := by simp [eq,a,wave]
  have coeff (ξ : Space n) : (1/2:ℂ)*(wave X ξ+wave (-X) ξ)-1 = (phase X ξ:ℂ) := by
    unfold wave phase
    simp only [inner_neg_right,mul_neg,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sub,Complex.ofReal_cos,Complex.ofReal_one]
    ring
  calc 𝓕⁻ f X-𝓕⁻ f 0 = (1/2:ℂ) • (𝓕⁻ f X+𝓕⁻ f (-X)) - 𝓕⁻ f 0 := by rw [he,←two_smul ℂ,smul_smul];norm_num
       _ = ∫ ξ, ((1/2:ℂ) • (a X ξ+a (-X) ξ) - f ξ) := by
         rw [eq0, eq, eq, ← integral_add (iw X) (iw (-X)), ← integral_smul]
         symm
         exact integral_sub (((iw X).add (iw (-X))).smul (1 / 2 : ℂ)) hf
       _ = _ := by
         apply integral_congr_ae
         filter_upwards with ξ
         change (1/2:ℂ) • ((wave X ξ) • f ξ + (wave (-X) ξ) • f ξ)-f ξ=_
         calc _ = ((1/2:ℂ)*(wave X ξ + wave (-X) ξ)-1) • f ξ := by
                  rw [sub_smul,one_smul,mul_smul,add_smul]
              _ = _ := by rw [coeff,Complex.coe_smul]

/-- The bound and the `o(‖X‖^(3/2))` for an even function with Fourier transform `weight · g`. -/
theorem even_inverse_remainder (g : Space n → H) (hg : MemLp g 2 volume)
    (he : Function.Even (𝓕⁻ (spectrum g))) :
    (∀ X : Space n, ‖𝓕⁻ (spectrum g) X-𝓕⁻ (spectrum g) 0‖ ≤ constant n*l2Size g*‖X‖^(3/2:ℝ)) ∧
    (fun X : Space n => 𝓕⁻ (spectrum g) X-𝓕⁻ (spectrum g) 0) =o[𝓝 0] (fun X => ‖X‖^(3/2:ℝ)) := by
  have eq : (fun X : Space n => 𝓕⁻ (spectrum g) X-𝓕⁻ (spectrum g) 0) = remainder g := by
    funext X
    rw [symm_integral _ (integrable_spectrum hg) X (he X)]
    simp only [spectrum,remainder,mul_smul]
  exact ⟨fun X => (congrArg norm (congrFun eq X)).le.trans (remainder_le g hg X),eq ▸ remainder_isLittleO g hg⟩

end ThermalCrystals.Ground.EvenFourier
