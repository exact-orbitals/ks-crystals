import ThermalCrystals.Uniqueness.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Normalized coefficient interchange for countably many occupied orbitals. -/
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Hydrodynamic

abbrev mode (f : Cell → ℝ) (k : Fin 3 → ℤ) : ℂ := coeff (fun x => (f x : ℂ)) k

theorem mode_smul (d : ℝ) (f : Cell → ℝ) (k : Fin 3 → ℤ) :
    mode (fun x => d*f x) k = (d:ℂ) * mode f k := by
  simp only [mode, coeff, Complex.ofReal_mul, ←integral_const_mul]
  apply integral_congr_ae; filter_upwards with x; ring

theorem mode_add {f h : Cell → ℝ} (hf : Integrable f μcell) (hh : Integrable h μcell) (k : Fin 3 → ℤ) :
    mode (fun x => f x+h x) k = mode f k + mode h k := by
  simp only [mode, coeff, Complex.ofReal_add,mul_add]
  apply integral_add <;> apply Integrable.bdd_mul _ (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable (Eventually.of_forall fun x => (norm_mFourier_apply _ _).le)
  · exact hf.ofReal
  · exact hh.ofReal

theorem mode_congr {f h : Cell → ℝ} (he : f =ᵐ[μcell] h) (k : Fin 3 → ℤ) : mode f k = mode h k :=
  coeff_congr_ae (he.mono fun _ he => congrArg Complex.ofReal he) k

theorem eq_ae_of_mode {f h : Cell → ℝ} (hf : Integrable f μcell) (hh : Integrable h μcell)
    (he : ∀ k, mode f k = mode h k) : f =ᵐ[μcell] h := by
  have hs := hf.sub hh
  have hz := Uniqueness.ae_zero_of_coeff_zero (f := fun x => ((f x-h x : ℝ):ℂ)) hs.ofReal (by
    intro k
    have ha := mode_add hf (hh.const_mul (-1)) k
    rw [mode_smul,he k] at ha
    simpa [mode,sub_eq_add_neg] using ha)
  filter_upwards [hz] with x hx
  change ((f x-h x : ℝ):ℂ) = 0 at hx
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx)

/-- L¹ summability controls absolute pointwise convergence, the integrable sum and
all its Fourier coefficients. No interchange relies on a default divergent tsum. -/
theorem mode_series (F : ℕ → Cell → ℝ) (hi : ∀ n, Integrable (F n) μcell)
    (hs : Summable fun n => ∫ x, ‖F n x‖ ∂μcell) :
    (∀ᵐ x ∂μcell, Summable fun n => ‖F n x‖) ∧ Integrable (fun x => ∑' n, F n x) μcell ∧
    ∀ k, HasSum (fun n => mode (F n) k) (mode (fun x => ∑' n, F n x) k) := by
  let S n := (hi n).toL1 (F n)
  have hc := ae_all_iff.mpr fun n => (hi n).coeFn_toL1
  have hN : Summable fun n => ‖S n‖ := hs.congr fun n => by
    rw [L1.norm_eq_integral_norm]; exact integral_congr_ae ((hi n).coeFn_toL1.mono fun _ hx => congrArg norm hx.symm)
  have htop := tsum_eNorm_ne_top_iff_summable_norm.mpr hN
  have hs' := summable_norm_of_tsum_eLpNorm_ne_top (μ := μcell) (p := (1:ℝ≥0∞)) le_rfl (f := F) (by
    have he n : eLpNorm (F n) 1 μcell = ‖S n‖ₑ := by rw [eLpNorm_one_eq_lintegral_eNorm (hi n).1, Integrable.eNorm_toL1]
    simpa only [he] using htop)
  have hg : (fun x => (∑' n, S n) x) =ᵐ[μcell] fun x => ∑' n, F n x := by
    filter_upwards [Lp.coeFn_tsum htop,hc] with x hx hC
    exact hx.trans (tsum_congr fun n => hC n)
  refine ⟨hs', (L1.integrable_coeFn (∑' n, S n)).congr hg,?_⟩
  intro k
  let χ := UnitAddTorus.mFourier (-k)
  have hiχ n : Integrable (fun x => χ x * (F n x:ℂ)) μcell :=
    (hi n).ofReal.bdd_mul χ.continuous.aestronglyMeasurable (Eventually.of_forall fun x => (norm_mFourier_apply _ _).le)
  have hSχ : Summable fun n => ∫ x, ‖χ x * (F n x:ℂ)‖ ∂μcell := by
    simpa only [χ,norm_mul,norm_mFourier_apply,one_mul,Complex.norm_real] using hs
  have h := hasSum_integral_of_summable_integral_norm hiχ hSχ
  convert h using 1 <;> try rfl
  unfold mode coeff
  apply integral_congr_ae
  filter_upwards [hs'] with x hx
  rw [tsum_mul_left,Complex.ofReal_tsum]

end ThermalCrystals.Hydrodynamic
