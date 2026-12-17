import ThermalCrystals.MeasurableEigen
import ThermalCrystals.FourierShiftedForm
import ThermalCrystals.ProbeFree

/-! The physical Bloch Laplacian of an actual bounded orbital for an L² potential. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Interior
open Uniqueness

private theorem coeff_difference {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (n : Fin 3 → ℤ) : coeff (f - g) n = coeff f n - coeff g n := by
  rw [show f-g = f+(-1:ℂ) • g by simp [sub_eq_add_neg], coeff_add hf (hg.const_smul (-1)), coeff_smul hg]
  ring

/-- Test the original weak eigen-equation against Fourier characters.
The right side is twice the actual difference εφ − vφ in normalized cell L². -/
theorem orbital_laplacian {L : Lattice} {κ : Fin 3 → ℝ} {v : Cell → ℝ} {φ : Cell → ℂ}
    {ε B : ℝ} (he : IsWeakEigen L v κ φ ε) (hv : MemLp v 2 μcell)
    (hB : ∀ᵐ x ∂μcell, ‖φ x‖ ≤ B) :
    ∃ F : Lp ℂ 2 μcell, (∀ n, coeff F n = ((2*L.kin κ n : ℝ) : ℂ)*coeff φ n) ∧
      ‖F‖ ≤ 2*(|ε| *‖cellToLp he.1.1.1‖ + B*‖hv.toLp v‖) := by
  have hφB : MemLp φ ∞ μcell := MemLp.of_bound he.1.1.1.aestronglyMeasurable B hB
  let p := fun x => (v x : ℂ)*φ x
  have hp : MemLp p 2 μcell := hv.ofReal.fun_mul hφB
  let P := hp.toLp p
  have hpN : ‖P‖ ≤ B*‖hv.toLp v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hp.coeFn_toLp, hv.coeFn_toLp, hB] with x hx hy hz
    change ‖(hp.toLp p) x‖ ≤ _
    rw [hx, hy, show p x = _ from rfl, norm_mul, Complex.norm_real, mul_comm B]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  let F := (2:ℂ) • ((ε:ℂ) • cellToLp he.1.1.1 - P)
  refine ⟨F, fun n => ?_, ?_⟩
  · let e : Cell → ℂ := fun x => UnitAddTorus.mFourier n x
    have hD : FormDom v e := ⟨memH1_mFourier n, by
      simpa only [e,norm_mFourier_apply,one_pow,mul_one] using
        (hv.integrable (by norm_num)).abs⟩
    have ht := he.2 e hD
    have hs := congrArg (starRingEnd ℂ) ht
    rw [← Uniqueness.form_conj L v κ he.1.1 hD.1, map_mul, Complex.conj_ofReal,
      ← MeasurableEigen.inner2_conj] at hs
    have hf := (isWeakEigen_zero_mFourier L κ n).2 φ ⟨he.1.1, by simp⟩
    change kinForm L κ e φ + _ = (L.kin κ n : ℂ)*inner2 e φ at hf
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero] at hf
    have hpot : (∫ x, (v x : ℂ)*(conj (e x)*φ x) ∂μcell) = inner2 e p := by
      apply integral_congr_ae
      filter_upwards with x
      change _ = conj (e x)*((v x : ℂ)*φ x)
      ring
    change kinForm L κ e φ + _ = _ at hs
    rw [hf, hpot] at hs
    simp only [e,inner2_eq_coeff] at hs
    have hrep : (F : Cell → ℂ) =ᵐ[μcell] (2:ℂ) • ((ε:ℂ) • φ - p) := by
      filter_upwards [Lp.coeFn_smul (2:ℂ) ((ε:ℂ) • cellToLp he.1.1.1 - P),
        Lp.coeFn_sub ((ε:ℂ) • cellToLp he.1.1.1) P,
        Lp.coeFn_smul (ε:ℂ) (cellToLp he.1.1.1), he.1.1.1.coeFn_toLp, hp.coeFn_toLp]
        with x ha hb hc hd hh
      exact ha.trans (by simp only [Pi.smul_apply, Pi.sub_apply, hb, hc]; rw [show (cellToLp he.1.1.1) x = φ x from hd, show P x = p x from hh])
    rw [coeff_congr_ae hrep,coeff_smul ((he.1.1.1.const_smul _).sub hp),
      coeff_difference (he.1.1.1.const_smul _) hp, coeff_smul he.1.1.1]
    push_cast
    linear_combination -2*hs
  · change ‖(2:ℂ) • _‖ ≤ _
    rw [norm_smul]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := norm_sub_le ((ε:ℂ) • cellToLp he.1.1.1) P
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (add_le_add le_rfl hpN)

end ThermalCrystals.Interior
