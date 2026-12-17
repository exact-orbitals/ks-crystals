import ThermalCrystals.Ground.LogShellWeakDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # From a weak log-radius derivative to the ordinary radial derivative -/

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff
namespace ThermalCrystals.Ground.DyadicAssembly

/-- Under s = log r, a weak log derivative V' becomes the ordinary derivative V'/r.
Only compact tests strictly inside the punctured physical chart occur. -/
theorem radial_derivative_of_log {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {R : ℝ} {U B : ℝ → H} (hw : HasLogShellDerivativeOn (Iio (Real.log R)) U B) :
    HasLogShellDerivativeOn (Ioo 0 R) (fun r => U (Real.log r)) (fun r => r⁻¹ • B (Real.log r)) := by
  intro φ hφ hc hs
  let ψ := φ ∘ Real.exp
  have sm : ContDiff ℝ ∞ ψ := hφ.comp Real.contDiff_exp
  have him : IsCompact (Real.log '' tsupport φ) := hc.image_of_continuousOn
    (Real.continuousOn_log.mono (fun z hz => (hs hz).1.ne'))
  have supp : tsupport ψ ⊆ Real.log '' tsupport φ := by
    apply closure_minimal _ him.isClosed
    intro s h
    refine ⟨Real.exp s, subset_tsupport _ ?_,Real.log_exp _⟩
    exact h
  have cs : HasCompactSupport ψ := him.of_isClosed_subset (isClosed_tsupport _) supp
  have sub : tsupport ψ ⊆ Iio (Real.log R) := by
    rintro s h
    obtain ⟨r,hr,rfl⟩ := supp h
    exact Real.log_lt_log (hs hr).1 (hs hr).2
  have dψ (s : ℝ) : deriv ψ s = deriv φ (Real.exp s) * Real.exp s :=
    ((hφ.differentiable (by simp) (Real.exp s)).hasDerivAt.comp s (Real.hasDerivAt_exp s)).deriv
  have eqL : (∫ r, deriv φ r • U (Real.log r)) =
      ∫ s, deriv ψ s • U s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun r hr =>
      show deriv φ r • U (Real.log r) = 0 by
        rw [image_eq_zero_of_notMem_tsupport (fun he => hr (hs (tsupport_deriv_subset he)).1),zero_smul]),
      ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    simp only [Real.log_exp,dψ,smul_smul,mul_comm]
  have eqR : (∫ r, φ r • r⁻¹ • B (Real.log r)) = ∫ s, ψ s • B s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun r hr =>
      show φ r • r⁻¹ • B (Real.log r) = 0 by
        rw [image_eq_zero_of_notMem_tsupport (fun he => hr (hs he).1),zero_smul]),
      ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    simp only [ψ,Function.comp_apply,Real.log_exp,smul_smul]
    rw [mul_left_comm, mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one]
  rw [eqL,eqR]
  exact hw ψ sm cs sub

end ThermalCrystals.Ground.DyadicAssembly
