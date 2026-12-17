import ThermalCrystals.Ground.MixedJetSliceStatements

/-! # Joint weak gradients from weak slice gradients -/

noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- Fubini in the first factor, with tests allowed to vary jointly in both factors. -/
theorem mixedWeakGradientX_of_slices_holds : mixedWeakGradientX_of_slices_statement.{u} := by
  intro n m H _ _ f g hf hg hw φ hφ hc v
  let A (z : Euc n × Euc m) := (fderiv ℝ φ z (v, 0)) • f z
  let B (z : Euc n × Euc m) := φ z • ∑ j, v j • g j z
  have hiA : Integrable A volume := hf.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have hiB : Integrable B volume :=
    (locallyIntegrable_finsetSum _ (fun j _ => (hg j).smul (v j))).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  change (∫ z, A z ∂volume.prod volume) = -∫ z, B z ∂volume.prod volume
  rw [integral_prod_symm _ hiA, integral_prod_symm _ hiB, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with y hweak
  let ψ (x : Euc n) := φ (x, y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hψc : HasCompactSupport ψ := by
    apply (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hc.image continuous_fst).isClosed
    exact fun x hx => ⟨(x, y), subset_tsupport _ hx, rfl⟩
  have hderiv (x : Euc n) : fderiv ℝ ψ x v = fderiv ℝ φ (x, y) (v, 0) := by
    have hd := ((hφ.differentiable (by simp) (x, y)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
    exact congrArg (fun L : Euc n →L[ℝ] ℝ => L v) hd
  simpa only [A, B, hderiv] using hweak ψ hψ hψc v

/-- Fubini in the second factor, with tests allowed to vary jointly in both factors. -/
theorem mixedWeakGradientY_of_slices_holds : mixedWeakGradientY_of_slices_statement.{u} := by
  intro n m H _ _ f g hf hg hw φ hφ hc v
  let A (z : Euc n × Euc m) := (fderiv ℝ φ z (0, v)) • f z
  let B (z : Euc n × Euc m) := φ z • ∑ j, v j • g j z
  have hiA : Integrable A volume := hf.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have hiB : Integrable B volume :=
    (locallyIntegrable_finsetSum _ (fun j _ => (hg j).smul (v j))).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  change (∫ z, A z ∂volume.prod volume) = -∫ z, B z ∂volume.prod volume
  rw [integral_prod _ hiA, integral_prod _ hiB, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with x hweak
  let ψ (y : Euc m) := φ (x, y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hψc : HasCompactSupport ψ := by
    apply (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hc.image continuous_snd).isClosed
    exact fun y hy => ⟨(x, y), subset_tsupport _ hy, rfl⟩
  have hderiv (y : Euc m) : fderiv ℝ ψ y v = fderiv ℝ φ (x, y) (0, v) := by
    have hd := ((hφ.differentiable (by simp) (x, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
    exact congrArg (fun L : Euc m →L[ℝ] ℝ => L v) hd
  simpa only [A, B, hderiv] using hweak ψ hψ hψc v

end ThermalCrystals.Ground
