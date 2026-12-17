import ThermalCrystals.GridTargetEnergy
import ThermalCrystals.GridWitnessUniform

/-! One trial state with a prescribed multiple of a positive density and a
common kinetic budget at every continuum quasi-momentum. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

theorem profileH1Size_smul {f : Cell → ℂ} (hf : MemH1 f) (z : ℂ) :
    profileH1Size (z • f) = ‖z‖ ^ 2 * profileH1Size f := by
  unfold profileH1Size
  simp only [coeff_smul hf.1, norm_mul, mul_pow]
  calc
    _ = ∑' n : Fin 3 → ℤ, ‖z‖ ^ 2 * ((1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
      apply tsum_congr
      intro n
      ring
    _ = _ := by rw [tsum_mul_left]

/-- One faithful Fourier-sandwich competitor realizes t·ρ for every fibre, with a common kinetic bound fixed by the prescribed target class. -/
theorem scaled_target_trial (L : Lattice) {t m M K p : ℝ} (ht : 0 < t)
    (hm : 0 < m) (hp : 1 < p) :
    ∃ B ≥ (0 : ℝ), ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g →
      (∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) → eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∃ γ : DensityMatrix, γ.density =ᵐ[μcell] (fun θ => t * L.vol * ρ θ) ∧
        (∀ κ ∈ BZ, γ.FiniteKinetic L κ) ∧
        (∀ κ ∈ BZ, ∀ hk : γ.FiniteKinetic L κ, γ.kineticEnergy L κ hk ≤ B) ∧
        (∀ i, 0 < γ.n i ∧ γ.n i < 1) ∧ Function.Injective γ.operator := by
  by_cases hM : 0 < M
  · let V := t*L.vol
    have hV : 0 < V := mul_pos ht (vol_pos L)
    let R := M + (4*m)⁻¹*(7*M^2 + (kinCoercConst L)⁻¹*((M/2)*|K|))
    have hcoerc := kinCoercConst_pos L
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨B,hB,htrial⟩ := uniform_profile_witness L (mul_pos hV hM) (mul_nonneg hV.le hR)
    refine ⟨B,hB,?_⟩
    intro ρ g hlap hρ hK
    have hh := target_root_h1_bound L ρ g hlap hm hρ hp hK
    have he : (fun θ => (Real.sqrt (V*ρ θ) : ℂ)) =
        (Real.sqrt V : ℂ) • (fun θ => (Real.sqrt (ρ θ) : ℂ)) := by
      funext θ
      simp [Real.sqrt_mul hV.le]
    apply htrial (fun θ => V*ρ θ) (fun θ => mul_pos hV (hm.trans_le (hρ θ).1))
      (hlap.1.const_mul V).aestronglyMeasurable (fun θ => mul_le_mul_of_nonneg_left (hρ θ).2 hV.le)
    · rw [he]
      exact memH1_smul hh.1 _
    · rw [he, profileH1Size_smul hh.1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hV.le]
      exact mul_le_mul_of_nonneg_left hh.2 hV.le
  · exact ⟨0,le_rfl,fun ρ _ _ hρ _ => (hM (hm.trans_le ((hρ 0).1.trans (hρ 0).2))).elim⟩

end ThermalCrystals.GridMinimizer
