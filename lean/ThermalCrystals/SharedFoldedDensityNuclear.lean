import ThermalCrystals.SharedFoldedDensityHessian
import ThermalCrystals.SharedWardNuclearGradient

/-! Uniform ceiling and nuclear force term for the same measured density,
obtained from the physical intensive Hessian trace. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

theorem folded_nuclear_force_of_intensive_hessian (L : Lattice) (M : NeutralMotif L) (H : ℝ)
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) :
    ∃ U K : ℝ, ∀ {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl),
      Summable B.tagHessianCost → (∑' t, B.tagHessianCost t) ≤ H →
      ∃ hd : MemH1 (fun x => (B.primitiveDensity x:ℂ)),
        (∀ᵐ x ∂μcell, |B.primitiveDensity x| ≤ U) ∧ ∀ j : Fin 3,
          let F (x : Cell) := (V x:ℂ)*Quotient.covGrad L 0 hd j x
          MemLp F (ENNReal.ofReal (3/2)) μcell ∧ lpNorm F (ENNReal.ofReal (3/2)) μcell ≤ K := by
  obtain ⟨U,K,regular⟩ := folded_density_of_intensive_hessian L M H
  obtain ⟨A,gradient⟩ := nuclear_density_gradient_bound L
  refine ⟨U, lpNorm V 2 μcell * (|A| * (|U| + |K|)), ?_⟩
  intro β l hl B hc hb
  obtain ⟨D,g,ae,cap,lap,hg,ng⟩ := regular B hc hb
  have hD : MemLp (D : Cell → ℝ) 2 μcell := D.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hd := hD.ae_eq ae.symm
  have nd : lpNorm B.primitiveDensity 2 μcell ≤ |U| := by
    rw [←toReal_eLpNorm,eLpNorm_congr_ae ae,toReal_eLpNorm]
    have b := lpNorm_mono_real (f:=(D : Cell → ℝ)) (μ:=μcell) (memLp_const (p:=2) U)
      (fun x => (cap x : ‖D x‖ ≤ U))
    simpa [lpNorm_const' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp),probReal_univ] using b
  refine ⟨Quotient.memH1_of_isLaplacian_L2 L lap hd hg,ae.mono fun x hx => hx ▸ cap x,?_⟩
  intro j
  obtain ⟨hf,b⟩ := gradient hV hd hg lap j
  refine ⟨hf,b.trans (mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg)⟩
  exact mul_le_mul (le_abs_self A) (add_le_add nd (ng.trans (le_abs_self K)))
    (add_nonneg lpNorm_nonneg lpNorm_nonneg) (abs_nonneg A)

end ThermalCrystals.PhysicalBoundary
