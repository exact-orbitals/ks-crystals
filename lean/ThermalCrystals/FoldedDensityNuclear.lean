module

public import ThermalCrystals.ForceBalanceNuclearGradient

/-! # The nuclear force of a regular density -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal
namespace ThermalCrystals.Interacting

/-- Let a density have a bounded continuous version and its Laplacian in `L²`, and let `V` be in
`L²`. Then `V ∇d` is in `L^{3/2}`, with a bound that depends only on `V` and the bounds of the
density. -/
theorem nuclear_force_of_regular_density (L : Lattice) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (U K : ℝ) :
    ∃ C : ℝ, ∀ {d g : Cell → ℝ} {D : C(Cell,ℝ)}, d =ᵐ[μcell] D → (∀ x, |D x| ≤ U) →
      IsLaplacian L d g → MemLp g 2 μcell → lpNorm g 2 μcell ≤ K →
      ∃ hd : MemH1 (fun x => (d x:ℂ)), (∀ᵐ x ∂μcell, |d x| ≤ U) ∧ ∀ j : Fin 3,
        let F (x : Cell) := (V x:ℂ)*Quotient.covGrad L 0 hd j x
        MemLp F (ENNReal.ofReal (3/2)) μcell ∧ lpNorm F (ENNReal.ofReal (3/2)) μcell ≤ C := by
  obtain ⟨A,gradient⟩ := nuclear_density_gradient_bound L
  refine ⟨lpNorm V 2 μcell * (|A| * (|U| + |K|)), ?_⟩
  intro d g D ae cap lap hg ng
  have hD : MemLp (D : Cell → ℝ) 2 μcell := D.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hd := hD.ae_eq ae.symm
  have nd : lpNorm d 2 μcell ≤ |U| := by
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

end ThermalCrystals.Interacting
