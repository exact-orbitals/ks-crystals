import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-! # Complex Hilbert eigenbasis of a compact symmetric operator -/
noncomputable section
open Set Filter Topology InnerProductSpace Module.End
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary

-- Complex version of the eigenspace assembly in CoulombSystems.TsMinimizerRecovery.
theorem compact_symmetric_eigenbasis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Γ : H →L[ℂ] H)
    (hc : IsCompactOperator Γ) (hs : Γ.IsSymmetric) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (eig : ι → ℂ),
      ∀ j, Γ (e j) = eig j • e j := by
  classical
  let E := fun μ : ℂ => eigenspace (Γ : Module.End ℂ H) μ
  have (μ : ℂ) : CompleteSpace (E μ) :=
    (Γ.isClosed_eigenspace μ).isComplete.completeSpace_coe
  have he (μ : ℂ) : ∃ (s : Set (E μ)), Nonempty (HilbertBasis s ℂ (E μ)) := by
    obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ (E μ)
    exact ⟨s, ⟨b⟩⟩
  choose s hb using he
  let b (μ : ℂ) : HilbertBasis (s μ) ℂ (E μ) := (hb μ).some
  let includeE (μ : ℂ) : E μ →ₗᵢ[ℂ] H := (E μ).subtypeₗᵢ
  let v (j : Σ μ, s μ) : H := includeE j.1 (b j.1 j.2)
  have hfamily : OrthogonalFamily ℂ (fun μ => E μ) includeE := hs.orthogonalFamily_eigenspaces
  have hv : Orthonormal ℂ v := hfamily.orthonormal_sigma_orthonormal
    (v_family := fun μ j => b μ j) (fun μ => (b μ).orthonormal)
  have hspan : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hspec : (⨆ μ, E μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
    have hmem : x ∈ (⨅ μ, (E μ)ᗮ : Submodule ℂ H) := by
      refine (Submodule.mem_iInf _).mpr fun μ => (Submodule.mem_orthogonal' _ _).2 ?_
      intro u hu
      let L : E μ →L[ℂ] ℂ := (innerSL ℂ x).comp (E μ).subtypeL
      have hzero (j : s μ) : L (b μ j) = 0 := by
        change ⟪x, v ⟨μ, j⟩⟫_ℂ = 0
        exact (Submodule.mem_orthogonal' _ _).1 hx _ (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩)
      have hsum := L.hasSum ((b μ).hasSum_repr (⟨u, hu⟩ : E μ))
      simp only [map_smul, hzero, smul_zero] at hsum
      exact hsum.unique hasSum_zero
    rwa [Submodule.iInf_orthogonal, hspec] at hmem
  let e := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  refine ⟨_, e, Sigma.fst, fun j => ?_⟩
  have hj : e j = v j := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hspan) j
  rw [hj]
  exact mem_eigenspace_iff.mp (b j.1 j.2).property

end ThermalCrystals.PhysicalBoundary
