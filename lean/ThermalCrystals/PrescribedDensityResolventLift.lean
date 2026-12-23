module

public import ThermalCrystals.SpectralLimitResolvent
public import ThermalCrystals.MeasurableEigen
public import ThermalCrystals.Uniqueness.Cross

/-! Weak solutions of the shifted fibre equation are given by the spectral resolvent. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.SpectralLimit
open Uniqueness
local notation "H" => Lp ℂ 2 μcell

/-- A weak solution in the form domain is the image of `f` under the resolvent written in a given
eigenbasis. -/
theorem weak_eq_spectral {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
    (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i+S) (f : H) {y : Cell → ℂ} (hy : FormDom v y)
    (h : ∀ ψ, FormDom v ψ → form L v κ y ψ + (S:ℂ)*inner2 y ψ = inner2 f ψ) :
    y =ᵐ[μcell] (spectralResolvent E S hg f : Cell → ℂ) := by
  let z := hy.1.1.toLp y
  have he : z = spectralResolvent E S hg f := by
    apply (hilbertBasis E).repr.injective
    apply lp.ext
    funext i
    rw [spectralResolvent_coeff]
    simp only [HilbertBasis.repr_apply_apply,hilbertBasis_apply,eigenvector_inner]
    rw [MeasurableEigen.inner2_congr_ae (Filter.EventuallyEq.rfl (f:=E.φ i)) hy.1.1.coeFn_toLp]
    have heq := congrArg (starRingEnd ℂ) (h _ (E.eigen i).1)
    simp only [map_add,map_mul,Complex.conj_ofReal, ← MeasurableEigen.inner2_conj,
      ← Uniqueness.form_conj L v κ,(E.eigen i).2 _ hy] at heq
    rw [← add_mul,← Complex.ofReal_add] at heq
    have hne : ((E.ε i+S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show E.ε i+S ≠ 0 by linarith [hg i])
    rw [Complex.ofReal_inv,←heq,←mul_assoc,inv_mul_cancel₀ hne,one_mul]
  exact he ▸ hy.1.1.coeFn_toLp.symm

end ThermalCrystals.SpectralLimit
