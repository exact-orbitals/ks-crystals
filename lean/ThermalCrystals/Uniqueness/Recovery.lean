module

public import ThermalCrystals.Uniqueness.FiniteEigen

/-! Consequences of equal Fermi–Dirac operators for the form domains of the two potentials. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- If the Fermi–Dirac operators agree, then the product of `w`, an eigenfunction of `v` and a
function in the form domain of `w` is integrable. -/
theorem fd_cross_pair_integrable {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (hw : AEStronglyMeasurable w μcell)
    {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF)
    (i : ℕ) {ψ : Cell → ℂ} (hψ : FormDom w ψ) :
    Integrable (fun x => (w x : ℂ) * (conj (E.φ i x) * ψ x)) μcell := by
  obtain ⟨s, z, _, hraw⟩ := fd_matching_expansion E F hβ hE hF heq i
  have hp (j) : Integrable (fun x => (w x : ℂ) * (conj (z j * F.φ j x) * ψ x)) μcell := by
    have hh := (potential_pair_integrable hw (F.eigen j).1 hψ).const_mul (conj (z j))
    convert hh using 1
    funext x
    simp only [map_mul]
    ring
  have hs := potential_finset_sum_integrable s w (fun j x => z j * F.φ j x) ψ (fun j _ => hp j)
  apply hs.congr
  filter_upwards [hraw] with x hx
  rw [← hx]

/-- Every Fourier mode is in the form domain of every integrable potential. -/
theorem formDom_mFourier_of_integrable {v : Cell → ℝ} (hv : Integrable v μcell)
    (n : Fin 3 → ℤ) : FormDom v (UnitAddTorus.mFourier n) := by
  refine ⟨memH1_mFourier n, ?_⟩
  simpa only [norm_mFourier_apply, one_pow, mul_one, Real.norm_eq_abs] using hv.norm

/-- The constant function is in the form domain of every integrable potential. -/
theorem formDom_one_of_integrable {v : Cell → ℝ} (hv : Integrable v μcell) :
    FormDom v (fun _ => (1 : ℂ)) := by
  have he : (UnitAddTorus.mFourier (0 : Fin 3 → ℤ) : Cell → ℂ) = fun _ => 1 := by
    funext x
    rw [UnitAddTorus.mFourier_zero]
    rfl
  rw [← he]
  exact formDom_mFourier_of_integrable hv 0
end ThermalCrystals.Uniqueness
