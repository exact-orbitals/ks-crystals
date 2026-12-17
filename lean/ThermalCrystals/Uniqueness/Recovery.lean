import ThermalCrystals.Uniqueness.FiniteEigen
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The finite FD matching expansion on the original orbital representatives. -/
theorem fd_raw_matching_expansion {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF) (i : ℕ) :
    ∃ (s : Finset ℕ) (z : ℕ → ℂ), (∀ j ∈ s, F.ε j - μ' = E.ε i - μ) ∧
      E.φ i =ᵐ[μcell] fun x => ∑ j ∈ s, z j * F.φ j x := by
  obtain ⟨s, hs, he⟩ := fd_finite_matching_expansion (hilbertBasis E) (hilbertBasis F)
    hβ E.ε F.ε hE hF heq i
  let z : ℕ → ℂ := fun j => inner ℂ (hilbertBasis F j) (hilbertBasis E i)
  have hevec : eigenvector E i = ∑ j ∈ s, z j • eigenvector F j := by
    calc
      eigenvector E i = hilbertBasis E i := (hilbertBasis_apply E i).symm
      _ = ∑ j ∈ s, z j • hilbertBasis F j := he
      _ = _ := Finset.sum_congr rfl (fun j _ => by rw [hilbertBasis_apply])
  exact ⟨s, z, hs, finite_raw_expansion E F i s z hevec⟩

/-- Equal FD operators give cross-potential integrability of each old orbital
against every test in the other form domain, by a genuinely finite expansion. -/
theorem fd_cross_pair_integrable {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (hw : AEStronglyMeasurable w μcell)
    {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF)
    (i : ℕ) {ψ : Cell → ℂ} (hψ : FormDom w ψ) :
    Integrable (fun x => (w x : ℂ) * (conj (E.φ i x) * ψ x)) μcell := by
  obtain ⟨s, z, _, hraw⟩ := fd_raw_matching_expansion E F hβ hE hF heq i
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

/-- Every Fourier mode is a common form-domain test for any integrable potential. -/
theorem formDom_mFourier_of_integrable {v : Cell → ℝ} (hv : Integrable v μcell)
    (n : Fin 3 → ℤ) : FormDom v (UnitAddTorus.mFourier n) := by
  refine ⟨memH1_mFourier n, ?_⟩
  simpa only [norm_mFourier_apply, one_pow, mul_one, Real.norm_eq_abs] using hv.norm

/-- The constant test is in the form domain of every integrable potential. -/
theorem formDom_one_of_integrable {v : Cell → ℝ} (hv : Integrable v μcell) :
    FormDom v (fun _ => (1 : ℂ)) := by
  have he : (UnitAddTorus.mFourier (0 : Fin 3 → ℤ) : Cell → ℂ) = fun _ => 1 := by
    funext x
    rw [UnitAddTorus.mFourier_zero]
    rfl
  rw [← he]
  exact formDom_mFourier_of_integrable hv 0
end ThermalCrystals.Uniqueness
