import ThermalCrystals.H1Basics
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The canonical L² vector represented by an Eigenbasis orbital. -/
def eigenvector {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) : Lp ℂ 2 μcell := (E.memL2 i).toLp (E.φ i)

theorem eigenvector_inner {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) (f : Lp ℂ 2 μcell) :
    inner ℂ (eigenvector E i) f = inner2 (E.φ i) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(E.memL2 i).coeFn_toLp] with x hx
  change inner ℂ ((E.memL2 i).toLp _ x) (f x) = _
  rw [hx]
  simp [inner2, RCLike.inner_apply, mul_comm]

theorem eigenvector_orthonormal {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) : Orthonormal ℂ (eigenvector E) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [eigenvector_inner]
  have he : inner2 (E.φ i) (eigenvector E j) = inner2 (E.φ i) (E.φ j) := by
    unfold inner2
    apply integral_congr_ae
    filter_upwards [(E.memL2 j).coeFn_toLp] with x hx
    rw [show eigenvector E j x = E.φ j x from hx]
  rw [he]
  exact E.orthonormal i j

theorem eigenvector_total {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) :
    (Submodule.span ℂ (range (eigenvector E)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have horth (i : ℕ) : inner ℂ (eigenvector E i) f = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self i))
  have hc := E.complete (f : Cell → ℂ) (Lp.memLp f) (fun i => by
    rw [← eigenvector_inner E i f]
    exact horth i)
  change f = 0
  exact Lp.ext (hc.trans (Lp.coeFn_zero ℂ 2 μcell).symm)

/-- A canonical Eigenbasis really is a complete Hilbert basis of the actual L²
space. This uses its existing a.e. completeness field, not a spectral input. -/
def hilbertBasis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell) :=
  HilbertBasis.mkOfOrthogonalEqBot (eigenvector_orthonormal E) (eigenvector_total E)

theorem hilbertBasis_apply {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) : hilbertBasis E i = eigenvector E i := by
  simp [hilbertBasis]

/-- Nontrivial probe: each canonical basis vector has norm one. In particular the
new vector and complete-basis definitions do not collapse to zero. -/
theorem hilbertBasis_probe {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) : ‖eigenvector E i‖ = 1 ∧ ‖hilbertBasis E i‖ = 1 :=
  ⟨(eigenvector_orthonormal E).norm_eq_one i, (hilbertBasis E).orthonormal.norm_eq_one i⟩
end ThermalCrystals.Uniqueness
