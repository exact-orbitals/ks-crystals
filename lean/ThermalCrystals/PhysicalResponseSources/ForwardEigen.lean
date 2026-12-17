import ThermalCrystals.ContinuumTargetSpectralEigenEstimate
import ThermalCrystals.PhysicalResponseSources.ForwardContraction
import ThermalCrystals.P2FreeSmoothing

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.ForwardRegularity
open GridMinimizer Uniqueness Passage

theorem weak_eigen_uniform_bound (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    ∃ K > (0:ℝ), ∀ κ : BZ, ∀ {φ : Cell → ℂ} {ε : ℝ}
      (he : IsWeakEigen L v κ.val φ ε),
      ∀ᵐ z ∂μcell, ‖φ z‖ ≤ K*(1+|ε|)*‖cellToLp he.1.1.1‖ := by
  obtain ⟨K,hK,h⟩ := weak_eigen_ball_bound L (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))
  exact ⟨K,hK,fun κ _ _ he => h hv le_rfl κ he⟩

theorem eigenbasis_uniform_bound (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    ∃ C > (0:ℝ), ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val, ∀ i,
      ∀ᵐ z ∂μcell, ‖E.φ i z‖ ≤ C*(1+|E.ε i|) := by
  obtain ⟨C,hC,h⟩ := weak_eigen_uniform_bound L hv
  refine ⟨C,hC,fun κ E i => ?_⟩
  have hi : ‖cellToLp (E.memL2 i)‖^2=1 := by
    rw [cellToLp,norm_sq_eq_re_inner (𝕜:=ℂ),raw_inner_toLp,E.orthonormal]
    simp
  have hn : ‖cellToLp (E.memL2 i)‖=1 := by nlinarith [norm_nonneg (cellToLp (E.memL2 i))]
  simpa only [hn,mul_one] using h κ (E.eigen i)

end ThermalCrystals.ForwardRegularity
