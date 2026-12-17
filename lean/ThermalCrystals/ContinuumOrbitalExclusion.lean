import ThermalCrystals.ContinuumOrbitalAverage
import ThermalCrystals.ContinuumOrbitalBound
import ThermalCrystals.PhysicalResponseSources.ForwardEigen
import ThermalCrystals.PhysicalResponseSources.ForwardKinetic
import ThermalCrystals.PhysicalResponseSources.ForwardBallMoments
import ThermalCrystals.GridPotentialIdentity
import ThermalCrystals.BoundaryPeriodicGreen

/-! At an arbitrary common real scalar potential in strong L³, the represented
density has a strong L³ Laplacian. A signed physical Ward density has the
opposite property at a positive motif charge. This excludes competitors at every
chemical level directly from their orbital equations. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumOrbitals
open ForwardRegularity GridMinimizer ThermalCrystals.Quotient Hydrodynamic
local notation "X" => Lp ℝ 3 μcell

/-- One L³ bound for the actual fibre Laplacians of the common scalar
potential. Neither the ordering of the bands nor a gap enters the estimate. -/
theorem uniform_fibre_laplacian {L : Lattice} {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {v : Cell → ℝ} (hv : MemLp v 3 μcell) :
    ∃ K : ℝ, ∀ k ∈ BZ, ∀ E : Eigenbasis L v k,
      ∃ z : X, ‖z‖ ≤ K ∧ IsLaplacian L (fibreDensity β μ E) z := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hv2 := hv.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  obtain ⟨A,hA,hφ⟩ := eigenbasis_uniform_bound L hv2
  obtain ⟨D,hD⟩ := uniform_orbital_gradient_bound (L:=L) hv2 A
  obtain ⟨P,hP⟩ := fd_polynomial_moment_ball L hβ μ (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell)) 3
  let C := 4*(lpNorm v 3 μcell+1)*A^2+6*|D|
  have hnorm : 0 ≤ lpNorm v 3 μcell := lpNorm_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*P, fun k hk E => ?_⟩
  let w i := fd β μ (E.ε i)
  have grad := hD k hk E (hφ ⟨k,hk⟩ E)
  have bounds i := orbital_cubic_bound hv (E.φ i) (fun j x => covGrad L k (E.eigen i).1.1 j x) (E.ε i)
    (E.memL2 i).aestronglyMeasurable (abs_nonneg D) (hφ ⟨k,hk⟩ E i) (by
    intro j
    exact ⟨(grad i j).1,(grad i j).2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _))⟩)
    (orbital_density_isLaplacian L hv.aestronglyMeasurable (E.eigen i)
      (MemLp.of_bound (E.memL2 i).aestronglyMeasurable _ (hφ ⟨k,hk⟩ E i)))
  choose z hz hzn using bounds
  let weighted i := w i • z i
  let f i (x : Cell) := w i * ‖E.φ i x‖^2
  have node i : IsLaplacian L (f i) (weighted i) := by
    have h := isLaplacian_smul (w i) (hz i)
    exact ⟨h.1,(Lp.memLp _).integrable (by norm_num),fun n => (mode_congr (Lp.coeFn_smul (w i) (z i)) n).trans (h.2.2 n)⟩
  have hw i : 0 ≤ w i := (fd_pos ..).le
  have major i : ‖weighted i‖ ≤ C*(w i*(1+|E.ε i|)^3) := by
    change ‖w i • z i‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (hw i)]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hzn i) (hw i)
  have hm := (fd_polynomial_moment hβ μ hv2 hk E 3).mul_left C
  have summ := Summable.of_nonneg_of_le (fun i => norm_nonneg (weighted i)) major hm
  have hmass : Summable fun i => ∫ x, ‖f i x‖ ∂μcell := by
    apply (P2Gibbs.fd_admissible hβ μ hv2 hk E).choose.congr
    intro i
    simp only [f,Real.norm_of_nonneg (mul_nonneg (hw i) (sq_nonneg _)),integral_const_mul,
      Uniqueness.eigenbasis_integral_norm_sq,mul_one,w]
  refine ⟨∑' i, weighted i, (norm_tsum_le_tsum_norm summ).trans ?_,
    sum_orbital_laplacians L f weighted summ node hmass⟩
  apply (summ.tsum_le_tsum major hm).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hP v hv2 le_rfl ⟨k,hk⟩ E) hC

theorem strong_potential_laplacian {L : Lattice} {β μ : ℝ} {v d : Cell → ℝ}
    (hβ : 0 < β) (hv : MemLp v 3 μcell) (B : BlochFDRep L β μ v d) (hd : Integrable d μcell) :
    ∃ g, IsLaplacian L d g ∧ MemLp g 3 μcell := by
  obtain ⟨K,bound⟩ := uniform_fibre_laplacian hβ μ hv
  exact bloch_laplacian_of_uniform_fibres B hd (fun k hk => bound k hk (B.E k))

end ThermalCrystals.ContinuumOrbitals

namespace ThermalCrystals.PhysicalBoundary
/-- Every common strong-cubic competitor for this physical Ward density is
excluded at its own chemical level by the positive nuclear pole. -/
theorem WardLimit.excludesStrong_by_orbital_equation {L : Lattice} {M : NeutralMotif L}
    {ν : Measure Cell} {β : ℝ} (hβ : 0 < β) {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (W : WardLimit L ν M.q (nuclear L M G)) :
    ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep L β μ w W.d) :=
  W.excludesStrong_of_forward (nuclear_weak_not_strong_cubic M hG).2
    (fun _ _ hw B => ContinuumOrbitals.strong_potential_laplacian hβ hw B W.laplacian.1)

end ThermalCrystals.PhysicalBoundary
