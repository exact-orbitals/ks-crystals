import ThermalCrystals.ContinuumTargetKineticSeries
import ThermalCrystals.PhysicalResponseSources.ForwardMoments
import ThermalCrystals.InteriorPhysicalOrbitalH2
import ThermalCrystals.InteriorPhysicalBootstrap
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.ForwardRegularity
open Interior GridMinimizer _root_.ThermalCrystals.Quotient QuotientThermal

/-- The polynomial bound on orbital amplitudes gives a squared L⁶ gradient
bound of degree two, in the same fibre and for the same physical derivative. -/
theorem uniform_orbital_gradient_bound {L : Lattice} {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (C : ℝ) :
    ∃ D : ℝ, ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ,
    (∀ i, ∀ᵐ x ∂μcell, ‖E.φ i x‖ ≤ C*(1+|E.ε i|)) → ∀ n a, let G := covGrad L κ (E.eigen n).1.1 a
      MemLp G 6 μcell ∧ lpNorm G 6 μcell ^2 ≤ D*(1+|E.ε n|)^2 := by
  let W := 2*(1+C*‖hv.toLp v‖)
  let S := fourier_h1_lpNorm_six.choose^2*(7+(kinCoercConst L)⁻¹)
  refine ⟨S*(1+W^2),?_⟩
  intro κ hκ E hφ n a
  obtain ⟨F,hF,hFN⟩ := orbital_laplacian (E.eigen n) hv (hφ n)
  have hunit : ‖cellToLp (E.eigen n).1.1.1‖ = 1 := by
    simpa only [Uniqueness.hilbertBasis_apply,Uniqueness.eigenvector,cellToLp] using
      (Uniqueness.hilbertBasis E).orthonormal.norm_eq_one n
  rw [hunit,mul_one] at hFN
  have hW : ‖F‖ ≤ W*(1+|E.ε n|) := by
    dsimp [W]; nlinarith only [hFN]
  have hh := gradient_six_of_laplacian L hκ (E.eigen n).1.1 F hF a
  refine ⟨hh.1,?_⟩
  have h := pow_le_pow_left₀ lpNorm_nonneg hh.2 2
  have hpos := kinCoercConst_pos L
  rw [hunit,one_pow,mul_pow,Real.sq_sqrt (by positivity)] at h
  have ht : 1 ≤ (1+|E.ε n|)^2 := by nlinarith [sq_nonneg |E.ε n|,abs_nonneg (E.ε n)]
  have hF2 := pow_le_pow_left₀ (norm_nonneg F) hW 2
  rw [mul_pow] at hF2
  have hs : 0 ≤ S := by dsimp [S]; positivity
  calc
    _ ≤ S*(1+‖F‖^2) := by simpa only [S,mul_assoc] using h
    _ ≤ S*((1+W^2)*(1+|E.ε n|)^2) := mul_le_mul_of_nonneg_left (by linarith only [ht,hF2]) hs
    _ = _ := by ring

/-- Specialization to a single specified eigensystem. -/
theorem orbital_gradient_bound {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : MemLp v 2 μcell) (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) {C : ℝ}
    (hφ : ∀ i, ∀ᵐ x ∂μcell, ‖E.φ i x‖ ≤ C*(1+|E.ε i|)) :
    ∃ D : ℝ, ∀ n a, let G := covGrad L κ (E.eigen n).1.1 a
      MemLp G 6 μcell ∧ lpNorm G 6 μcell ^2 ≤ D*(1+|E.ε n|)^2 := by
  obtain ⟨D,hD⟩ := uniform_orbital_gradient_bound (L:=L) hv C
  exact ⟨D,hD κ hκ E hφ⟩

/-- Each squared physical gradient component on the original eigenbasis has
a summable thermal L³ series, independently of the other sampled fibres. -/
theorem fibre_kinetic_three {L : Lattice} {β C : ℝ} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hβ : 0 < β) (μ : ℝ) (hv : MemLp v 2 μcell) (hκ : κ ∈ BZ) (E : Eigenbasis L v κ)
    (hφ : ∀ n, ∀ᵐ x ∂μcell, ‖E.φ n x‖ ≤ C*(1+|E.ε n|)) (a : Fin 3) :
    MemLp (fun x => ∑' n, fd β μ (E.ε n)*‖covGrad L κ (E.eigen n).1.1 a x‖^2) 3 μcell := by
  obtain ⟨D,h⟩ := orbital_gradient_bound hv hκ E hφ
  apply (ContinuumTarget.cubic_kinetic_series (fun _ => (fd_pos ..).le) (fun i => (h i a).1) ?_).1
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (fd_pos ..).le (sq_nonneg _)) _
    ((fd_polynomial_moment hβ μ hv hκ E 2).mul_left D)
  intro n
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (h n a).2 (fd_pos β μ (E.ε n)).le

/-- Raw finite-grid kinetic density is in L³ for a fixed L² potential,
using only the orbital envelope and spin-summed thermal occupations. -/
theorem grid_kinetic_three {L : Lattice} {β μ C : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hβ : 0 < β) (hG : 0 < G) (hv : MemLp v 2 μcell)
    (hφ : ∀ k i, ∀ᵐ x ∂μcell, ‖(R.E (gridPoint G k)).φ i x‖ ≤ C*(1+|(R.E (gridPoint G k)).ε i|)) :
    MemLp (kineticDensity R) 3 μcell := by
  have hnode k a := fibre_kinetic_three hβ μ hv (gridPoint_mem_BZ hG k) (R.E _) (hφ k) a
  apply memLp_finsetSum (s:=Finset.univ)
  intro a _
  exact ((memLp_finsetSum (s:=Finset.univ) (fun k _ => hnode k a)).const_mul (((G:ℝ)^3)⁻¹)).const_mul (1/2:ℝ)

end ThermalCrystals.ForwardRegularity
