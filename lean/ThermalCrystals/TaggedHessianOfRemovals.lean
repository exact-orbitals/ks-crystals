module

public import ThermalCrystals.SpectatorLocalOrbitalPlaneWaves
public import ThermalCrystals.SmoothMultiplierKinetic
public import ThermalCrystals.SpectatorLocalOrbitalRows

/-! # The tagged Hessian from removals of plane waves -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting

/-- Sums over the frequency of the first electron are sums of squared norms after the removal of
plane waves. -/
theorem weighted_planeWave_removal (S : Lattice) {n : ℕ} (u : SpaceSpinL2 S (n+1))
    (w : OrbitalIndex → ℝ) (total : ℝ)
    (cost : HasSum (fun b : SectorIndex (n+1) => w (b.1 0,b.2 0)*‖sectorCoeff S u b.1 b.2‖^2) total) :
    HasSum (fun a : OrbitalIndex => w a * ‖(insertMode S n (planeWaveMode S a.1 a.2)).adjoint u‖^2) total := by
  apply ((headTailFrequency n).hasSum_iff.2 cost).prod_fiberwise
  intro a
  exact (fourier_removal_hasSum S u a.1 a.2).mul_left (w a)

/-- The second derivatives in the first electron are bounded by the sum of the squared norms after
the removal of plane waves with the squared kinetic energy as weight. -/
theorem hessian_of_planeWave_removal (S : Lattice) {n : ℕ} (u : SpaceSpinL2 S (n+1)) (hu : sectorMemH2 S u) :
    let m a := S.kin 0 a.2 ^2 * ‖(insertMode S n (planeWaveMode S a.1 a.2)).adjoint u‖^2
    Summable (m : OrbitalIndex → ℝ) ∧ (∑ j, ‖WeightedDerivatives.second S u 0 j‖^2) ≤ 12 * ∑' a,m a := by
  intro m
  let q (p : SectorIndex (n+1)) := S.kin 0 (p.2 0)^2 * ‖sectorCoeff S u p.1 p.2‖^2
  have row (s : SectorSpin (n+1)) : Summable (fun k => q (s,k)) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ (hu s)
    intro k
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => S.kin 0 (k i)) (fun i _ => kin_nonneg S 0 _) (Finset.mem_univ (0:Fin (n+1)))
    exact pow_le_pow_left₀ (kin_nonneg S _ _) (by change _ ≤ sectorSymbol S k at h; linarith [sectorSymbol_nonneg S k]) 2
  have all : Summable q := (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
    ⟨row,(hasSum_fintype _).summable⟩
  have result := weighted_planeWave_removal S u (fun a => S.kin 0 a.2 ^2) _ all.hasSum
  refine ⟨result.summable,?_⟩
  change _ ≤ 12 * ∑' a : OrbitalIndex,S.kin 0 a.2^2*_
  rw [result.tsum_eq]
  have bound (j : Fin 3) : ‖WeightedDerivatives.second S u 0 j‖^2 ≤ 4 * ∑' p,q p := by
    have mass := hasSum_norm_sectorCoeff_sq _ (WeightedDerivatives.second S u 0 j)
    rw [←mass.tsum_eq,←tsum_mul_left]
    apply mass.summable.tsum_le_tsum _ (all.mul_left 4)
    intro p
    rw [SmoothMultiplier.second_coefficient S u hu]
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (S.momentum 0 (p.2 0) i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have e : (S.momentum 0 (p.2 0) j)^2 ≤ 2*S.kin 0 (p.2 0) := by
      unfold Lattice.kin
      linarith
    have e' := pow_le_pow_left₀ (sq_nonneg _) e 2
    dsimp only [q]
    nlinarith [mul_le_mul_of_nonneg_right e' (sq_nonneg ‖sectorCoeff S u p.1 p.2‖)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)).trans_eq
  simp
  ring

end ThermalCrystals.Spectator
