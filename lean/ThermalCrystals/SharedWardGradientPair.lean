import ThermalCrystals.SharedWardTranslations
import ThermalCrystals.WardAbsorptionPilot

/-! # The strong Fourier gradient in the weak tagged first variation -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- The existing physical first-derivative column has the Cartesian momentum
multiplier throughout the H¹ domain, including H² Gibbs eigenstates. -/
theorem first_coefficient (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (WardPilot.first S u i j) s n = I * (S.momentum 0 (n i) j : ℂ) * sectorCoeff S u s n := by
  classical
  let m (n : SectorFreq N) := I*(S.momentum 0 (n i) j : ℂ)
  have summable (r : SectorSpin N) : Summable (fun n : SectorFreq N =>
      (m n * sectorCoeff S u r n) • sectorMode S r n) := by
    apply ((sectorMode_orthonormal S r).orthogonalFamily.summable_iff_norm_sq_summable _).mpr
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hu r)
    intro k
    change ‖m k * sectorCoeff S u r k‖^2 ≤ _
    simp only [m,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => S.kin 0 (k a))
      (fun _ _ => by unfold Lattice.kin; positivity) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => S.momentum 0 (k i) a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    change _ ≤ sectorSymbol S k at h₁
    unfold Lattice.kin at h₁
    linarith
  change (innerSL ℂ (sectorMode S s n)) (∑ r : SectorSpin N, ∑' k : SectorFreq N,
    (m k * sectorCoeff S u r k) • sectorMode S r k) = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (summable _)]
  have modes (r k) : inner ℂ (sectorMode S s n) (sectorMode S r k) =
      (if s = r then 1 else 0) * (if n = k then 1 else 0) := sectorCoeff_mode S s r n k
  simp [innerSL_apply_apply, modes, mul_ite, m]

/-- The weak derivative tested by any L² bra is the integral pairing with
the same physical gradient column used in the local Hessian estimates. -/
theorem axisPairDerivative_eq_inner_first (S : Lattice) (v u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) (i : Fin N) (j : Fin 3) :
    axisPairDerivative S v u i j = inner ℂ v (WardPilot.first S u i j) := by
  rw [← (sector_parseval S v (WardPilot.first S u i j)).tsum_eq]
  exact tsum_congr fun a => by rw [first_coefficient S u hu]

end ThermalCrystals.SharedWard
