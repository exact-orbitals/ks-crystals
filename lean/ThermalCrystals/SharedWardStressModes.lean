import ThermalCrystals.SharedWardFourierTest
import ThermalCrystals.SharedWardGradientPair

/-! # Fourier stress of a tagged Cartesian variation -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- Multiplication by the tagged test shifts only that tag's Fourier index.
It leaves its spin and all spectator factors untouched. -/
theorem tagModeKet_basis (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (s : SectorSpin N) (n : SectorFreq N) :
    tagModeKet S i k (sectorMode S s n) = sectorMode S s (n + Pi.single i k) := by
  apply Lp.ext
  filter_upwards [tagModeKet_ae S i k (sectorMode S s n),sectorMode_apply_ae S s n,
    sectorMode_apply_ae S s (n + Pi.single i k)] with x hv hn hn'
  rw [hv,hn,hn']
  let w (a : Fin N) (m : Fin 3 → ℤ) :=
    (constantOrbitalValue S * UnitAddTorus.mFourier m (x a).1) * (if (x a).2 = s a then 1 else 0)
  have eqv (m : SectorFreq N) : sectorModeValue S s m x = ∏ a, w a (m a) := rfl
  rw [eqv,eqv]
  have mult (a : Fin N) : w a ((n + Pi.single i k : SectorFreq N) a) =
      (if a = i then tagMode i k x else 1) * w a (n a) := by
    by_cases h : a=i
    · subst a
      simp only [Pi.add_apply,Pi.single_eq_same,ite_true,w,tagMode,UnitAddTorus.mFourier_add]
      ring
    · simp [w,h]
  calc
    _ = (∏ a : Fin N, if a = i then tagMode i k x else 1) * (∏ a, w a (n a)) := by simp
    _ = ∏ a, (if a = i then tagMode i k x else 1) * w a (n a) := Finset.prod_mul_distrib.symm
    _ = _ := Finset.prod_congr rfl (fun a _ => (mult a).symm)

/-- Shifted Fourier coefficient of a tagged test times an arbitrary L² ket. -/
theorem tagModeKet_coeff (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (tagModeKet S i k u) s n = sectorCoeff S u s (n + Pi.single i (-k)) := by
  unfold sectorCoeff
  rw [← tagModeKet_basis S i (-k) s n]
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tagModeKet_ae S i k u,tagModeKet_ae S i (-k) (sectorMode S s n)] with x hu hm
  rw [hu,hm]
  simp [RCLike.inner_apply,tagMode,UnitAddTorus.mFourier_neg]
  ring

/-- Cartesian momentum adds without an extra volume factor. -/
theorem momentum_add (S : Lattice) (n k : Fin 3 → ℤ) :
    S.momentum 0 (n+k) = S.momentum 0 n + S.momentum 0 k := by
  have hi : (fun a => (((n+k) a : ℤ):ℝ)) = (fun a => (n a:ℝ)) + (fun a => (k a:ℝ)) := by ext; simp
  simp only [Lattice.momentum,Pi.zero_apply,add_zero,hi,Matrix.mulVec_add,smul_add]

/-- The difference of kinetic eigenvalues changes only on the selected particle. -/
theorem symbol_one_tag_shift (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (n : SectorFreq N) :
    sectorSymbol S (n + Pi.single i k) - sectorSymbol S n =
      (∑ j, S.momentum 0 (n i) j * S.momentum 0 k j) + S.kin 0 k := by
  classical
  simp only [sectorSymbol,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.add_apply, Pi.single_eq_same,Lattice.kin,momentum_add,Pi.add_apply,add_sq,
      Finset.sum_add_distrib,Fin.sum_univ_three]
    ring
  · intro a _ ha
    simp [ha]
  · simp

end ThermalCrystals.SharedWard
