module

public import ThermalCrystals.ForceBalancePairProfile
public import ThermalCrystals.ForceBalanceShortCutoff

/-! # The force balance for a smooth pair energy -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- The pair energy with the interaction `f`, with every pair once. -/
def electronicPairSum (f : C(Cell,ℝ)) : C(SectorConfig N,ℝ) :=
  ∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairProfile i j f

private def firstPairSum (f : C(Cell,ℝ)) (t : Fin N) : C(SectorConfig N,ℝ) :=
  ∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairSign i j t • pairProfile i j f

private def sumJets (S : Lattice) (P : WeightedDerivatives.Profile S) :
    SmoothMultiplier.Derivatives S (electronicPairSum (N:=N) P.val) where
  d t a := firstPairSum (P.d a) t
  dd t a := ∑ i, ∑ j ∈ Finset.Iio i, pairSign i j t • (pairSign i j t • pairProfile i j (P.dd a))
  first t a x s := by
    simp only [electronicPairSum,firstPairSum,ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j hj
    exact (pairProfileDerivatives S i j (Finset.mem_Iio.mp hj).ne P).first t a x s
  second t a x s := by
    simp only [firstPairSum,ContinuousMap.sum_apply]
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j hj
    exact (pairProfileDerivatives S i j (Finset.mem_Iio.mp hj).ne P).second t a x s

/-- The term of the pair energy in the force balance of electron `t` is minus the integral of the
sum of the forces of its pairs. -/
theorem electronic_pair_force (S : Lattice) (P : WeightedDerivatives.Profile S) (t : Fin N) (a : Fin 3)
    (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let D := WeightedDerivatives.first S u t a
    (∫ q, (electronicPairSum P.val q:ℂ)*tagMode t k q*
      (I*(S.momentum 0 k a:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q) ∂fermionConfigMeasure S N) =
      -(∫ q, ((∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairSign i j t*P.d a ((q i).1-(q j).1):ℝ):ℂ)*
        tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  simpa only [sumJets,firstPairSum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,pairProfile,
    ContinuousMap.coe_mk,smul_eq_mul] using scalar_force_ibp S t a k u hu (sumJets S P)

end ThermalCrystals.ForceBalance
