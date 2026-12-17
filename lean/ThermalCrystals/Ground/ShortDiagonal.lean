import ThermalCrystals.Ground.ShortMeasured

/-! Identify the signed physical diagonal, including the zero test. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

/-- Each slot has strictly positive Taylor order, so it reads both physical derivatives. -/
theorem measured_diagonal (green : T.TestGreen) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) :
    T.lowerSource green j ξ b z = ∑ i : Slot T.q, signedWeight T.q b i *
      T.measuredModes green j ξ z _ (mode T.q i).2.1 (lowerDegree T.q i) (mode T.q i).2.2 := by
  rw [lowerSource,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [measuredModes,Nat.add_one_ne_zero,ite_false,mul_add,mul_assoc,lowerColumn,testedSymbol]

/-- At the zero test all measured terms vanish without any support hypothesis. -/
theorem measured_zero (green : T.TestGreen) (s : ℝ) (j : ℕ)
    (b : Fin (2*T.q+1)) (z : Chart T.q) :
    (T.seq.ensemble j).twoHoleTestedBSource (T.two j) (green j) c R s T.q b 0 z +
      T.lowerSource green j 0 b z = T.highB green s j 0 b z := by
  rw [T.measured_diagonal]
  simp [GroundCell.twoHoleTestedBSource,highB,positiveModes,measuredModes,measuredDefect]

end ThermalCrystals.Ground.CFinalGDRetained
