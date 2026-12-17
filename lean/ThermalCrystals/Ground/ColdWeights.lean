import ThermalCrystals.Ground.TwoHoleFirstLiftStatements
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor

/-! # Two maximal weights suffice for the first mixed lift

The count and field lifts have to hold on one chart with one bound.
A contraction acting on spectator columns preserves that chart, the
radial representative and the full mixed norm bound, including at top degree.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

namespace GroundCell

/-- Lower the two exponents on the already masked column. The map does
not depend on the spatial variables or on the degree of the harmonic. -/
theorem cold_weight_contraction {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o δ : ℝ) (w t : TwoHoleWeightW1)
    (hp : w.exponents.1 ≤ t.exponents.1) (hq : w.exponents.2 ≤ t.exponents.2) :
    let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
    let J := E.twoHolePhysicalSmoothMask c R δ
    ∃ T : K →L[ℝ] K, ‖T‖ ≤ 1 ∧ ∀ v,
      T (J (E.twoHoleWeightW1Mul η c R Z ζ o t v)) =
        J (E.twoHoleWeightW1Mul η c R Z ζ o w v) := by
  intro K J
  let S := Λ.supercell l hl
  let A := E.twoHoleWeightRep η hη c R Z ζ o (w.exponents.1 - t.exponents.1)
    (w.exponents.2 - t.exponents.2)
  let B := E.twoHoleWeightRep η hη c R Z ζ o t.exponents.1 t.exponents.2
  let D := E.twoHoleWeightRep η hη c R Z ζ o w.exponents.1 w.exponents.2
  let j := twoHoleMaskRep (M := M) (hl := hl) c R δ
  have bound : ‖twoHoleColumnMult S A‖ ≤ 1 := by
    apply norm_twoHoleColumnMult_le_one
    intro z
    let y : Fin (M.q*l^3-2) → Cell := fun k => (z k).1
    have hu := E.one_le_twoHoleFieldFn η c R Z ζ o y
    have hv := one_le_twoHoleCountMajorant l (cellPoint S c) (cellPoint S R) y
    change |E.twoHoleWeightFn η c R Z ζ o (w.exponents.1 - t.exponents.1)
      (w.exponents.2 - t.exponents.2) y| ≤ 1
    unfold twoHoleWeightFn twoHoleCountFn
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hu) _)
      (Real.rpow_nonneg (zero_le_one.trans hv) _))]
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hu (sub_nonpos.mpr hp))
      (Real.rpow_le_one_of_one_le_of_nonpos hv (sub_nonpos.mpr hq))
      (Real.rpow_nonneg (zero_le_one.trans hv) _) zero_le_one).trans_eq (one_mul _)
  have product : A * B = D := by
    ext z
    let y : Fin (M.q*l^3-2) → Cell := fun k => (z k).1
    have hu := E.one_le_twoHoleFieldFn η c R Z ζ o y
    have hv := one_le_twoHoleCountMajorant l (cellPoint S c) (cellPoint S R) y
    change E.twoHoleWeightFn η c R Z ζ o (w.exponents.1 - t.exponents.1)
        (w.exponents.2 - t.exponents.2) y *
      E.twoHoleWeightFn η c R Z ζ o t.exponents.1 t.exponents.2 y =
      E.twoHoleWeightFn η c R Z ζ o w.exponents.1 w.exponents.2 y
    unfold twoHoleWeightFn twoHoleCountFn
    rw [mul_mul_mul_comm, ← Real.rpow_add (zero_lt_one.trans_le hu),
      ← Real.rpow_add (zero_lt_one.trans_le hv), sub_add_cancel, sub_add_cancel]
  refine ⟨(twoHoleColumnMult S A).restrictScalars ℝ, ?_, ?_⟩
  · rw [ContinuousLinearMap.norm_restrictScalars]
    exact bound
  · intro v
    dsimp only [J, twoHoleWeightW1Mul]
    rw [E.twoHolePhysicalSmoothMask_eq_columnMult, E.twoHoleWeightMul_eq_columnMult η hη,
      E.twoHoleWeightMul_eq_columnMult η hη]
    change twoHoleColumnMult S A (twoHoleColumnMult S j (twoHoleColumnMult S B v)) =
      twoHoleColumnMult S j (twoHoleColumnMult S D v)
    have eq : A * (j * B) = j * D := by rw [mul_left_comm, product]
    have h := congrArg (fun g => twoHoleColumnMult S g v) eq
    simpa only [twoHoleColumnMult_mul, ContinuousLinearMap.comp_apply] using h

end GroundCell

end ThermalCrystals.Ground
