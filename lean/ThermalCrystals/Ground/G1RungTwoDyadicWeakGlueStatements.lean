import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements
import ThermalCrystals.Ground.DyadicAssemblyShells
import ThermalCrystals.Ground.G1LogLiftStatements

/-! # A common physical and projected weak row from the countable shell law -/

noncomputable section
open MeasureTheory Set Metric

universe u

namespace ThermalCrystals.Ground
open ColumnEngine

/-- The same two physical functions on every open dyadic shell glue on a
punctured first-tag ball. The receiver full-measure set works for the
original physical test and all harmonic log tests. Neither a new shell
rate nor independently selected local representatives are required. -/
def g1_rungTwo_dyadic_weak_glue_statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ (R : ℝ), 0 < R → ∀ (Y : Set Phys) (f g : Phys × Phys → H),
    let O (n : ℕ) := g1RungTwoAnnulus (dyadicShellRadius R n)
    let U := ball (0 : Phys) R \ {0}
    (∀ n, MemLp f 2 (volume.restrict (O n ×ˢ Y)) ∧ MemLp g 2 (volume.restrict (O n ×ˢ Y))) →
    (∀ n, ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      ConormalGenerator.dilation.WeakDerivativeOn (O n) (fun x => f (x,y)) (fun x => g (x,y))) →
    AEStronglyMeasurable f (volume.restrict (U ×ˢ Y)) ∧
    AEStronglyMeasurable g (volume.restrict (U ×ˢ Y)) ∧
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      LocallyIntegrableOn (fun x => f (x,y)) U volume ∧
      LocallyIntegrableOn (fun x => g (x,y)) U volume ∧
      ConormalGenerator.dilation.WeakDerivativeOn U (fun x => f (x,y)) (fun x => g (x,y)) ∧
      ∀ k : SphIdx, HasLogShellDerivativeOn (Iio (Real.log R))
        (fun s => angCoeff k (fun x => f (x,y)) (Real.exp s))
        (fun s => angCoeff k (fun x => g (x,y)) (Real.exp s))

end ThermalCrystals.Ground
