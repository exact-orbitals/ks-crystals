import ThermalCrystals.Ground.TwoHoleShellRatesDyadicAssembly
import ThermalCrystals.Ground.SobolevTraceMixedTrace
import ThermalCrystals.Ground.HilbertSobolevCutoff

/-! # Assemble a receiver-resolved G1 log tower into one mixed jet -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal

universe u

namespace ThermalCrystals.Ground

/-- Cartesian assembly is the same finite Euler formula for every receiver
word. The outer first-tag cutoff is applied before the jet is exported. -/
def g1RungTwoSlicedJet {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (k : ℕ) (R : ℝ) (χ : PartialWaveSpace k → ℝ)
    (U : ℕ → List (Fin 3) → ℝ → Phys → K)
    (w : List (Fin (2 * k + 3))) (v : List (Fin 3)) (z : PartialWaveSpace k × Phys) : K :=
  chartCutoffJet χ (fun b => (ball 0 R).indicator
    (DyadicAssembly.jet (fun j s => U j v s z.2) (2 * k + 3) b)) w z.1

/-- The physical log tower after the receiver cutoff. The envelope is for
the half-log windows and is integrated once in the receiver variable. -/
structure G1RungTwoSlicedData {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (k : ℕ) (ε R : ℝ) (U : ℕ → List (Fin 3) → ℝ → Phys → K) (B : Phys → ℝ) : Prop where
  envelope : Integrable (fun y => B y ^ 2)
  joint : ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
    StronglyMeasurable (fun z : ℝ × Phys => U j v z.1 z.2)
  radial : ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
    0 ≤ B y ∧
    (∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2 * R)))
      (fun s => U j v s y) (fun s => U (j+1) v s y)) ∧
    (∀ j ≤ k+1, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
      let I := Icc (Real.log t - Real.log 2) (Real.log t)
      MemLp (fun s => U j v s y) 2 (volume.restrict I) ∧
        (∫ s in I, ‖U j v s y‖ ^ 2) ≤ (B y * t ^ (-ε)) ^ 2)
  receiver : ∀ j ≤ k+1, ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
    IsHilbertSobolevJet 2 (fun v y => U j v (Real.log ‖x‖) y)

end ThermalCrystals.Ground
