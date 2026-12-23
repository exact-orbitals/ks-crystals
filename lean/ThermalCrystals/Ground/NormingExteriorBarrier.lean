module

public import ThermalCrystals.Ground.NormingColumnExponential
public import ThermalCrystals.Ground.TwoHoleFormPolarization
public import ThermalCrystals.Ground.TwoTagExteriorEnergy

/-! # A smooth configuration barrier between the two exterior cutoffs -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

variable {n : ℕ} {S : Lattice}

/-- Turn a smooth cutoff, equal to one on the initial support and zero on the excluded region, into
the barrier required by weighted resolvent propagation. -/
def normingBarrier (g : Rep n) (d : ℝ) : Rep n :=
  ⟨fun q => d * (1 - g q),continuous_const.mul (continuous_const.sub g.continuous)⟩

/-- Cartesian derivatives of the smooth configuration barrier. -/
def normingBarrierDerivatives {g : Rep n} (G : FirstDerivatives S g) (d : ℝ) :
    FirstDerivatives S (normingBarrier g d) where
  d i j := ⟨fun q => -d * G.d i j q,continuous_const.mul (G.d i j).continuous⟩
  first i j q t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub (G.first i j q t)).const_mul d
    convert h using 1 <;> first | rfl | simp [zero_sub,neg_mul]

/-- The squared gradient of the configuration barrier is the squared height times the squared mask
gradient. -/
theorem normingBarrier_cost {g : Rep n} (G : FirstDerivatives S g) (d : ℝ) (q : SectorConfig n) :
    ∑ i, ∑ j, ((normingBarrierDerivatives G d).d i j q)^2 = d^2 * ∑ i, ∑ j, (G.d i j q)^2 := by
  change (∑ i, ∑ j, (-d * G.d i j q)^2) = _
  simp only [mul_pow,neg_sq,Finset.mul_sum]

end ThermalCrystals.Ground
