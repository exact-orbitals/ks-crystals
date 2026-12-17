import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondGate
import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport

/-! The second cut successor may be paid only in the localized form.
The replacement converges globally, and carries the same section sets. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

local notation "H" => Lp K 2 μ

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- The parameter v is the transverse derivative of the x-successor
of the original root. The source infima are those of the actual cut
successor L m applied to v. There is no global weak hypothesis on L m v. -/
theorem physical_second_paid_transport {E : Q →L[ℂ] H} (inj : Function.Injective E)
    (Z : Lp (graph E) 2 μ) (v : Lp H 2 μ) (J W B : H →L[ℂ] H)
    (χ ψ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (nest : ∀ r, ψ r * χ r = χ r)
    (localRead : ∀ᵐ x ∂μ, ((chart E inj).kinetic.compLp Z) x = ψ ‖x‖ • W (v x))
    (L : ℕ → H →L[ℂ] H) (j : Fin 3) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (small : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0))
    (gate : ∀ m u, J (L m u) = J (B (yQuot j (step m) (W u))))
    {k : ℕ} {a δ K₂ : ℝ} {form : ℕ → Phys → Q}
    (paid : ∀ m, (secEnergySet (physicalProjectedFibre E inj) k a δ
        ((L m).compLp v) J χ (form m)).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ ((L m).compLp v) J χ (form m) ≤ K₂) :
    let s := fun m => B.compLp ((yQuot j (step m)).compLp ((chart E inj).kinetic.compLp Z))
    let u₂ := B.compLp (((chart E inj).dy j).compLp Z)
    WeakTo s u₂ ∧ ∀ m,
      (secEnergySet (physicalProjectedFibre E inj) k a δ (s m) J χ (form m)).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ (s m) J χ (form m) ≤ K₂ := by
  intro s u₂
  letI : TopologicalSpace.SeparableSpace Q := separable_of_embedding E inj
  refine ⟨physical_second_local_weak inj Z B j step nz small lim, ?_⟩
  intro m
  exact physical_transport_paid meas unit
    (physical_second_local_identity J W B (L m) (yQuot j (step m)) (gate m)
      χ ψ nest v _ localRead) (paid m)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
