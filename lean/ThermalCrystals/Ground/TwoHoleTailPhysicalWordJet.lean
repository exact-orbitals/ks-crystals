import ThermalCrystals.Ground.TwoHoleTailPhysicalT3KineticJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalJetRead

/-! The kinetic slices themselves give a canonical jet by the two
local test identities. Transfer it to any joint representative of
the legal words, without a global graph for the first derivative. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 volX

theorem physical_word_jet (G : AngularChartDomain F Q H 3)
    (W B : H →L[ℂ] H) (k : ℕ)
    (col : List ConormalGenerator → Lp F 2 volX)
    (Z : List ConormalGenerator → Fin 3 → Lp F 2 volX) (j₀ : ℕ)
    {R s R₀ s₀ : ℝ} (rx : R ≤ R₀) (sy : s ≤ s₀) (T : K →L[ℂ] K)
    (gate : ∀ v, ∀ᵐ y ∂volX, y ∈ ball (0:Phys) s₀ → W v y = T (v y))
    (first : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i,
      PhysicalTailDerivative T R₀ s₀ i (angularTail k (G.kinetic.compLp (col σ)))
        (angularTail k ((G.dy i).compLp (col σ))))
    (second : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i j,
      PhysicalTailDerivative T R₀ s₀ j (angularTail k ((G.dy i).compLp (col σ)))
        (angularTail k (B.compLp ((G.dy j).compLp (Z σ i))))) :
    PhysicalJointJet (fun σ => physicalKineticWord G W B k (col σ) (Z σ)) j₀ R s := by
  apply physical_joint_jet_of_rows
  intro σ hσ
  exact physical_t3_kinetic_jet (ipF := ipF) G W B k (col σ) (Z σ) rx sy T gate
    (first σ hσ) (second σ hσ)
    (fun w z => physicalKineticWord G W B k (col σ) (Z σ) w z.1 z.2)
    (ae_of_all _ fun _ _ => Filter.EventuallyEq.rfl)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
