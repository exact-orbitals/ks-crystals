import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! # Mixed point-value compatibility for Theorem M

The pointwise compatibility is needed even when the available base equality
is only local and almost everywhere. In particular, it applies to the
evaluation map of the exterior form carrier in the tested second-trace equation and the leading trace-moment bound.
-/

noncomputable section

open MeasureTheory Set Filter

universe u v

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- Continuous linear maps respect the point values of compatible mixed jets on
an open set, even if the orders of the two jets differ. -/
def mixedPointValue_map_on_statement : Prop :=
  ∀ {n m a b a' b' : ℕ}, n < 2 * a → m < 2 * b → n < 2 * a' → m < 2 * b' →
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : K →L[ℝ] H)
      (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
      (J' : List (Fin n) → List (Fin m) → Euc n × Euc m → H),
      IsMixedSobolevJet a b J → IsMixedSobolevJet a' b' J' →
        ∀ U : Set (Euc n × Euc m), IsOpen U →
          (fun z => A (J [] [] z)) =ᵐ[(volume : Measure (Euc n × Euc m)).restrict U] J' [] [] →
          EqOn (fun z => A (mixedPointValue J z.1 z.2))
            (fun z => mixedPointValue J' z.1 z.2) U

end ThermalCrystals.Ground
