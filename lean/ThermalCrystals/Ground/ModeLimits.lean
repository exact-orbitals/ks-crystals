module

public import ThermalCrystals.Ground.EvenJetRate
public import ThermalCrystals.Ground.PairingLimits
public import ThermalCrystals.Ground.MixedJetOrders

/-!
# Limits of the pairings of a mode with bounded vectors

The pairing of an even function of `d + 4` derivatives in `X` with a bounded sequence of vectors
has limits, and they keep the quadratic rate at the axis `X = 0`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground

attribute [local instance] InnerProductSpace.complexToReal

section Pairing

variable {n m a b : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}

/-- The pairing with a vector preserves the derivatives, and its norm is bounded. -/
theorem pairing_jet (hJ : IsMixedSobolevJet a b J) (θ : K) {A C : ℝ} (hθ : ‖θ‖ ≤ A)
    (bound : mixedJetNormSq J a b ≤ C) :
    IsMixedSobolevJet a b (fun u v z => inner ℂ θ (J u v z)) ∧
      mixedJetNormSq (fun u v z => inner ℂ θ (J u v z)) a b ≤ A ^ 2 * C := by
  let T : K →L[ℝ] ℂ := (innerSL ℂ θ).restrictScalars ℝ
  have norm : ‖T‖ ≤ A := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg θ) fun x => ?_).trans hθ
    exact norm_inner_le_norm θ x
  refine ⟨hJ.map_clm T, (mixedJetNormSq_map_clm_le hJ T).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) norm 2) bound (mixedJetNormSq_nonneg J a b)
    (sq_nonneg _)

/-- The point value of the pairing is the pairing of the point value. -/
theorem pairing_pointValue (ha : n < 2 * a) (hb : m < 2 * b) (hJ : IsMixedSobolevJet a b J) (θ : K)
    (X : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    mixedPointValue (fun u v z => inner ℂ θ (J u v z)) X y = inner ℂ θ (mixedPointValue J X y) :=
  mixedPointValue_clm ha hb hJ ((innerSL ℂ θ).restrictScalars ℝ) X y

end Pairing

/-- **The quadratic rate passes to the limit of the pairings.** -/
theorem exists_limit_rate {d : ℕ} {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, CompleteSpace (K n)]
    {J : ∀ n, List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → K n} {A C : ℝ}
    (hC : 0 ≤ C) (jet : ∀ n, IsMixedSobolevJet (d + 4) 2 (J n))
    (bound : ∀ n, mixedJetNormSq (J n) (d + 4) 2 ≤ C ^ 2)
    (even : ∀ n, ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      J n [] [] (-z.1, z.2) = J n [] [] z)
    {θ : ∀ n, K n} (hθ : ∀ n, ‖θ n‖ ≤ A) {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ}
    (limit : ∀ z, Tendsto (fun n => inner ℂ (θ n) (mixedPointValue (J n) z.1 z.2)) atTop
      (𝓝 (f z))) :
    ∃ B, ∀ X y y', ‖f (X, y) - f (0, y)‖ ≤ B * ‖X‖ ^ 2 ∧
      ‖(f (X, y) - f (0, y)) - (f (X, y') - f (0, y'))‖ ≤
        B * ‖X‖ ^ 2 * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, rate⟩ := even_jet_rate d
  have hA : 0 ≤ A := (norm_nonneg _).trans (hθ 0)
  refine ⟨A * (B * C), fun X y y' => ⟨?_, ?_⟩⟩
  · refine le_of_tendsto ((limit (X, y)).sub (limit (0, y))).norm (Eventually.of_forall fun n => ?_)
    rw [← inner_sub_right, mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hθ n) (rate hC (jet n) (bound n) (even n) X y y').1 (norm_nonneg _) hA)
  · refine le_of_tendsto (((limit (X, y)).sub (limit (0, y))).sub
      ((limit (X, y')).sub (limit (0, y')))).norm (Eventually.of_forall fun n => ?_)
    rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_right, mul_assoc, mul_assoc]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hθ n) ?_ (norm_nonneg _) hA)
    rw [← mul_assoc]
    exact (rate hC (jet n) (bound n) (even n) X y y').2

end ThermalCrystals.Ground
