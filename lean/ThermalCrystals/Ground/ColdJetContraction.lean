import ThermalCrystals.Ground.SobolevTraceMixed

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground

/-- A fixed contraction preserves the bound on the whole mixed jet. -/
theorem IsMixedSobolevJet.normSq_map_le {n m a b : ℕ} {K K' : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup K'] [NormedSpace ℝ K']
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J) (T : K →L[ℝ] K') (hT : ‖T‖ ≤ 1) :
    mixedJetNormSq (fun w v z => T (J w v z)) a b ≤ mixedJetNormSq J a b :=
  (mixedJetNormSq_map_clm_le hJ T).trans
    (mul_le_of_le_one_left (mixedJetNormSq_nonneg J a b) (pow_le_one₀ (norm_nonneg _) hT))

end ThermalCrystals.Ground
