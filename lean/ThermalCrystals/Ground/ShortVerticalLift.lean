import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! Receiver variation from a single mixed Sobolev energy. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground

/-- At each fixed first coordinate, the trace is a second-order jet in
three dimensions. Its Hölder constant and its value at zero are uniform
in the first coordinate and in the target Hilbert space. -/
theorem vertical_lift_bound (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2*d+3)) → List (Fin 3) →
        EuclideanSpace ℝ (Fin (2*d+3)) × EuclideanSpace ℝ (Fin 3) → K),
      IsMixedSobolevJet (d+3) 2 J → mixedJetNormSq J (d+3) 2 ≤ B → ∀ X y,
        ‖mixedPointValue J X 0‖ ≤ C ∧
        ‖mixedPointValue J X y - mixedPointValue J X 0‖ ≤ C * ‖y‖ ^ (1/2:ℝ) := by
  have hd : 2*d+3 < 2*(d+3) := by omega
  obtain ⟨A,hA,point⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 hd (by norm_num)
  obtain ⟨T,hT,trace⟩ := mixed_trace.{0} (2*d+3) 3 (d+3) 2 hd
  obtain ⟨H,hH,holder⟩ := jet_holder.{0} 3 2 (by norm_num)
  refine ⟨max (Real.sqrt (A*B)) (Real.sqrt (H*(T*B))),
    (Real.sqrt_nonneg _).trans (le_max_left _ _),?_⟩
  intro K _ _ _ _ _ J hJ energy X y
  constructor
  · exact (Real.le_sqrt_of_sq_le (((point K J hJ).2.2 X 0).trans
      (mul_le_mul_of_nonneg_left energy hA))).trans (le_max_left _ _)
  · obtain ⟨jet,cap⟩ := (trace K J hJ).2 X
    have top := hardyJetIntegral_le_hilbertJetNormSq (fun v => ⇑(mixedTrace J v X)) (le_refl 2)
    have norm := top.trans (cap.trans (mul_le_mul_of_nonneg_left energy hT))
    have hy := holder K (fun v => ⇑(mixedTrace J v X)) jet y 0
    rw [sub_zero] at hy
    have sq : ‖mixedPointValue J X y - mixedPointValue J X 0‖ ^ 2 ≤ H*(T*B) * ‖y‖ := by
      refine (hy.trans (mul_le_mul_of_nonneg_left norm (mul_nonneg hH (norm_nonneg _)))).trans_eq ?_
      ring
    refine (Real.le_sqrt_of_sq_le sq).trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ H*(T*B)),Real.sqrt_eq_rpow ‖y‖]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

end ThermalCrystals.Ground
