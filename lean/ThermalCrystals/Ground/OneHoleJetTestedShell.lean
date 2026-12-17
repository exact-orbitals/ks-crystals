import ThermalCrystals.Ground.OneHoleJetAnnularL2

/-!
# The annular test of a gauged angular coefficient from a physical shell bound

`oneHole_gauged_annular_test_bound` composes the lifted-annulus shell transfer with the `L²`
bound for the annular test: a physical shell bound `∫_{3ε/5 ≤ ‖x‖ ≤ 4ε/5} ‖F‖² ≤ A² ε^{2k+3}`
gives a uniform bound on the tested gauged degree-`k` coefficient of `F`. This is the form in
which the pieces of the one-hole residual increment (J4) are paid.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace ThermalCrystals.Ground

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **The annular test of a gauged angular coefficient, from a physical shell bound.** If `F`
has mass at most `A² ε^{2k+3}` on the physical shell `3ε/5 ≤ ‖x‖ ≤ 4ε/5`, the annular test against
`e^{κ‖X‖} ‖X‖^{-k} angCoeff_{k,a} F ‖X‖` is integrable and its integral is at most
`√c₂ · √area_k · e^{|κ|ε} · A`. -/
theorem oneHole_gauged_annular_test_bound (k : ℕ) (a : Fin (2 * k + 1)) (F : Phys → V)
    (sm : StronglyMeasurable F) (κ : ℝ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (hmass : (∫⁻ x in oneHolePhysShell ε, ‖F x‖ₑ ^ 2) ≤ ENNReal.ofReal (A ^ 2 * ε ^ (2 * k + 3))) :
    let f := fun X : PartialWaveSpace k => oneHoleResidualAnnularTest k ε X •
      ((Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ F ‖X‖)
    Integrable f volume ∧
      ‖∫ X, f X‖ ≤ Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) *
        (Real.sqrt ((partialWaveArea k).toReal * Real.exp (2 * |κ| * ε)) * A) := by
  intro f
  let g : PartialWaveSpace k → V := fun X =>
    (Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ F ‖X‖
  have hsc : Measurable fun X : PartialWaveSpace k => Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹ := by
    fun_prop
  have hgm : StronglyMeasurable g := hsc.stronglyMeasurable.smul
    ((stronglyMeasurable_angCoeff ⟨k, a⟩ sm).comp_measurable measurable_norm)
  have harea : 0 < (partialWaveArea k).toReal :=
    ENNReal.toReal_pos (partialWaveArea_ne_zero k) (partialWaveArea_ne_top k)
  set B : ℝ := (partialWaveArea k).toReal * Real.exp (2 * |κ| * ε) with hB
  have hBpos : 0 < B := mul_pos harea (Real.exp_pos _)
  have hlin : (∫⁻ X in oneHoleAnnulus k ε, ‖g X‖ₑ ^ 2) ≤
      ENNReal.ofReal (B * (A ^ 2 * ε ^ (2 * k + 3))) := by
    refine (oneHole_gauged_annulus_le_shell k a F sm κ ε).trans ?_
    rw [ENNReal.ofReal_mul hBpos.le, hB, ENNReal.ofReal_mul harea.le,
      ENNReal.ofReal_toReal (partialWaveArea_ne_top k)]
    gcongr
  have henorm : ∀ X, ‖(‖g X‖ ^ 2 : ℝ)‖ₑ = ‖g X‖ₑ ^ 2 := fun X => by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  have hint : IntegrableOn (fun X => ‖g X‖ ^ 2) (oneHoleAnnulus k ε) volume := by
    refine ⟨(hgm.norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [henorm]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hmass' : (∫ X in oneHoleAnnulus k ε, ‖g X‖ ^ 2) ≤
      (Real.sqrt B * A) ^ 2 * ε ^ (2 * k + 3) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      (hgm.norm.measurable.pow_const 2).aestronglyMeasurable]
    have e : ∀ X, ENNReal.ofReal (‖g X‖ ^ 2) = ‖g X‖ₑ ^ 2 := fun X => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [e]
    rw [mul_pow, Real.sq_sqrt hBpos.le, mul_assoc]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  have := oneHoleResidualAnnularTest_L2_bound k hε (mul_pos (Real.sqrt_pos.mpr hBpos) hA)
    hgm.aestronglyMeasurable hint hmass'
  exact this

end ThermalCrystals.Ground
