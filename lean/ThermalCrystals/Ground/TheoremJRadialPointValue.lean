import ThermalCrystals.Ground.TheoremJRadialTransfer
import ThermalCrystals.Ground.MixedPointValueHolderStatement
import ThermalCrystals.Ground.PartialWaveLift

/-!
# Theorem J (R-inst-B): radial point values of a mixed jet on every chart

`radial_pointValue_rep`: let `J` be a mixed Sobolev jet of orders `(e + 2, 2)` on
`ℝ^{2e+3} × ℝ³` whose value agrees almost everywhere on a product of balls with `Φ(‖X‖, y)`,
for a strongly measurable `Φ`. Then `w(r, y) = P J (r e₀, y)` (point value along one axis) is
continuous, bounded by the jet norm and `y`-Hölder of order `1/2`, and `Φ(‖X‖, y) = w(‖X‖, y)`
for almost every `(X, y)` of the same product of balls in **every** chart `ℝ^{m+1} × ℝ³`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground

/-- **Radial point values on every chart.** -/
theorem radial_pointValue_rep (hLeaf : mixed_pointValue_holder_statement.{0}) (e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2 * e + 3)) → List (Fin 3) → PartialWaveSpace e × Phys → K),
      IsMixedSobolevJet (e + 2) 2 J →
      ∀ (Φ : ℝ × Phys → K), StronglyMeasurable Φ → ∀ a b : ℝ,
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace e × Phys)), z.1 ∈ ball (0 : PartialWaveSpace e) a →
          z.2 ∈ ball (0 : Phys) b → J [] [] z = Φ (‖z.1‖, z.2)) →
      ∃ w : ℝ × Phys → K, Continuous w ∧
        (∀ r y, ‖w (r, y)‖ ^ 2 ≤ C * mixedJetNormSq J (e + 2) 2) ∧
        (∀ r y y', ‖w (r, y) - w (r, y')‖ ^ 2 ≤ C * ‖y - y'‖ * mixedJetNormSq J (e + 2) 2) ∧
        (∀ r r' y y', ‖w (r, y) - w (r', y')‖ ^ 2 ≤
          C * (|r - r'| + ‖y - y'‖) * mixedJetNormSq J (e + 2) 2) ∧
        ∀ m : ℕ, ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)) × Phys)),
          ‖z.1‖ < a → ‖z.2‖ < b → Φ (‖z.1‖, z.2) = w (‖z.1‖, z.2) := by
  obtain ⟨C₁, hC₁, hPV⟩ := mixed_pointValue.{0} (2 * e + 3) 3 (e + 2) 2 (by omega) (by norm_num)
  obtain ⟨C₂, hC₂, hH⟩ := hLeaf (2 * e + 3) 3 (e + 2) 2 (by omega) (by norm_num)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro K _ _ _ _ _ J hJ Φ hΦ a b hrep
  obtain ⟨hvc, hvae, hvb⟩ := hPV K J hJ
  have hNn : 0 ≤ mixedJetNormSq J (e + 2) 2 := mixedJetNormSq_nonneg _ _ _
  let e₀ : PartialWaveSpace e := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : PartialWaveSpace e × Phys → K := fun z => mixedPointValue J z.1 z.2
  let w : ℝ × Phys → K := fun p => v (p.1 • e₀, p.2)
  have hwc : Continuous w := hvc.comp (by fun_prop)
  refine ⟨w, hwc, fun r y => ?_, fun r y y' => ?_, fun r r' y y' => ?_, ?_⟩
  · exact (hvb _ _).trans (by gcongr; exact le_max_left _ _)
  · have := hH K J hJ (r • e₀) (r • e₀) y y'
    simp only [sub_self, norm_zero, zero_add] at this
    refine this.trans ?_
    have : 0 ≤ ‖y - y'‖ * mixedJetNormSq J (e + 2) 2 := mul_nonneg (norm_nonneg _) hNn
    nlinarith [le_max_right C₁ C₂]
  · have := hH K J hJ (r • e₀) (r' • e₀) y y'
    have hrr : ‖r • e₀ - r' • e₀‖ = |r - r'| := by
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    rw [hrr] at this
    refine this.trans ?_
    have : 0 ≤ (|r - r'| + ‖y - y'‖) * mixedJetNormSq J (e + 2) 2 :=
      mul_nonneg (by positivity) hNn
    nlinarith [le_max_right C₁ C₂]
  · intro m
    -- on the degree-`e` chart, `v` agrees with `Φ(‖X‖, y)` almost everywhere on the rectangle
    have h1 : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace e × Phys)),
        z ∈ ball (0 : PartialWaveSpace e) a ×ˢ ball (0 : Phys) b → v z = Φ (‖z.1‖, z.2) := by
      filter_upwards [hrep, hvae] with z hz hv hzU
      exact hv.trans (hz hzU.1 hzU.2)
    have hrad : ∀ z ∈ ball (0 : PartialWaveSpace e) a ×ˢ ball (0 : Phys) b,
        v z = w (‖z.1‖, z.2) := by
      intro z hz
      refine eq_of_norm_eq_of_ae_radial (m := 2 * e + 3) hvc.continuousOn Φ h1 hz ?_ rfl
      simp [norm_smul, he₀]
    let A : Set (ℝ × Phys) := {p | a ≤ p.1} ∪ {p | b ≤ ‖p.2‖} ∪ {p | Φ p = w p}
    have hA : MeasurableSet A :=
      ((measurableSet_le measurable_const measurable_fst).union
        (measurableSet_le measurable_const measurable_snd.norm)).union
        (hΦ.measurableSet_eq_fun hwc.stronglyMeasurable)
    have hmem : ∀ p : ℝ × Phys, (p.1 < a → ‖p.2‖ < b → Φ p = w p) → p ∈ A := by
      intro p hp
      by_cases h₁ : a ≤ p.1
      · exact Or.inl (Or.inl h₁)
      by_cases h₂ : b ≤ ‖p.2‖
      · exact Or.inl (Or.inr h₂)
      exact Or.inr (hp (not_le.1 h₁) (not_le.1 h₂))
    have h2 : ∀ᵐ z ∂((volume : Measure (PartialWaveSpace e)).prod (volume : Measure Phys)),
        (‖z.1‖, z.2) ∈ A := by
      filter_upwards [h1] with z hz
      refine hmem _ fun ha hb => ?_
      have hzU : z ∈ ball (0 : PartialWaveSpace e) a ×ˢ ball (0 : Phys) b :=
        ⟨mem_ball_zero_iff.2 ha, mem_ball_zero_iff.2 hb⟩
      exact (hz hzU).symm.trans (hrad z hzU)
    have h3 := ae_radial_transfer (volume : Measure (PartialWaveSpace e))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) hA h2
    filter_upwards [h3] with z hz ha hb
    rcases hz with (h | h) | h
    · exact absurd h (not_le.2 ha)
    · exact absurd h (not_le.2 hb)
    · exact h

end ThermalCrystals.Ground
