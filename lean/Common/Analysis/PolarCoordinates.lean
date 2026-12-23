module

public import Mathlib

/-! # Polar coordinates about a point of `ℝ³` -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace RealAnalysis.PolarCoordinates

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³` (the direction space `Θ`). -/
noncomputable abbrev Sph := Metric.sphere (0 : E3) 1

/-- The ray map `Φ τ ϑ = c + τ ϑ`. -/
noncomputable def ray (c : E3) (τ : ℝ) (ϑ : Sph) : E3 := c + τ • (ϑ : E3)

lemma finrank_E3_sub_one : Module.finrank ℝ E3 - 1 = 2 := by simp

/-- The polar homeomorphism maps `volume` on `ℝ³ \ {0}` to `σ × τ² dτ` (Mathlib,
`measurePreserving_homeomorphUnitSphereProd`), with the dimension evaluated. -/
lemma measurePreserving_polar :
    MeasurePreserving (homeomorphUnitSphereProd E3) ((volume : Measure E3).comap (↑))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rwa [finrank_E3_sub_one] at h

/-- **Polar coordinates about `c`** for nonnegative measurable integrands:
`∫⁻ G dx = ∫⁻_{S²} ∫⁻_{τ>0} G(c + τϑ) τ² dτ dσ(ϑ)`. -/
theorem lintegral_polar (c : E3) {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ ϑ, (∫⁻ τ in Ioi (0 : ℝ), G (ray c τ ϑ) * ENNReal.ofReal (τ ^ 2))
      ∂(volume : Measure E3).toSphere := by
  have h0 : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton 0).compl
  set F : Sph × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => G (c + (p.2 : ℝ) • (p.1 : E3)) with hF
  have hFm : Measurable F := by
    refine hG.comp (measurable_const.add ?_)
    exact (measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)
  calc ∫⁻ x, G x = ∫⁻ y, G (c + y) := (lintegral_add_left_eq_self G c).symm
    _ = ∫⁻ y in ({0}ᶜ : Set E3), G (c + y) := by rw [restrict_compl_singleton]
    _ = ∫⁻ y : ({0}ᶜ : Set E3), G (c + y) ∂((volume : Measure E3).comap (↑)) :=
        (lintegral_subtype_comap h0 _).symm
    _ = ∫⁻ y : ({0}ᶜ : Set E3), F (homeomorphUnitSphereProd E3 y)
          ∂((volume : Measure E3).comap (↑)) := by
        congr 1
        funext y
        have hy : (y : E3) ≠ 0 := y.2
        have hn : ‖(y : E3)‖ ≠ 0 := norm_ne_zero_iff.2 hy
        simp only [hF, homeomorphUnitSphereProd_apply_snd_coe,
          homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = ∫⁻ p, F p ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) :=
        measurePreserving_polar.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
    _ = ∫⁻ ϑ, ∫⁻ r, F (ϑ, r) ∂(Measure.volumeIoiPow 2) ∂(volume : Measure E3).toSphere :=
        lintegral_prod _ hFm.aemeasurable
    _ = _ := by
        congr 1
        funext ϑ
        rw [Measure.volumeIoiPow]
        refine (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
          (hFm.comp measurable_prodMk_left)).trans ?_
        refine Eq.trans ?_ (lintegral_subtype_comap measurableSet_Ioi
          (fun τ : ℝ => G (ray c τ ϑ) * ENNReal.ofReal (τ ^ 2)))
        congr 1
        funext r
        simp only [Pi.mul_apply, Function.comp, hF, ray]
        rw [mul_comm]

end RealAnalysis.PolarCoordinates
