module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Radial almost-everywhere statements in Euclidean space

A set of radii is null for Lebesgue measure on `(0, ∞)` exactly when its preimage under the
norm is null in `ℝⁿ`, `n ≥ 1`. The proof uses the polar decomposition of Lebesgue measure
(`measurePreserving_homeomorphUnitSphereProd`); no measurability of the set of radii is needed.

* `volume_norm_preimage_eq_zero_iff`: the null-set comparison.
* `ae_euclidean_norm_of_ae_radius`: a property of almost every positive radius holds at the
  norm of almost every point.
* `ae_radius_of_ae_euclidean_norm`: the converse.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

/-- For any set of radii `N`, the norm preimage of `N` is null in `ℝⁿ` (`n ≥ 1`) iff the
positive part of `N` is null on the line. -/
theorem volume_norm_preimage_eq_zero_iff {n : ℕ} (hn : 0 < n) (N : Set ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ((fun X => ‖X‖) ⁻¹' N) = 0 ↔
      volume (Ioi (0 : ℝ) ∩ N) = 0 := by
  set E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]
    simpa [E] using hn
  set A : Set E := (fun X => ‖X‖) ⁻¹' N
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl
  -- step 1: remove the origin
  have h1 : (volume : Measure E) A = 0 ↔
      (volume : Measure E).comap Subtype.val (Subtype.val ⁻¹' A : Set ({0}ᶜ : Set E)) = 0 := by
    rw [hemb.comap_apply, Subtype.image_preimage_coe]
    constructor
    · intro h
      exact measure_mono_null inter_subset_right h
    · intro h
      refine measure_mono_null (t := ({0}ᶜ ∩ A) ∪ {0}) ?_ (measure_union_null h (measure_singleton 0))
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx0, hx⟩
  -- step 2: polar coordinates
  set T : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' N
  have hpre : (Subtype.val ⁻¹' A : Set ({0}ᶜ : Set E)) =
      homeomorphUnitSphereProd E ⁻¹' (univ ×ˢ T) := by
    ext x
    simp [A, T, homeomorphUnitSphereProd_apply_snd_coe]
  have h2 : (volume : Measure E).comap Subtype.val (Subtype.val ⁻¹' A : Set ({0}ᶜ : Set E)) =
      (volume : Measure E).toSphere univ *
        Measure.volumeIoiPow (Module.finrank ℝ E - 1) T := by
    rw [hpre, (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)).measure_preimage_emb
      (Homeomorph.measurableEmbedding _), Measure.prod_prod]
  have hS : (volume : Measure E).toSphere univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  -- step 3: the radial density is positive
  have h3 : Measure.volumeIoiPow (Module.finrank ℝ E - 1) T = 0 ↔
      volume (Ioi (0 : ℝ) ∩ N) = 0 := by
    have hf : AEMeasurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)))
        ((volume : Measure ℝ).comap Subtype.val) :=
      ((measurable_subtype_coe.pow_const _).ennreal_ofReal).aemeasurable
    have hpos : {r : Ioi (0 : ℝ) | ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)) ≠ 0} = univ := by
      ext r
      simp only [mem_ofPred_eq, mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos r.2 _
    rw [Measure.volumeIoiPow, withDensity_apply_eq_zero' hf, hpos, univ_inter,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply, Subtype.image_preimage_coe]
  rw [h1, h2, mul_eq_zero, or_iff_right hS, h3]

/-- **A.e. radius to a.e. point.** A property of almost every positive radius holds at the norm
of almost every point of `ℝⁿ`, `n ≥ 1`. -/
theorem ae_euclidean_norm_of_ae_radius {n : ℕ} (hn : 0 < n) {Q : ℝ → Prop}
    (h : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Q r) :
    ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Q ‖X‖ := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi, inter_comm] at h
  rw [ae_iff]
  exact (volume_norm_preimage_eq_zero_iff hn {r | ¬Q r}).mpr h

/-- **A.e. point to a.e. radius.** A radial property that holds at the norm of almost every
point of `ℝⁿ`, `n ≥ 1`, holds for almost every positive radius. -/
theorem ae_radius_of_ae_euclidean_norm {n : ℕ} (hn : 0 < n) {Q : ℝ → Prop}
    (h : ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Q ‖X‖) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Q r := by
  rw [ae_iff] at h
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi, inter_comm]
  exact (volume_norm_preimage_eq_zero_iff hn {r | ¬Q r}).mp h

end ThermalCrystals.Ground
