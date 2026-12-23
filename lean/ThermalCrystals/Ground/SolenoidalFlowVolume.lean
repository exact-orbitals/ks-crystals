module

public import ThermalCrystals.Ground.SolenoidalFlowDeriv

/-!
# Liouville's theorem for the flow of a divergence-free field

Let `v` be a field in the class `FlowField v K K₂` on a finite-dimensional real normed space `E`.
If its derivative is trace-free, then its flow `φ` satisfies

* `IsFlowOf.det_fderiv`: `det D(φ t)(x) = 1`;
* `IsFlowOf.measurePreserving_addHaar`: every `φ t` preserves every additive Haar measure;
* `IsFlowOf.measurePreserving`: every `φ t` preserves `volume`.

`IsFlowOf.measurableEmbedding` records that each `φ t` is a measurable embedding, which the
change of variables in integrals needs next to measure preservation.

The determinant is differentiated only at the identity, where its derivative is the trace
(`Matrix.det_one_add_smul`). The group law `D(φ (h + s))(x) = D(φ h)(φ s x) ∘ D(φ s)(x)` moves
every time to that case. Measure preservation is the change of variables formula for the
inverse map `φ (-t)`.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal

@[expose] public noncomputable section

namespace ThermalCrystals.Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The derivative of the determinant at the identity -/

/-- The determinant is a `C¹` function of a continuous linear map. -/
private lemma contDiff_det : ContDiff ℝ 1 (fun A : E →L[ℝ] E => A.det) := by
  classical
  let b := Module.finBasis ℝ E
  have hentry : ∀ j i, ContDiff ℝ 1
      (fun A : E →L[ℝ] E => LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) j i) := by
    intro j i
    have h : (fun A : E →L[ℝ] E => LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) j i) =
        fun A => (LinearMap.toContinuousLinearMap (b.coord j))
          (ContinuousLinearMap.apply ℝ E (b i) A) := by
      funext A
      simp [LinearMap.toMatrix_apply]
    rw [h]
    exact (LinearMap.toContinuousLinearMap (b.coord j)).contDiff.comp
      (ContinuousLinearMap.apply ℝ E (b i)).contDiff
  have h : (fun A : E →L[ℝ] E => A.det) =
      fun A : E →L[ℝ] E => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) (σ i) i := by
    funext A
    rw [← Matrix.det_apply', LinearMap.det_toMatrix]
  rw [h]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hentry (σ i) i)

/-- Along the line `r ↦ id + r • B` the determinant has derivative `trace B` at `r = 0`. -/
private lemma hasDerivAt_det_id_add_smul (B : E →L[ℝ] E) :
    HasDerivAt (fun r : ℝ => (ContinuousLinearMap.id ℝ E + r • B).det)
      (LinearMap.trace ℝ E (B : E →ₗ[ℝ] E)) 0 := by
  classical
  let b := Module.finBasis ℝ E
  obtain ⟨M, hM⟩ : ∃ M, M = LinearMap.toMatrix b b (B : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  have htr : LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) = M.trace := by
    rw [hM]
    exact LinearMap.trace_eq_matrix_trace ℝ b _
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ r : ℝ,
      (1 + r • M).det = 1 + M.trace * r + p.eval r * r ^ 2 :=
    ⟨_, fun r => Matrix.det_one_add_smul r M⟩
  have hdet : (fun r : ℝ => (ContinuousLinearMap.id ℝ E + r • B).det) =
      fun r => 1 + M.trace * r + p.eval r * r ^ 2 := by
    funext r
    rw [← hp r]
    change LinearMap.det ((ContinuousLinearMap.id ℝ E + r • B : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [← LinearMap.det_toMatrix b]
    congr 1
    simp [hM]
  rw [hdet, htr]
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul M.trace)).add
    ((p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))))
  convert h using 1
  · rfl
  · simp

/-- If a curve of continuous linear maps passes through the identity at time `0` with velocity
`B`, its determinant has derivative `trace B` at time `0`. -/
private lemma hasDerivAt_det_of_eq_id {Y : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E) (hY : HasDerivAt Y B 0) :
    HasDerivAt (fun r => (Y r).det) (LinearMap.trace ℝ E (B : E →ₗ[ℝ] E)) 0 := by
  have hd : HasFDerivAt (fun A : E →L[ℝ] E => A.det)
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (ContinuousLinearMap.id ℝ E))
      (ContinuousLinearMap.id ℝ E) :=
    (contDiff_det.differentiable_one _).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => ContinuousLinearMap.id ℝ E + r • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add (ContinuousLinearMap.id ℝ E)
  have h1 : HasDerivAt (fun r : ℝ => (ContinuousLinearMap.id ℝ E + r • B).det)
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (ContinuousLinearMap.id ℝ E) B) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 : HasDerivAt (fun r => (Y r).det)
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (ContinuousLinearMap.id ℝ E) B) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hY hY0.symm
  rw [h1.unique (hasDerivAt_det_id_add_smul B)] at h2
  exact h2

variable {v : E → E} {K K₂ : ℝ} {φ : ℝ → E → E}

namespace IsFlowOf

/-! ## Liouville's theorem -/

/-- **Liouville's theorem.** The flow of a field with trace-free derivative has Jacobian
determinant `1`. -/
theorem det_fderiv (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) = 0) (t : ℝ) (x : E) :
    (fderiv ℝ (φ t) x).det = 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hd : ∀ s, HasDerivAt (fun r => (fderiv ℝ (φ r) x).det) 0 s := by
    intro s
    have h1 := hasDerivAt_det_of_eq_id (hφ.fderiv_zero (φ s x))
      (hφ.hasDerivAt_fderiv hv 0 (φ s x))
    rw [hφ.zero, hφ.fderiv_zero, ContinuousLinearMap.comp_id, hdiv] at h1
    have h2 : HasDerivAt (fun h => (fderiv ℝ (φ (h + s)) x).det) 0 0 := by
      have h3 := h1.mul_const ((fderiv ℝ (φ s) x).det)
      rw [zero_mul] at h3
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
      change (fderiv ℝ (φ (h + s)) x).det = (fderiv ℝ (φ h) (φ s x)).det * (fderiv ℝ (φ s) x).det
      rw [hφ.fderiv_add_apply hv h s x]
      exact LinearMap.det_comp _ _
    have h4 : HasDerivAt (fun h => (fderiv ℝ (φ (h + s)) x).det) 0 (s - s) := by
      rw [sub_self]
      exact h2
    simpa using h4.comp_sub_const s s
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hconst, hφ.fderiv_zero]
  exact LinearMap.det_id

/-! ## Preservation of measure -/

/-- **The flow of a divergence-free field preserves every additive Haar measure.** -/
theorem measurePreserving_addHaar [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    MeasurePreserving (φ t) μ μ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmeas : Measurable (φ t) := (hφ.continuous hv t).measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hpre : φ t ⁻¹' s = φ (-t) '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨φ t y, hy, hφ.neg_apply hv t y⟩
    · rintro ⟨z, hz, rfl⟩
      change φ t (φ (-t) z) ∈ s
      rw [hφ.apply_neg hv]
      exact hz
  rw [hpre, ← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x _ => (hφ.hasFDerivAt hv (-t) x).hasFDerivWithinAt)
    (hφ.bijective hv (-t)).injective.injOn]
  simp [hφ.det_fderiv hv hdiv]

omit [FiniteDimensional ℝ E] in
/-- Each time-`t` map of the flow is a measurable embedding. -/
theorem measurableEmbedding [MeasurableSpace E] [BorelSpace E] (hφ : IsFlowOf v φ)
    (hv : FlowField v K K₂) (t : ℝ) : MeasurableEmbedding (φ t) :=
  (hφ.homeomorph hv t).measurableEmbedding

/-- **The flow of a divergence-free field preserves Lebesgue measure.** -/
theorem measurePreserving [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    MeasurePreserving (φ t) (volume : Measure E) volume :=
  hφ.measurePreserving_addHaar volume hv hdiv t

end IsFlowOf

end ThermalCrystals.Ground
