module

public import ThermalCrystals.Ground.CornerDipole

/-!
# Uniqueness in the expansion at a double corner

Two solutions `u₁`, `u₂` of weak Poisson equations with sources `f₁`, `f₂` on an open set differ
by a solution with source `f₁ - f₂` (`corner_weakPoisson_sub`). A continuous function times
the two Coulomb singularities `1/‖X‖` and `1/‖y‖` is locally integrable, so this applies to the
leading part of the expansion and to the function that it approximates.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

variable {k : ℕ}

private theorem pole_fst_measurable :
    Measurable (fun z : Chart k => pole (2*k+1) z.1) := by
  unfold pole; fun_prop

private theorem pole_snd_measurable :
    Measurable (fun z : Chart k => pole 1 z.2) := by
  unfold pole; fun_prop

/-- A continuous function times the two Coulomb singularities is locally integrable on an open set.
-/
theorem corner_poleSmul_locallyIntegrableOn {Ω : Set (Chart k)} (hΩ : IsOpen Ω)
    (Z ζ : ℝ) {g : Chart k → ℂ} (hg : ContinuousOn g Ω) :
    LocallyIntegrableOn (fun z => (Z * pole (2*k+1) z.1 + ζ * pole 1 z.2) • g z) Ω := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hsub : closedBall x (ε/2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε/2)).exists_bound_of_continuousOn (hg.mono hsub)
  refine ⟨ball x (ε/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hε)), ?_⟩
  have hpoles := (poles_integrableOn x (ε/2)).const_mul ((|Z|+|ζ|) * M)
  refine hpoles.mono' ?_ ?_
  · refine (((pole_fst_measurable.const_mul Z).add
      (pole_snd_measurable.const_mul ζ)).aestronglyMeasurable).smul ?_
    exact (hg.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable measurableSet_ball
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
    have hX := pole_nonneg (2*k+1) z.1
    have hY := pole_nonneg 1 z.2
    have hv : |Z * pole (2*k+1) z.1 + ζ * pole 1 z.2| ≤ (|Z|+|ζ|) * poles z := by
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul, abs_of_nonneg hX, abs_of_nonneg hY, poles]
      nlinarith [mul_nonneg (abs_nonneg Z) hY, mul_nonneg (abs_nonneg ζ) hX]
    have hgz := hM z (ball_subset_closedBall hz)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hgz
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ ((|Z|+|ζ|) * poles z) * M := mul_le_mul hv hgz (norm_nonneg _) (mul_nonneg (by positivity) (poles_nonneg z))
      _ = _ := by ring

/-- The difference of the solutions of two weak Poisson equations solves the equation with the
difference of the sources. -/
theorem corner_weakPoisson_sub {Ω : Set (Chart k)} (hΩ : IsOpen Ω)
    {u₁ u₂ f₁ f₂ : Chart k → ℂ} (h₁ : WeakPoissonOn Ω u₁ f₁) (h₂ : WeakPoissonOn Ω u₂ f₂)
    (iu₁ : LocallyIntegrableOn u₁ Ω) (iu₂ : LocallyIntegrableOn u₂ Ω)
    (if₁ : LocallyIntegrableOn f₁ Ω) (if₂ : LocallyIntegrableOn f₂ Ω) :
    WeakPoissonOn Ω (fun z => u₁ z - u₂ z) (fun z => f₁ z - f₂ z) := by
  intro φ hφ hc hs
  have hint {F : Chart k → ℂ} (hF : LocallyIntegrableOn F Ω) {ψ : Chart k → ℝ}
      (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ tsupport φ) :
      IntegrableOn (fun z => ψ z • F z) Ω := by
    have hK : IntegrableOn (fun z => ψ z • F z) (tsupport φ) :=
      (hF.integrableOn_compact_subset hs hc).continuousOn_smul hψ.continuousOn hc
    refine hK.of_forall_sdiff_eq_zero hΩ.measurableSet fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hψs h)), zero_smul]
  have hΔ := (laplacian_smooth hφ).continuous
  have hφc := hφ.continuous
  have e₁ := h₁ φ hφ hc hs
  have e₂ := h₂ φ hφ hc hs
  simp only [smul_sub]
  rw [integral_sub (hint iu₁ hΔ (laplacian_tsupport φ)) (hint iu₂ hΔ (laplacian_tsupport φ)),
    integral_sub (hint if₁ hφc subset_rfl) (hint if₂ hφc subset_rfl), e₁, e₂, smul_sub]

end ThermalCrystals.Ground
