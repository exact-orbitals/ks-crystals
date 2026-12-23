module

public import ThermalCrystals.Ground.AxisBootstrapRescale
public import ThermalCrystals.Ground.AxisRescalingWeakChart
public import ThermalCrystals.Ground.AxisBootstrapSource
public import ThermalCrystals.Ground.AxisRescalingSourceEnvelope
public import ThermalCrystals.Ground.AxisRescalingExtraction

/-! Compactness applied to the normalized weak Coulomb problem. -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem weakPoisson_restrict_ball {d : ℕ} {u f : Chart d → ℂ} {T R : ℝ}
    (h : WeakPoissonOn (ball 0 T) u f) (hR : R ≤ T) : WeakPoissonOn (ball 0 R) u f := by
  intro φ hφ hφc hs
  have hsub : ball (0 : Chart d) R ⊆ ball 0 T := ball_subset_ball hR
  have e₁ := setIntegral_replace (μ := volume) hsub (g := fun z => laplacian φ z • u z)
    (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs (laplacian_tsupport φ hz'))), zero_smul])
  have e₂ := setIntegral_replace (μ := volume) hsub (g := fun z => φ z • f z)
    (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs hz')), zero_smul])
  rw [← e₁, ← e₂]
  exact h φ hφ hφc (hs.trans hsub)

set_option maxHeartbeats 800000 in
private theorem integrableOn_positive_dilate_ball {d : ℕ} {u : Chart d → ℂ} {t R : ℝ}
    (ht : 0 < t) (hu : IntegrableOn u (ball 0 (t*R))) :
    IntegrableOn (fun z => u (t•z)) (ball 0 R) := by
  let μ : Measure (Chart d) := volume
  let : μ.IsAddHaarMeasure := by dsimp [μ]; rw [Measure.volume_eq_prod]; infer_instance
  let e : Chart d ≃ᵐ Chart d := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  let a : ℝ≥0∞ := ENNReal.ofReal |(t^(Module.finrank ℝ (Chart d)))⁻¹|
  have hpre : e ⁻¹' ball 0 (t*R) = ball 0 R := by
    ext z
    rw [mem_preimage, show e z = t • z from rfl]
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨fun h => lt_of_mul_lt_mul_left h ht.le, fun h => mul_lt_mul_of_pos_left h ht⟩
  have hm : Measure.map e (μ.restrict (ball 0 R)) = a • μ.restrict (ball 0 (t*R)) := by
    rw [← hpre, ← e.restrict_map, show (e : Chart d → Chart d) = (fun z => t•z) from rfl,
      Measure.map_addHaar_smul μ ht.ne', Measure.restrict_smul]
  have hui : Integrable u (Measure.map e (μ.restrict (ball 0 R))) := by
    rw [hm]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact hui.comp_measurable e.measurable

/-- Each normalized sequence that satisfies the profile bound has a locally uniform weak harmonic
subsequence on the full product chart. -/
theorem normalized_two_pole_compactness {d : ℕ} {u g W : Chart d → ℂ}
    {T Z ζ b : ℝ} (hT : 0 < T) (hb : 2 ≤ b)
    (hcont : ContinuousOn u (closedBall 0 T))
    (hpde : WeakPoissonOn (ball 0 T) u (combinedSource Z ζ u g W))
    (hf : IntegrableOn (combinedSource Z ζ u g W) (ball 0 T))
    (hg : ∀ δ > (0:ℝ), ∃ r > (0:ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(b-2))
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∃ r > (0:ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖ ≤ C*radius z^b*poles z)
    {t c : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝[>] 0))
    (hc : ∀ᶠ i in atTop, (t i)^b ≤ c i)
    (hbound : ∀ R > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ i in atTop,
      ∀ z ∈ ball (0 : Chart d) R, ‖(c i)⁻¹ • u (t i•z)‖ ≤ M) :
    ∃ H : C(Chart d,ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun i z => (c (σ i))⁻¹ • u (t (σ i)•z))
        H atTop (closedBall (0 : Chart d) R)) ∧
      ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0 := by
  let r (i : ℕ) := T/(t i)
  let U (i : ℕ) (z : Chart d) := (c i)⁻¹ • u (t i • z)
  let F (i : ℕ) (z : Chart d) := ((t i)^2*(c i)⁻¹) • combinedSource Z ζ u g W (t i • z)
  have hrad (i : ℕ) : t i*r i = T := by dsimp [r]; field_simp [(ht i).ne']
  have hr : Tendsto r atTop atTop := by
    simpa only [r, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp htlim).const_mul_atTop hT
  have hcu (i : ℕ) : ContinuousOn (U i) (ball 0 (r i)) := by
    change ContinuousOn ((c i)⁻¹ • (fun z : Chart d => u (t i • z))) (ball 0 (r i))
    refine ContinuousOn.const_smul ?_ _
    apply hcont.comp (continuous_const_smul (t i)).continuousOn
    intro z hz
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ht i).le, ← hrad i]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (ht i).le
  have hu : IntegrableOn u (ball 0 T) :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 T)).mono_set ball_subset_closedBall
  have hIU (i : ℕ) : IntegrableOn (U i) (ball 0 (r i)) := by
    change Integrable ((c i)⁻¹ • (fun z : Chart d => u (t i • z))) _
    exact (integrableOn_positive_dilate_ball (ht i) (u := u) (by rwa [hrad i])).smul _
  have hIF (i : ℕ) : IntegrableOn (F i) (ball 0 (r i)) := by
    change Integrable (((t i)^2*(c i)⁻¹) •
      (fun z : Chart d => combinedSource Z ζ u g W (t i • z))) _
    exact (integrableOn_positive_dilate_ball (ht i) (u := combinedSource Z ζ u g W)
      (by rwa [hrad i])).smul _
  have heq (i : ℕ) : WeakPoissonOn (ball 0 (r i)) (U i) (F i) :=
    WeakPoissonOn.rescale_normalized_ball (ht i) (by rwa [hrad i])
  have heq' (R : ℝ) : ∀ᶠ i in atTop, WeakPoissonOn (ball 0 R) (U i) (F i) :=
    (hr.eventually_ge_atTop R).mono fun i hi => weakPoisson_restrict_ball (heq i) hi
  have hsmall (R ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ᵐ z ∂volume.restrict (ball 0 R),
      ‖F i z‖ ≤ ε*(1+poles z) := by
    by_cases hR : 0 < R
    · obtain ⟨M, hM, hU⟩ := hbound R hR
      have henv := eventually_rescaled_two_pole_source_small (Z := Z) (ζ := ζ) hb hR htlim hc hU hg hC hW hε
      filter_upwards [henv] with i hi
      have coef (a w : ℝ) :
          ((t i)^2*(c i)⁻¹)*(Z*((t i)⁻¹*a)+ζ*((t i)⁻¹*w)) =
            ((t i*Z)*a+(t i*ζ)*w)*(c i)⁻¹ := by
        have ht' : (t i)^2*(t i)⁻¹=t i := by
          rw [pow_two, mul_assoc, mul_inv_cancel₀ (ht i).ne', mul_one]
        calc
          _ = ((t i)^2*(t i)⁻¹)*(c i)⁻¹*(Z*a+ζ*w) := by ring
          _ = _ := by rw [ht']; ring
      have poleD (k : ℕ) (x : Dim k) : pole k (t i • x) = (t i)⁻¹*pole k x := by
        rw [pole, pole, norm_smul, Real.norm_of_nonneg (ht i).le, mul_inv_rev, mul_comm]
      filter_upwards [hi] with z hz
      change ‖((t i)^2*(c i)⁻¹) • combinedSource Z ζ u g W (t i•z)‖ ≤ _
      simpa only [combinedSource, Prod.smul_fst, Prod.smul_snd, poleD,
        smul_add, smul_smul, coef] using hz
    · exact .of_forall fun i => by simp [ball_eq_empty.mpr (le_of_not_gt hR)]
  have hbounded (R : ℝ) : ∃ M : ℝ, ∀ᶠ i in atTop, ∀ z ∈ ball 0 R, ‖U i z‖ ≤ M := by
    obtain ⟨M, _, hM⟩ := hbound (max 1 R) (zero_lt_one.trans_le (le_max_left _ _))
    exact ⟨M, hM.mono fun i hi z hz => hi z (ball_subset_ball (le_max_right _ _) hz)⟩
  exact exists_locallyUniform_zero_source_subsequence hr hcu hIU hIF heq heq' hbounded hsmall

end ThermalCrystals.Ground.AxisBootstrap
