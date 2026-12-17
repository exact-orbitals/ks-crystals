import ThermalCrystals.Ground.DyadicAssemblyPolar
import ThermalCrystals.Ground.LogShellWeakDerivative

/-! # Weak log differentiation on a punctured physical ball -/

noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground.DyadicAssembly

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- A smooth flux supported on a compact interval of positive radii can be used as
an ordinary compactly supported test on the real line. -/
private theorem positive_test {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    {ε R : ℝ} (he : 0 < ε) (hzero : ∀ r, 0 < r → r ∉ Icc ε R → A r = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Icc ε R ∧
      ∀ r, 0 < r → ψ r = A r ∧ deriv ψ r = deriv A r := by
  let ψ := (Ioi (0:ℝ)).indicator A
  have hs : Function.support ψ ⊆ Icc ε R := by
    intro r hr
    by_contra hout
    apply hr
    by_cases hp : 0 < r
    · simpa only [ψ, indicator_of_mem (show r ∈ Ioi (0:ℝ) from hp)] using hzero r hp hout
    · exact indicator_of_notMem hp A
  have ht : tsupport ψ ⊆ Icc ε R := closure_minimal hs isClosed_Icc
  have heq (r : ℝ) (hr : 0 < r) : ψ =ᶠ[𝓝 r] A :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (show r ∈ Ioi (0:ℝ) from hr))
      (fun _ hx => indicator_of_mem hx A)
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
    ht, fun r hr => ⟨(heq r hr).self_of_nhds, (heq r hr).deriv_eq⟩⟩
  intro r
  by_cases hr : r ∈ tsupport ψ
  · exact hA.contDiffAt.congr_of_eventuallyEq (heq _ (he.trans_le (ht hr).1))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hr)


/-- The flux of an interior test is an ordinary one-dimensional test strictly inside the same
radial chart. This keeps both puncture and outer-boundary supports under control. -/
private theorem compact_flux_test (d : ℕ) {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin (d+1)) → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 R) (h0 : 0 ∉ tsupport φ) (v : EuclideanSpace ℝ (Fin (d+1))) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 R ∧
      ∀ r, 0 < r → ψ r = radialFluxTest d φ v r ∧ deriv ψ r = deriv (radialFluxTest d φ v) r := by
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp (isClosed_tsupport φ |>.isOpen_compl.mem_nhds h0)
  obtain ⟨B,hB,sub⟩ : ∃ B < R, tsupport φ ⊆ closedBall 0 B := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨0,hR,h ▸ empty_subset _⟩
    · obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖z‖,mem_ball_zero_iff.mp (hs hz),fun x hx => mem_closedBall_zero_iff.mpr (hmax hx)⟩
  obtain ⟨ψ,hψ,hcψ,hsub,eqn⟩ := positive_test (contDiff_radialFluxTest d hd v) he (R := B) (by
    intro r hr hout
    have vanish (u : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) : φ (r • (u : EuclideanSpace ℝ (Fin (d+1)))) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have hn : ‖r • (u:EuclideanSpace ℝ (Fin (d+1)))‖ = r := by simp [norm_smul,abs_of_pos hr]
      apply hout
      constructor
      · by_contra! hlt
        exact (he' (by simpa only [mem_ball,dist_zero_right,hn] using hlt)) hx
      · simpa only [mem_closedBall,dist_zero_right,hn] using sub hx
    simp [radialFluxTest,vanish])
  exact ⟨ψ,hψ,hcψ,fun r hr => ⟨he.trans_le (hsub hr).1,(hsub hr).2.trans_lt hB⟩,eqn⟩

omit [CompleteSpace H] in
private theorem radialGradient_sum (d : ℕ) {B : ℝ → H} (v : (EuclideanSpace ℝ (Fin (d+1))))
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : (EuclideanSpace ℝ (Fin (d+1)))) 1) :
    (∑ j, v j • (((r • (u : (EuclideanSpace ℝ (Fin (d+1))))) j / ‖r • (u : (EuclideanSpace ℝ (Fin (d+1))))‖) •
      B ‖r • (u : (EuclideanSpace ℝ (Fin (d+1))))‖)) = inner ℝ v (u : (EuclideanSpace ℝ (Fin (d+1)))) • B r := by
  have hn : ‖r • (u:(EuclideanSpace ℝ (Fin (d+1))))‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  rw [hn]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne', smul_smul,
    ← Finset.sum_smul]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]


omit [CompleteSpace H] in
/-- L² on a measurable set suffices to pair a locally supported continuous multiplier
against the actual function on all Euclidean space. -/
theorem integrable_test_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {U : Set E} (hU : MeasurableSet U) {f : E → H} (hf : MemLp f 2 (volume.restrict U))
    {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable (fun x => g x • f x) := by
  have hi : MemLp (U.indicator f) 2 volume := (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 hf
  apply ((hi.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hc).congr
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
  · simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]

/-- A weak derivative in the physical radius gives all angular directions on the punctured
ball. The weak identity is only used on the actual support of the directional test flux. -/
theorem radial_weak_on_ball (d : ℕ) {R : ℝ} (hR : 0 < R) {V B : ℝ → H}
    (hf : MemLp (fun z : EuclideanSpace ℝ (Fin (d+1)) => V ‖z‖) 2 (volume.restrict (ball 0 R)))
    (hg : MemLp (fun z : EuclideanSpace ℝ (Fin (d+1)) => B ‖z‖) 2 (volume.restrict (ball 0 R)))
    (hweak : HasLogShellDerivativeOn (Ioo 0 R) V B)
    {φ : EuclideanSpace ℝ (Fin (d+1)) → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 R) (h0 : 0 ∉ tsupport φ) (v : EuclideanSpace ℝ (Fin (d+1))) :
    (∫ z, fderiv ℝ φ z v • V ‖z‖) = -∫ z, φ z • ∑ j, v j • ((z j / ‖z‖) • B ‖z‖) := by
  obtain ⟨ψ,hψ,hψc,hψs,heq⟩ := compact_flux_test d hR hd hc hs h0 v
  have hL : Integrable (fun z : EuclideanSpace ℝ (Fin (d+1)) => fderiv ℝ φ z v • V ‖z‖) :=
    integrable_test_smul measurableSet_ball hf
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hd.continuous_fderiv (by simp)))
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have hR' (j : Fin (d+1)) : MemLp (fun z : EuclideanSpace ℝ (Fin (d+1)) => (z j / ‖z‖) • B ‖z‖)
      2 (volume.restrict (ball 0 R)) := by
    have hm := (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) j).measurable.div continuous_norm.measurable
    apply hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    apply ae_of_all
    intro z
    change ‖(z j / ‖z‖) • B ‖z‖‖ ≤ ‖B ‖z‖‖
    rw [norm_smul,norm_div,Real.norm_of_nonneg (norm_nonneg z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (PiLp.norm_apply_le z j) (norm_nonneg z))
  have hsum : MemLp (fun z : EuclideanSpace ℝ (Fin (d+1)) => ∑ j, v j • ((z j / ‖z‖) • B ‖z‖)) 2
      (volume.restrict (ball 0 R)) := memLp_finsetSum _ (fun j _ => (hR' j).const_smul (v j))
  have hR := integrable_test_smul measurableSet_ball hsum hd.continuous hc hs
  have h1 : (∫ z : (EuclideanSpace ℝ (Fin (d+1))), fderiv ℝ φ z v • V ‖z‖) = ∫ r in Ioi (0:ℝ), deriv ψ r • V r := by
    rw [integral_polar d hL]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_deriv_radialFluxTest d hd hc v] with r hr hD
    rw [(heq r hr).2,hD, mul_smul, ← integral_smul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < r from hr), norm_eq_of_mem_sphere u, mul_one]
  have h2 : (∫ z : (EuclideanSpace ℝ (Fin (d+1))), φ z • ∑ j, v j • ((z j / ‖z‖) • B ‖z‖)) =
      ∫ r in Ioi (0:ℝ), ψ r • B r := by
    rw [integral_polar d hR]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(heq r hr).1, radialFluxTest, mul_smul, ← integral_smul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    rw [radialGradient_sum d v hr u, smul_smul, mul_comm]
  rw [h1,h2,setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr ((hψs (tsupport_deriv_subset h)).1)),zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr ((hψs h).1)),zero_smul])]
  exact hweak ψ hψ hψc hψs

end ThermalCrystals.Ground.DyadicAssembly
