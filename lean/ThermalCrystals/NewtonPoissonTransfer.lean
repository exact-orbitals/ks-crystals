import ThermalCrystals.Inputs.NewtonPotentialPoisson

/-! The smooth-source Euclidean Poisson identity follows from the point-source
identity by translation and Fubini. All integrals use physical volume. -/

noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ContDiff Convolution Laplacian

namespace ThermalCrystals

/-- The distributional fundamental solution on physical three-space, with
the Coulomb normalization. -/
def NewtonPointLaw : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ‖x‖⁻¹ * (-(Δ φ) x)) = (4 * Real.pi) * φ 0

private theorem test_laplacian {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) := by
  constructor
  · simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply continuous_finsetSum
    intro j _
    have h : Continuous (iteratedFDeriv ℝ 2 φ) := hs.continuous_iteratedFDeriv (by simp)
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra h
    have hz : φ =ᶠ[𝓝 x] 0 := Filter.Eventually.mono ((isClosed_tsupport φ).isOpen_compl.mem_nhds h)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
    apply hx
    simpa only [Pi.zero_def, InnerProductSpace.laplacian_const] using
      (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds

private theorem translated_point (h : NewtonPointLaw) (φ : Phys → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (y : Phys) :
    (∫ x, ‖x-y‖⁻¹ * (-(Δ φ) x)) = (4 * Real.pi) * φ y := by
  let ψ := fun x : Phys => φ (x+y)
  have hs' : ContDiff ℝ ∞ ψ := hs.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight y)
  have lap (x : Phys) : (Δ ψ) x = (Δ φ) (x+y) := by
    simp only [ψ, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_right]
  let F : Phys → ℝ := fun x => ‖x-y‖⁻¹ * (-(Δ φ) x)
  calc
    _ = ∫ x, F (x+y) := (integral_add_right_eq_self (μ := volume) F y).symm
    _ = _ := by
      have eqn := h ψ hs' hc'
      simp only [lap, ψ, zero_add] at eqn
      simpa only [F, add_sub_cancel_right] using eqn

/-- Compact supports restrict the singular difference variable to one
bounded region. This proves absolute integrability before swapping integrals. -/
private theorem integrable_newton_pair {f g : Phys → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun p : Phys × Phys => f p.2 * ‖p.1-p.2‖⁻¹ * g p.1) (volume.prod volume) := by
  classical
  let k := fun x : Phys => ‖x‖⁻¹
  have hk : LocallyIntegrable k volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
    exact ae_of_all _ (fun x => by simp [k, Real.rpow_neg_one])
  obtain ⟨a,_,ha⟩ := hfc.isBounded.exists_pos_norm_lt
  obtain ⟨b,_,hb⟩ := hgc.isBounded.exists_pos_norm_lt
  let K := closedBall (0 : Phys) (a+b)
  have hK : Integrable (K.indicator k) volume := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hk.integrableOn_isCompact (isCompact_closedBall _ _))
  have hpair : Integrable (fun p : Phys × Phys => f p.2 * K.indicator k (p.1-p.2)) (volume.prod volume) :=
    (hf.integrable_of_hasCompactSupport hfc).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK
  obtain ⟨C,hC⟩ := hg.bounded_above_of_compact_support hgc
  have hbdd := hpair.mul_bdd (hg.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ (fun p : Phys × Phys => hC p.1))
  apply hbdd.congr
  filter_upwards with p
  by_cases h₁ : f p.2 = 0
  · simp [h₁]
  by_cases h₂ : g p.1 = 0
  · simp [h₂]
  have hin : p.1-p.2 ∈ K := mem_closedBall_zero_iff.mpr
    ((norm_sub_le _ _).trans (by linarith [ha p.2 (subset_closure h₁), hb p.1 (subset_closure h₂)]))
  simp [Set.indicator_of_mem hin, k]

/-- Construct both fields of the retained Poisson input from the point law.
The smooth density may have either sign and arbitrary total mass. -/
theorem newtonPotentialPoisson_of_point (h : NewtonPointLaw) : NewtonPotentialPoisson := by
  refine ⟨h, ?_⟩
  intro f φ hf hfc hφ hφc
  let g := fun x => -(Δ φ) x
  obtain ⟨hg,hgc⟩ := test_laplacian hφ hφc
  have hi := integrable_newton_pair hf.continuous hfc hg.neg hgc.neg
  let k := fun x : Phys => ‖x‖⁻¹
  let L := ContinuousLinearMap.mul ℝ ℝ
  have commute : k ⋆[L, volume] f = f ⋆[L, volume] k :=
    convolution_symm L (by ext; exact mul_comm _ _)
  calc
    _ = ∫ x, ∫ y, f y * ‖x-y‖⁻¹ * g x := by
      change (∫ x, (k ⋆[L, volume] f) x * g x) = _
      rw [commute]
      simp only [convolution_def, L, ContinuousLinearMap.mul_apply', k, integral_mul_const]
    _ = ∫ y, ∫ x, f y * ‖x-y‖⁻¹ * g x := integral_integral_swap hi
    _ = ∫ y, f y * ((4 * Real.pi) * φ y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [mul_assoc, integral_const_mul]
      rw [show (∫ x, ‖x-y‖⁻¹ * g x) = (4*Real.pi)*φ y from translated_point h φ hφ hφc y]
      ring
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)

end ThermalCrystals
