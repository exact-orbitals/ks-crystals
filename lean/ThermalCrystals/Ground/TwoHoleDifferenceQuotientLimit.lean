import ThermalCrystals.Ground.TwoHoleTailYLeavesStatements
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Bounded difference quotients give a weak derivative

Route. Take the step sequence `h_k = 1 / (k + 1)`. The difference quotients `d_k` of `u` are bounded
in the Hilbert space `L²(ℝⁿ; B)`, which is separable, so the sequential Banach–Alaoglu theorem gives
a weakly convergent subsequence with limit `g`, `‖g‖² ≤ M`. Translation is unitary, so
`⟪φ ⊗ b, d_k⟫ = ⟪(difference quotient of φ ⊗ b in the opposite direction), u⟫` (discrete integration
by parts), and dominated convergence sends the right side to `-⟪∂ⱼφ ⊗ b, u⟫`. Pairing with all
`b : B` identifies the vector-valued integrals.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
namespace DifferenceQuotientLimit
set_option linter.unusedSectionVars false
universe u

theorem integral_norm_sq {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp B 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h1 : ((‖f‖ : ℝ) : ℂ) ^ 2 = ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq_to_K f).symm
  rw [L2.inner_def] at h1
  have h2 : (∫ x, ⟪f x, f x⟫_ℂ ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [inner_self_eq_norm_sq_to_K]
  rw [h2] at h1
  exact_mod_cast h1.symm

variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] {n : ℕ}

/-- Translation of an `L²` class. -/
def shift (c : EuclideanSpace ℝ (Fin n)) :
    Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →+
      Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreserving (fun x => x + c) (measurePreserving_add_right volume c)

theorem shift_ae (c : EuclideanSpace ℝ (Fin n))
    (f : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(shift c f) =ᵐ[volume] fun x => f (x + c) :=
  Lp.coeFn_compMeasurePreserving f _

theorem inner_shift (c : EuclideanSpace ℝ (Fin n))
    (f g : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪f, shift c g⟫_ℂ = ⟪shift (-c) f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have e1 : ∫ x, ⟪f x, (shift c g) x⟫_ℂ = ∫ x, ⟪f x, g (x + c)⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [shift_ae c g] with x hx
    rw [hx]
  have e2 : ∫ x, ⟪(shift (-c) f) x, g x⟫_ℂ = ∫ x, ⟪f (x + -c), g x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [shift_ae (-c) f] with x hx
    rw [hx]
  rw [e1, e2, ← integral_add_right_eq_self (fun x => ⟪f (x + -c), g x⟫_ℂ) c]
  simp


open scoped ContDiff Pointwise

theorem slope_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (e x : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (φ (x + -(t • e)) - φ x)) (𝓝[≠] 0) (𝓝 (-(fderiv ℝ φ x e))) := by
  have h1 : HasDerivAt (fun t : ℝ => x + -(t • e)) (-e) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).smul_const e).neg).const_add x
    simpa using this
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + -((0:ℝ) • e)) := by
    simpa using (hφ.differentiable (by simp) x).hasFDerivAt
  have h3 := (h2.comp_hasDerivAt (0:ℝ) h1).tendsto_slope_zero
  simpa [smul_eq_mul] using h3


theorem dct_diffQuot {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (s : EuclideanSpace ℝ (Fin n) → ℂ) (hs : LocallyIntegrable s volume)
    (e : EuclideanSpace ℝ (Fin n)) (hk : ℕ → ℝ) (hk0 : ∀ k, hk k ≠ 0) (hk1 : ∀ k, |hk k| ≤ 1)
    (hlim : Tendsto hk atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ((hk k)⁻¹ * (φ (x + -(hk k • e)) - φ x)) • s x) atTop
      (𝓝 (∫ x, (-(fderiv ℝ φ x e)) • s x)) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  set K : Set (EuclideanSpace ℝ (Fin n)) := tsupport φ with hK
  have hKc : IsCompact K := hc
  set K' : Set (EuclideanSpace ℝ (Fin n)) := K + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖e‖ with hK'
  have hK'c : IsCompact K' := hKc.add (isCompact_closedBall _ _)
  have hint : IntegrableOn s K' volume := hs.integrableOn_isCompact hK'c
  refine tendsto_integral_of_dominated_convergence
    (K'.indicator (fun x => (L : ℝ) * ‖e‖ * ‖s x‖)) ?_ ?_ ?_ ?_
  · intro k
    have hcont : Continuous fun x => (hk k)⁻¹ * (φ (x + -(hk k • e)) - φ x) :=
      continuous_const.mul ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous)
    exact hcont.aestronglyMeasurable.smul hs.aestronglyMeasurable
  · exact (integrable_indicator_iff hK'c.measurableSet).2 (hint.norm.const_mul _)
  · intro k
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 : |φ (x + -(hk k • e)) - φ x| ≤ L * (|hk k| * ‖e‖) := by
        have := hL.dist_le_mul (x + -(hk k • e)) x
        rw [Real.dist_eq, dist_eq_norm] at this
        simpa [norm_smul, mul_assoc] using this
      have hp : 0 < |hk k| := abs_pos.2 (hk0 k)
      calc (|hk k|)⁻¹ * |φ (x + -(hk k • e)) - φ x| * ‖s x‖
          ≤ (|hk k|)⁻¹ * (L * (|hk k| * ‖e‖)) * ‖s x‖ := by gcongr
        _ = L * ‖e‖ * ‖s x‖ := by field_simp
    · rw [Set.indicator_of_notMem hx]
      have h0 : φ (x + -(hk k • e)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hx ?_
        refine ⟨x + -(hk k • e), hmem, hk k • e, ?_, by simp⟩
        simpa [norm_smul, abs_le, mul_comm] using
          (show ‖hk k • e‖ ≤ ‖e‖ by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hk1 k))
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx ⟨x, hmem, 0, by simp, by simp⟩
      simp [h0, h1]
  · refine Filter.Eventually.of_forall fun x => ?_
    have h := (slope_tendsto φ hφ e x).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall hk0⟩)
    exact h.smul_const (s x)


section hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem weak_limit (d : ℕ → H) (M : ℝ) (hd : ∀ k, ‖d k‖ ≤ M) :
    ∃ g : H, ‖g‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : H, Tendsto (fun k => (inner ℂ (d (φ k)) f : ℂ)) atTop (𝓝 (inner ℂ g f)) := by
  let ℓ : ℕ → WeakDual ℂ H := fun k => WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ H (d k))
  have hmem : ∀ k, ℓ k ∈ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) M) := by
    intro k
    simp [ℓ, hd k]
  obtain ⟨a, ha, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 M hmem
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual a), ?_, φ, hφ, ?_⟩
  · simpa using ha
  · intro f
    have := ((WeakDual.eval_continuous f).tendsto a).comp hlim
    have hg : ⟪(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual a), f⟫_ℂ = a f := by
      simp [InnerProductSpace.toDual_symm_apply]
    rw [hg]
    refine this.congr fun k => ?_
    simp [ℓ, Function.comp]

end hilbert

theorem inner_rsmul_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) (r : ℝ) :
    ⟪x, r • y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp

theorem inner_rsmul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) (r : ℝ) :
    ⟪r • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
  simp

/-- Discrete integration by parts. -/
theorem dq_pairing {n : ℕ} (h : ℝ) (e : EuclideanSpace ℝ (Fin n))
    (f u : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪f, h⁻¹ • (shift (h • e) u - u)⟫_ℂ = ⟪h⁻¹ • (shift (-(h • e)) f - f), u⟫_ℂ := by
  calc ⟪f, h⁻¹ • (shift (h • e) u - u)⟫_ℂ = ((h⁻¹ : ℝ) : ℂ) * ⟪f, shift (h • e) u - u⟫_ℂ :=
        inner_rsmul_right _ _ _
    _ = ((h⁻¹ : ℝ) : ℂ) * (⟪shift (-(h • e)) f, u⟫_ℂ - ⟪f, u⟫_ℂ) := by
        rw [inner_sub_right, inner_shift]
    _ = ⟪h⁻¹ • (shift (-(h • e)) f - f), u⟫_ℂ := by
        rw [← inner_sub_left]; exact (inner_rsmul_left _ _ _).symm

/-- Test vector `φ ⊗ b`. -/
def tvec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (b : B) :
    Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (show MemLp (fun x => φ x • b) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) from
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])).toLp _

theorem tvec_ae {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (b : B) :
    ⇑(tvec φ hφ hc b) =ᵐ[volume] fun x => φ x • b :=
  MemLp.coeFn_toLp _

theorem tvec_lim {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : B) (u : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (e : EuclideanSpace ℝ (Fin n))
    (hk : ℕ → ℝ) (hk0 : ∀ k, hk k ≠ 0) (hk1 : ∀ k, |hk k| ≤ 1) (hlim : Tendsto hk atTop (𝓝 0)) :
    Tendsto (fun k => ⟪(hk k)⁻¹ • (shift (-(hk k • e)) (tvec φ hφ hc b) - tvec φ hφ hc b), u⟫_ℂ) atTop
      (𝓝 (∫ x, (-(fderiv ℝ φ x e)) • ⟪b, u x⟫_ℂ)) := by
  have hs : LocallyIntegrable (fun x => ⟪b, u x⟫_ℂ) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    ((Lp.memLp u).const_inner b).locallyIntegrable (by norm_num)
  refine (dct_diffQuot φ hφ hc _ hs e hk hk0 hk1 hlim).congr fun k => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hq := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) (-(hk k • e))).quasiMeasurePreserving.ae_eq_comp
    (tvec_ae φ hφ hc b)
  filter_upwards [Lp.coeFn_smul ((hk k)⁻¹) (shift (-(hk k • e)) (tvec φ hφ hc b) - tvec φ hφ hc b),
    Lp.coeFn_sub (shift (-(hk k • e)) (tvec φ hφ hc b)) (tvec φ hφ hc b),
    shift_ae (-(hk k • e)) (tvec φ hφ hc b), tvec_ae φ hφ hc b, hq] with x h1 h2 h3 h4 h5
  rw [h1]
  simp only [Pi.smul_apply, h2, Pi.sub_apply, h3, h4]
  have h5' : (tvec φ hφ hc b) (x + -(hk k • e)) = φ (x + -(hk k • e)) • b := h5
  rw [h5', ← sub_smul, ← smul_assoc, smul_eq_mul, inner_rsmul_left, Complex.real_smul]


end DifferenceQuotientLimit

end ThermalCrystals.Ground
