module

public import ThermalCrystals.Ground.TransportedField
public import ThermalCrystals.ForceBalanceCollisionChart

/-!
# The divergence of the trial field of smeared charges moved by a flow

The transported electric field plus `4π` times the correction field has weak divergence `4π` times
the smeared charge of the moved configuration, up to a constant.

It is enough to test against the nonconstant characters `Ψ` on the fundamental region centred at
`c`, which the flow maps onto itself. For the transported field the test function becomes `Ψ ∘ φ_t
= Ψ + g`. The term of `Ψ` is the divergence of the electric field. The function `g` is `C¹` with
compact support and has integral zero, because the flow preserves the volume; so Poisson's
equation gives its term, and the constant background drops out. The correction field accounts for
the difference between moved and transported charges. The ball of radius `R + a` embeds in the
torus, so the smeared charges near the ball of the flow do not meet their translates.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff Laplacian

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## Integration by parts and Gauss' law for the lifted field -/

/-- Integration by parts against a gradient. -/
private lemma integral_fderiv_gradient {g : Phys → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {Φ : Phys → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    ∫ x, fderiv ℝ g x (gradient Φ x) = -∫ x, g x * ((Δ Φ x : ℝ) : ℂ) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → Phys, e = fun j => EuclideanSpace.single j (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → Phys → ℂ, h = fun j y => ((fderiv ℝ Φ y (e j) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  have hhc : ∀ j, ContDiff ℝ 1 (h j) := fun j => by
    rw [hh]
    exact Complex.ofRealCLM.contDiff.comp (hΦ1.clm_apply contDiff_const)
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  -- the gradient in coordinates
  have hpt : ∀ x, fderiv ℝ g x (gradient Φ x) = ∑ j, fderiv ℝ g x (e j) * h j x := by
    intro x
    have hw : gradient Φ x = ∑ j, (gradient Φ x) j • e j := by
      rw [he]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hj : ∀ j, (gradient Φ x) j = fderiv ℝ Φ x (e j) := by
      intro j
      rw [he, ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hj, hh, Complex.real_smul, mul_comm]
  -- the Laplacian in coordinates
  have hlap : ∀ x, ((Δ Φ x : ℝ) : ℂ) = ∑ j, fderiv ℝ (h j) x (e j) := by
    intro x
    have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
      (hΦ1.differentiable_one x).hasFDerivAt
    have h1 : ∀ j, fderiv ℝ (h j) x (e j) =
        ((fderiv ℝ (fderiv ℝ Φ) x (e j) (e j) : ℝ) : ℂ) := by
      intro j
      have h2 : HasFDerivAt (h j) (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ Φ) x))) x := by
        rw [hh]
        exact Complex.ofRealCLM.hasFDerivAt.comp x
          ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hD)
      rw [h2.fderiv]
      rfl
    simp_rw [h1]
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Φ
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, he]
    push_cast
    rfl
  -- integration by parts in each coordinate
  have hint1 : ∀ j, Integrable fun x => fderiv ℝ g x (e j) * h j x := fun j =>
    ((hdg.clm_apply continuous_const).mul (hhc j).continuous).integrable_of_hasCompactSupport
      (hgc.fderiv_apply ℝ (e j)).mul_right
  have hint2 : ∀ j, Integrable fun x => g x * fderiv ℝ (h j) x (e j) := fun j =>
    (hg.continuous.mul (((hhc j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgc.mul_right
  have hint3 : ∀ j, Integrable fun x => g x * h j x := fun j =>
    (hg.continuous.mul (hhc j).continuous).integrable_of_hasCompactSupport hgc.mul_right
  have hibp : ∀ j, ∫ x, g x * fderiv ℝ (h j) x (e j) = -∫ x, fderiv ℝ g x (e j) * h j x :=
    fun j => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint1 j) (hint2 j) (hint3 j)
      (fun x _ => hg.differentiable_one x) (fun x _ => (hhc j).differentiable_one x)
  simp_rw [hpt, hlap, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint1 j, integral_finsetSum _ fun j _ => hint2 j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hibp j, neg_neg]

/-- The lifted smeared potential is smooth. -/
lemma contDiff_lift_smearedPotential (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (X : List (ℝ × Cell)) :
    ContDiff ℝ ∞ (S.lift (smearedPotential S G η X)) := by
  have e : S.lift (smearedPotential S G η X) = smearChart S G η X 0 := by
    funext x
    change smearedPotential S G η X (toCell (toCoord S x)) =
      smearedPotential S G η X (toCell (0 + toCoord S x))
    rw [zero_add]
  rw [e]
  exact smearChart_contDiff S hG η X 0

/-- The lifted electric field is minus the gradient of the lifted potential. -/
lemma gradient_lift_smearedPotential (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (X : List (ℝ × Cell)) (x : Phys) :
    gradient (S.lift (smearedPotential S G η X)) x = -S.lift (neutralField S G η X) x := by
  have grad := smeared_chart_gradient S hG η X 0 x
  simp only [zero_add] at grad
  exact grad

/-- **Gauss' law for the lifted electric field against a compactly supported `C¹` function.** The
constant background appears with the integral of the test function. -/
private lemma integral_fderiv_lift_neutralField (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (X : List (ℝ × Cell)) {g : Phys → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ x, fderiv ℝ g x (S.lift (neutralField S G η X) x) =
      -(((4 * Real.pi : ℝ) : ℂ) * ∫ x, g x * ((S.lift (smearedCharge S η X) x : ℝ) : ℂ)) +
        ((4 * Real.pi * ∫ θ, smearedCharge S η X θ ∂μcell : ℝ) : ℂ) * ∫ x, g x := by
  have hΦ := contDiff_lift_smearedPotential S hG η X
  have hibp := integral_fderiv_gradient hg hgc (hΦ.of_le (by norm_num))
  have hρ : Continuous (S.lift (smearedCharge S η X)) :=
    (continuous_of_isSmoothCell (smearedCharge_smooth S η X)).comp (continuous_reducePosition S)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hgρ : Integrable fun x => g x * ((S.lift (smearedCharge S η X) x : ℝ) : ℂ) :=
    (hg.continuous.mul (Complex.continuous_ofReal.comp hρ)).integrable_of_hasCompactSupport
      hgc.mul_right
  have h1 : ∀ x, fderiv ℝ g x (S.lift (neutralField S G η X) x) =
      -fderiv ℝ g x (gradient (S.lift (smearedPotential S G η X)) x) := fun x => by
    rw [gradient_lift_smearedPotential S hG η X x, map_neg, neg_neg]
  have h2 : ∀ x, g x * ((Δ (S.lift (smearedPotential S G η X)) x : ℝ) : ℂ) =
      ((4 * Real.pi * ∫ θ, smearedCharge S η X θ ∂μcell : ℝ) : ℂ) * g x -
        ((4 * Real.pi : ℝ) : ℂ) * (g x * ((S.lift (smearedCharge S η X) x : ℝ) : ℂ)) := fun x => by
    have hp := smearedPoisson_centered hG η X x
    have hp' : Δ (S.lift (smearedPotential S G η X)) x =
        -(4 * Real.pi * (S.lift (smearedCharge S η X) x - ∫ θ, smearedCharge S η X θ ∂μcell)) := by
      rw [← hp, neg_neg]
    rw [hp']
    push_cast
    ring
  simp_rw [h1]
  rw [integral_neg, hibp, neg_neg]
  simp_rw [h2]
  rw [integral_sub (hgi.const_mul _) (hgρ.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-! ## The periodized density on a fundamental region -/

section Bumps

variable {n : ℕ} {a ρ : ℝ} {η : NeutralSmear} {S : Lattice}

/-- If the support of the density fits in the fundamental region, then the periodized density is
the density at the representative in the region centred at the origin. -/
lemma periodizedSmear_eq_chart (hη : GreenSmear a η.profile) (hfit : ChartFits S ρ)
    (ha : a ≤ 2 * ρ) (θ : Cell) :
    periodizedSmear S η.profile θ = η.profile (chartPoint S 0 θ) := by
  refine ThermalCrystals.ForceBalance.periodized_chart_value S (centredChart S 0) ?_ θ
  have h1 : tsupport η.profile ⊆ closedBall (0 : Phys) a :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  exact h1.trans ((closedBall_subset_closedBall ha).trans (closedBall_subset_chartRegion hfit 0))

/-- Near the centre of the fundamental region the periodized density about a point of the region
is the density itself: its other lattice translates do not reach the ball of radius `R`. -/
private lemma periodizedSmear_sub_eq {R : ℝ} (hη : GreenSmear a η.profile) (hR : 0 ≤ R)
    (hfit : ChartFits S (R + a)) {c x z : Phys} (hx : ‖x - c‖ ≤ R)
    (hz : z ∈ hardyChartRegion S (centredChart S c)) :
    periodizedSmear S η.profile (reducePosition S x - reducePosition S z) = η.profile (x - z) := by
  have ha := hη.radius_pos
  rw [← reducePosition_sub, periodizedSmear_eq_chart hη hfit (by linarith)]
  obtain ⟨y, hy⟩ : ∃ y : Phys, y = chartPoint S 0 (reducePosition S (x - z)) := ⟨_, rfl⟩
  have hycell : reducePosition S y = reducePosition S (x - z) := by
    rw [hy, reducePosition_chartPoint]
  rw [← hy]
  by_cases hlt : ‖y‖ < a
  · have hw : x - y ∈ hardyChartRegion S (centredChart S c) := by
      refine closedBall_subset_chartRegion hfit c (mem_closedBall_iff_norm.mpr ?_)
      have h1 : ‖x - y - c‖ ≤ ‖x - c‖ + ‖y‖ := by
        rw [show x - y - c = (x - c) - y by abel]
        exact norm_sub_le _ _
      linarith
    have hcp : reducePosition S (x - y) = reducePosition S z := by
      rw [reducePosition_sub, hycell, reducePosition_sub, sub_sub_cancel]
    have hxy : x - y = z := by
      rw [← chartPoint_reducePosition_of_mem S c hw, hcp, chartPoint_reducePosition_of_mem S c hz]
    rw [← hxy, sub_sub_cancel]
  · rw [smearProfile_eq_zero_of_le hη (not_lt.mp hlt)]
    symm
    by_contra hne
    have hxz : ‖x - z‖ < a := by
      by_contra h
      exact hne (smearProfile_eq_zero_of_le hη (not_lt.mp h))
    have hmem : x - z ∈ hardyChartRegion S (centredChart S 0) :=
      closedBall_subset_chartRegion hfit 0 (mem_closedBall_zero_iff.mpr (by linarith))
    have hyx : y = x - z := by
      rw [hy]
      exact chartPoint_reducePosition_of_mem S 0 hmem
    rw [hyx] at hlt
    exact hlt hxz

/-- **One periodized density.** The integral over a fundamental region of a periodic function
against the periodized density about the projection of `w` is the integral over space against the
density about `w`. -/
private lemma chart_integral_bump (hη : GreenSmear a η.profile) (hfit : ChartFits S ρ)
    (ha : a ≤ 2 * ρ) (c w : Phys) (f : Cell → ℂ) :
    ∫ x in hardyChartRegion S (centredChart S c),
        S.lift f x * ((periodizedSmear S η.profile (reducePosition S x - reducePosition S w) : ℝ) : ℂ) =
      ∫ x, η.profile (x - w) • S.lift f x := by
  have key : ∀ b : Fin 3 → ℝ, ∫ x in hardyChartRegion S b,
      S.lift f x * ((periodizedSmear S η.profile (reducePosition S x - reducePosition S w) : ℝ) : ℂ) =
        (S.vol : ℂ) * ∫ θ, f θ *
          ((periodizedSmear S η.profile (θ - reducePosition S w) : ℝ) : ℂ) ∂μcell := by
    intro b
    rw [Ground.Transport.hardyChartRegion_eq_window]
    exact ThermalCrystals.Quotient.integral_lift_window S b
      (fun θ => f θ * ((periodizedSmear S η.profile (θ - reducePosition S w) : ℝ) : ℂ))
  have hzero : ∀ x, x ∉ hardyChartRegion S (centredChart S w) →
      η.profile (x - w) • S.lift f x = 0 := by
    intro x hx
    have hxa : a ≤ ‖x - w‖ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hx (closedBall_subset_chartRegion hfit w (mem_closedBall_iff_norm.mpr (by linarith)))
    rw [smearProfile_eq_zero_of_le hη hxa, zero_smul]
  rw [key (centredChart S c), ← key (centredChart S w),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_fun (measurableSet_chartRegion S w) fun x hx => ?_
  have hmem : x - w ∈ hardyChartRegion S (centredChart S 0) := by
    rw [mem_chartRegion_iff] at hx ⊢
    simpa using hx
  change S.lift f x * ((periodizedSmear S η.profile (reducePosition S x - reducePosition S w) : ℝ) : ℂ) =
    η.profile (x - w) • S.lift f x
  rw [← reducePosition_sub, periodizedSmear_eq_chart hη hfit ha,
    chartPoint_reducePosition_of_mem S 0 hmem, Complex.real_smul, mul_comm]

/-- The smeared charge of the electrons is minus the sum of the periodized densities. -/
lemma smearedCharge_electronCharges (S : Lattice) (η : NeutralSmear)
    (q : Fin n → Cell × Fin 2) (θ : Cell) :
    smearedCharge S η (electronCharges q) θ =
      -∑ i, periodizedSmear S η.profile (θ - (q i).1) := by
  simp [smearedCharge, electronCharges, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- **The smeared charge of the electrons.** The integral over a fundamental region of a
continuous periodic function against the smeared charge of electrons at the projections of the
points `w i` is minus the sum of its integrals over space against the densities about the `w i`.
-/
private lemma chart_charge_bumps (hη : GreenSmear a η.profile) (hfit : ChartFits S ρ)
    (ha : a ≤ 2 * ρ) (c : Phys) {f : Cell → ℂ} (hf : Continuous f) (w : Fin n → Phys)
    (q : Fin n → Cell × Fin 2) (hq : ∀ i, (q i).1 = reducePosition S (w i)) :
    ∫ x in hardyChartRegion S (centredChart S c),
        S.lift f x * ((S.lift (smearedCharge S η (electronCharges q)) x : ℝ) : ℂ) =
      -∑ i, ∫ x, η.profile (x - w i) • S.lift f x := by
  have hpt : ∀ x, S.lift f x * ((S.lift (smearedCharge S η (electronCharges q)) x : ℝ) : ℂ) =
      -∑ i, S.lift f x *
        ((periodizedSmear S η.profile (reducePosition S x - reducePosition S (w i)) : ℝ) : ℂ) := by
    intro x
    change S.lift f x * ((smearedCharge S η (electronCharges q) (reducePosition S x) : ℝ) : ℂ) = _
    rw [smearedCharge_electronCharges]
    simp_rw [hq]
    push_cast
    rw [mul_neg, Finset.mul_sum]
  have hP : Continuous (periodizedSmear S η.profile) :=
    continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), IntegrableOn (fun x => S.lift f x *
      ((periodizedSmear S η.profile (reducePosition S x - reducePosition S (w i)) : ℝ) : ℂ))
      (hardyChartRegion S (centredChart S c)) := fun i _ =>
    integrableOn_chartRegion S _ ((hf.comp (continuous_reducePosition S)).mul
      (Complex.continuous_ofReal.comp
        (hP.comp ((continuous_reducePosition S).sub continuous_const))))
  simp_rw [hpt]
  rw [integral_neg, integral_finsetSum _ hint]
  simp_rw [chart_integral_bump hη hfit ha c]

end Bumps

/-! ## The flow on the fundamental region -/

section Flow

variable {n : ℕ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R a : ℝ}

private lemma flow_apply_eq_self (h : LocalFlow c R K K₂ v φ) (τ : ℝ) {x : Phys}
    (hx : R ≤ ‖x - c‖) : φ τ x = x :=
  h.isFlow.apply_of_eq_zero h.isField (h.support x hx) τ

/-- **The transported field against a gradient, on the fundamental region.** The flow maps the
region onto itself, so the identity holds with both integrals restricted to it. -/
private lemma piola_test_region (h : LocalFlow c R K K₂ v φ) {S : Lattice}
    (hfit : ChartFits S R) {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (F : Phys → Phys) :
    ∫ x in hardyChartRegion S (centredChart S c), fderiv ℝ Ψ x (piolaTransform φ t F x) =
      ∫ x in hardyChartRegion S (centredChart S c), fderiv ℝ (fun x => Ψ (φ t x)) x (F x) := by
  have hΩ := measurableSet_chartRegion S c
  have hpt := integral_piolaTransform_gradient h hΨ t ((hardyChartRegion S (centredChart S c)).indicator F)
  have e1 : (fun x => fderiv ℝ (fun x => Ψ (φ t x)) x
      ((hardyChartRegion S (centredChart S c)).indicator F x)) =
      (hardyChartRegion S (centredChart S c)).indicator
        (fun x => fderiv ℝ (fun x => Ψ (φ t x)) x (F x)) := by
    funext x
    by_cases hx : x ∈ hardyChartRegion S (centredChart S c)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  have e2 : (fun y => fderiv ℝ Ψ y
      (piolaTransform φ t ((hardyChartRegion S (centredChart S c)).indicator F) y)) =
      (hardyChartRegion S (centredChart S c)).indicator
        (fun y => fderiv ℝ Ψ y (piolaTransform φ t F y)) := by
    funext y
    have hiff := apply_mem_chartRegion_iff S c R (φ (-t)) hfit
      (h.isFlow.bijective h.isField (-t)).injective
      (fun x hx => flow_apply_eq_self h (-t) hx) y
    by_cases hy : y ∈ hardyChartRegion S (centredChart S c)
    · rw [indicator_of_mem hy, piolaTransform, indicator_of_mem (hiff.mpr hy)]
      rfl
    · rw [indicator_of_notMem hy, piolaTransform, indicator_of_notMem fun h' => hy (hiff.mp h'),
        map_zero, map_zero]
  rw [e1, e2, integral_indicator hΩ, integral_indicator hΩ] at hpt
  exact hpt.symm

/-- A continuous function composed with a flow map has the same integral over the ball of the
flow, so the difference integrates to zero over space. -/
private lemma integral_comp_flow_sub (h : LocalFlow c R K K₂ v φ) {Ψ : Phys → ℂ}
    (hΨ : Continuous Ψ) (t : ℝ) : ∫ x, (Ψ (φ t x) - Ψ x) = 0 := by
  have hzero : ∀ x, x ∉ closedBall c R → Ψ (φ t x) - Ψ x = 0 := fun x hx => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    rw [flow_apply_eq_self h t hx.le, sub_self]
  have h0 := (h.isFlow.measurePreserving h.isField h.traceFree t).setIntegral_preimage_emb
    (h.isFlow.measurableEmbedding h.isField t) Ψ (closedBall c R)
  rw [Ground.Transport.preimage_closedBall h le_rfl t] at h0
  have hi1 : IntegrableOn (fun x => Ψ (φ t x)) (closedBall c R) :=
    (hΨ.comp (h.isFlow.continuous h.isField t)).continuousOn.integrableOn_compact
      (isCompact_closedBall c R)
  have hi2 : IntegrableOn Ψ (closedBall c R) :=
    hΨ.continuousOn.integrableOn_compact (isCompact_closedBall c R)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_sub hi1 hi2, h0,
    sub_self]

/-- **The divergence of the correction field.** It is supported in the fundamental region, so the
integral can be restricted to the region. -/
private lemma correction_part {η : Phys → ℝ} (hη : GreenSmear a η)
    (h : LocalFlow c R K K₂ v φ) {S : Lattice} (hfit : ChartFits S (R + a)) {Ψ : Phys → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (z : Fin n → Phys) :
    ∫ x in hardyChartRegion S (centredChart S c),
        fderiv ℝ Ψ x (smearCorrection η v φ t z x) =
      ∑ i, ((∫ x, η (x - φ t (z i)) • Ψ x) - ∫ x, η (x - z i) • Ψ (φ t x)) := by
  rw [← smearCorrection_divergence hη h hΨ t z]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hxa : R + a ≤ ‖x - c‖ := by
    by_contra hlt
    rw [not_le] at hlt
    exact hx (closedBall_subset_chartRegion hfit c
      (mem_closedBall_iff_norm.mpr (by linarith [norm_nonneg (x - c)])))
  rw [smearCorrection_eq_zero hη h t z hxa, map_zero]

end Flow

/-! ## The weak divergence of the trial field -/

section Divergence

variable {n : ℕ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R a : ℝ}
  {η : NeutralSmear} {S : Lattice} {G : Cell → ℝ}

/-- **The part of the divergence with compact support.** For a `C¹` function `Ψ` the difference `Ψ
∘ φ_t - Ψ` is `C¹` with support in the ball of the flow and has integral zero, so Gauss' law gives
its pairing with the electric field as a sum over the electrons. -/
private lemma flow_defect_part (hη : GreenSmear a η.profile) (hG : IsPeriodicGreen S G)
    (h : LocalFlow c R K K₂ v φ) (hR : 0 ≤ R) (hfit : ChartFits S (R + a)) {Ψ : Phys → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (q : Fin n → Cell × Fin 2) :
    ∫ x in hardyChartRegion S (centredChart S c),
        fderiv ℝ (fun x => Ψ (φ t x) - Ψ x) x
          (S.lift (neutralField S G η (electronCharges q)) x) =
      ((4 * Real.pi : ℝ) : ℂ) *
        ∑ i, ((∫ x, η.profile (x - chartPoint S c (q i).1) • Ψ (φ t x)) -
          ∫ x, η.profile (x - chartPoint S c (q i).1) • Ψ x) := by
  have ha := hη.radius_pos
  have hfitR : ChartFits S R := chartFits_mono hfit (by linarith)
  have hΨφ : ContDiff ℝ 1 fun x => Ψ (φ t x) := hΨ.comp (h.isFlow.contDiff_one h.isField t)
  obtain ⟨g, hgdef⟩ : ∃ g : Phys → ℂ, g = fun x => Ψ (φ t x) - Ψ x := ⟨_, rfl⟩
  have hgx : ∀ x, g x = Ψ (φ t x) - Ψ x := fun x => by rw [hgdef]
  rw [← hgdef]
  have hgC : ContDiff ℝ 1 g := by
    rw [hgdef]
    exact hΨφ.sub hΨ
  have hg0 : ∀ x, R ≤ ‖x - c‖ → g x = 0 := fun x hx => by
    rw [hgx, flow_apply_eq_self h t hx, sub_self]
  have hsupp : Function.support g ⊆ closedBall c R := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    by_contra hlt
    exact hx (hg0 x (not_le.mp hlt).le)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R) hsupp
  have htsupp : tsupport g ⊆ closedBall c R := closure_minimal hsupp isClosed_closedBall
  have hdg0 : ∀ x, x ∉ hardyChartRegion S (centredChart S c) →
      fderiv ℝ g x (S.lift (neutralField S G η (electronCharges q)) x) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ g) := fun hmem =>
      hx (closedBall_subset_chartRegion hfitR c
        (closedBall_subset_closedBall (by linarith) (htsupp (tsupport_fderiv_subset ℝ hmem))))
    rw [image_eq_zero_of_notMem_tsupport hx']
    rfl
  have hgint : ∫ x, g x = 0 := by
    rw [hgdef]
    exact integral_comp_flow_sub h hΨ.continuous t
  have hpt : ∀ x, g x * ((S.lift (smearedCharge S η (electronCharges q)) x : ℝ) : ℂ) =
      -∑ i, η.profile (x - chartPoint S c (q i).1) • g x := by
    intro x
    by_cases hx : ‖x - c‖ ≤ R
    · have hP : ∀ i, periodizedSmear S η.profile (reducePosition S x - (q i).1) =
          η.profile (x - chartPoint S c (q i).1) := fun i => by
        have h1 := periodizedSmear_sub_eq hη hR hfit hx
          (chartPoint_mem_chartRegion S c (q i).1)
        rwa [reducePosition_chartPoint] at h1
      change g x * ((smearedCharge S η (electronCharges q) (reducePosition S x) : ℝ) : ℂ) = _
      rw [smearedCharge_electronCharges]
      simp_rw [hP]
      push_cast
      rw [mul_neg, Finset.mul_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [Complex.real_smul, mul_comm]
    · rw [hg0 x (not_le.mp hx).le]
      simp
  have hi : ∀ i, ∫ x, η.profile (x - chartPoint S c (q i).1) • g x =
      (∫ x, η.profile (x - chartPoint S c (q i).1) • Ψ (φ t x)) -
        ∫ x, η.profile (x - chartPoint S c (q i).1) • Ψ x := by
    intro i
    rw [← integral_sub (integrable_smear_translate_smul hη _ hΨφ.continuous)
      (integrable_smear_translate_smul hη _ hΨ.continuous)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change η.profile (x - chartPoint S c (q i).1) • g x = _
    rw [hgx, smul_sub]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdg0,
    integral_fderiv_lift_neutralField S hG η _ hgC hgc, hgint, mul_zero, add_zero]
  simp_rw [hpt]
  rw [integral_neg, integral_finsetSum _ fun i _ => integrable_smear_translate_smul hη _ hgC.continuous]
  simp_rw [hi]
  rw [mul_neg, neg_neg]

/-- **The divergence of the transported field.** Tested against a nonconstant character on the
fundamental region, the transported field gives `4π` times the integrals of the character composed
with the flow against the densities of the electrons. -/
private lemma piola_part (hη : GreenSmear a η.profile) (hG : IsPeriodicGreen S G)
    (h : LocalFlow c R K K₂ v φ) (hR : 0 ≤ R) (hfit : ChartFits S (R + a)) (t : ℝ)
    (q : Fin n → Cell × Fin 2) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    ∫ x in hardyChartRegion S (centredChart S c),
        fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x
          (piolaTransform φ t (S.lift (neutralField S G η (electronCharges q))) x) =
      ((4 * Real.pi : ℝ) : ℂ) * ∑ i, ∫ x, η.profile (x - chartPoint S c (q i).1) •
        S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) (φ t x) := by
  have ha := hη.radius_pos
  have hfitR : ChartFits S R := chartFits_mono hfit (by linarith)
  have hΨ : ContDiff ℝ 1 (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) :=
    (Uniqueness.contDiff_lift_mFourier S (-m)).of_le (by norm_num)
  have hE := continuous_lift_neutralField S hG η (electronCharges q)
  have hΨφ : ContDiff ℝ 1 fun x => S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) (φ t x) :=
    hΨ.comp (h.isFlow.contDiff_one h.isField t)
  have hsplit : ∀ x, fderiv ℝ (fun x => S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) (φ t x)) x
      (S.lift (neutralField S G η (electronCharges q)) x) =
      fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x
        (S.lift (neutralField S G η (electronCharges q)) x) +
      fderiv ℝ (fun x => S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) (φ t x) -
        S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x) x
        (S.lift (neutralField S G η (electronCharges q)) x) := by
    intro x
    rw [fderiv_fun_sub (hΨφ.differentiable_one x) (hΨ.differentiable_one x)]
    simp
  have hmemLp : MemLp (neutralField S G η (electronCharges q)) 2 (cellMeasure S) :=
    (neutralField_continuous S hG η _).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hint : Integrable (smearedCharge S η (electronCharges q)) (cellMeasure S) :=
    (continuous_of_isSmoothCell (smearedCharge_smooth S η _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hB4 := (weakDivergence_iff_chart S (centredChart S c) _ _ hmemLp).mp
    (neutralField_weakDivergence S G hG η (electronCharges q)) m hm
  rw [piola_test_region h hfitR hΨ t]
  simp_rw [hsplit]
  rw [integral_add (integrableOn_chartRegion S _ ((hΨ.continuous_fderiv one_ne_zero).clm_apply hE))
    (integrableOn_chartRegion S _
      (((hΨφ.sub hΨ).continuous_fderiv one_ne_zero).clm_apply hE)),
    flow_defect_part hη hG h hR hfit hΨ t q, hB4,
    chart_charge_bumps hη hfit (by linarith) c (UnitAddTorus.mFourier (-m)).continuous
      (fun i => chartPoint S c (q i).1) q (fun i => (reducePosition_chartPoint S c (q i).1).symm),
    Finset.sum_sub_distrib]
  ring

/-- **The trial field is admissible:** it is square integrable on the torus, and its weak
divergence is `4π` times the smeared charge of the moved configuration. -/
theorem trialField_admissible (hη : GreenSmear a η.profile) (hG : IsPeriodicGreen S G)
    (h : LocalFlow c R K K₂ v φ) (hR : 0 ≤ R) (hfit : ChartFits S (R + a)) (t : ℝ)
    (q : Fin n → Cell × Fin 2) :
    MemLp (trialField S G η c v φ t q) 2 (cellMeasure S) ∧
      WeakDivergence S (trialField S G η c v φ t q)
        (smearedCharge S η (electronCharges (configPush S c (φ t) q))) := by
  have ha := hη.radius_pos
  have hmem := trialField_memLp hη hG h t q
  refine ⟨hmem, ?_⟩
  have hρ : Integrable (smearedCharge S η (electronCharges (configPush S c (φ t) q)))
      (cellMeasure S) :=
    (continuous_of_isSmoothCell (smearedCharge_smooth S η _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [weakDivergence_iff_chart S (centredChart S c) _ _ hmem]
  intro m hm
  have hΨ : ContDiff ℝ 1 (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) :=
    (Uniqueness.contDiff_lift_mFourier S (-m)).of_le (by norm_num)
  have hdΨ := hΨ.continuous_fderiv one_ne_zero
  have hE := continuous_lift_neutralField S hG η (electronCharges q)
  have hlift : ∫ x in hardyChartRegion S (centredChart S c),
      fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x
        (S.lift (trialField S G η c v φ t q) x) =
      ∫ x in hardyChartRegion S (centredChart S c),
        (fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x
            (piolaTransform φ t (S.lift (neutralField S G η (electronCharges q))) x) +
          ((4 * Real.pi : ℝ) : ℂ) * fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x
            (smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1) x)) :=
    setIntegral_congr_fun (measurableSet_chartRegion S c) fun x hx => by
      rw [lift_trialField S G η c v φ t q hx, trialFieldChart, map_add, map_smul,
        Complex.real_smul]
  rw [hlift, integral_add
      (integrableOn_chartRegion S _
        (hdΨ.clm_apply (piolaTransform_continuous h.isField h.isFlow t hE)))
      ((integrableOn_chartRegion S _
        (hdΨ.clm_apply (smearCorrection_continuous hη h t _))).const_mul _),
    integral_const_mul, piola_part hη hG h hR hfit t q hm, correction_part hη h hfit hΨ t,
    chart_charge_bumps hη hfit (by linarith) c (UnitAddTorus.mFourier (-m)).continuous
      (fun i => φ t (chartPoint S c (q i).1)) (configPush S c (φ t) q) (fun i => rfl),
    Finset.sum_sub_distrib]
  ring

end Divergence

end Transport

end ThermalCrystals.Ground
