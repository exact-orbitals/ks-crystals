import ThermalCrystals.Ground.TwoHoleTailPhysicalReverseSupport
import ThermalCrystals.Ground.TwoHoleTailPhysicalTestCrop

/-! The literal iterated quotient agrees on the squared test with
the cropped spectator coefficient plus one constant mixed drift form.
The row subtracts this entire source. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

section split

variable {F : Type*} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]

/-- Use the unnegated coefficient here. The minus sign is in the row. -/
def physicalMixedForm (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (c d ζ : ℝ) (T R : F →L[ℂ] F) :
    F →L⋆[ℂ] F →L[ℂ] ℂ :=
  (ζ : ℂ) • yQuotientForm (fun _ => B) (c*d) T R 0

theorem physicalMixedForm_apply (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (c d ζ : ℝ) (T R : F →L[ℂ] F)
    (a w : F) :
    physicalMixedForm B c d ζ T R a w = ζ • ((c*d) • (B a (T w) - B (R a) w)) := by
  simp only [physicalMixedForm, smul_apply, yQuotientForm_apply, Complex.coe_smul]

theorem physical_double_agree_at {U : Set Phys} (ho : IsOpen U) (Glit Gi : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (c d ζ : ℝ) (T R P : F →L[ℂ] F)
    (a : F) (fixed : P a = a)
    (direct : ∀ x w, Glit.val x a w =
      (Gi.addConstant ho (((c:ℂ)*ζ) • B)).val x a w)
    (reverse : ∀ x w, Glit.val x (R a) w =
      (Gi.addConstant ho (((c:ℂ)*ζ) • B)).val x (R a) w) :
    let Ghat := physicalTestCrop P (yQuotientChartForm ho Gi d T R)
    ∀ x w, (yQuotientChartForm ho Glit d T R).val x a w =
      (Ghat.addConstant ho (physicalMixedForm B c d ζ T R)).val x a w := by
  intro Ghat x w
  have left := yQuotientForm_apply Glit.val d T R x a w
  have right : Ghat.val x a w = (d:ℂ) • (Gi.val x a (T w) - Gi.val x (R a) w) := by
    change yQuotientForm Gi.val d T R x (P a) w = _
    rw [fixed, yQuotientForm_apply]
  change yQuotientForm Glit.val d T R x a w = (Ghat.val x + physicalMixedForm B c d ζ T R) a w
  rw [left, direct, reverse]
  change (d:ℂ) • ((Gi.val x + ((c:ℂ)*ζ) • B) a (T w) -
    (Gi.val x + ((c:ℂ)*ζ) • B) (R a) w) = _
  simp only [add_apply, smul_apply, right, physicalMixedForm_apply, Complex.real_smul,
    Complex.ofReal_mul, smul_eq_mul]
  ring

end split

namespace TransverseDomain

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "μ" => (volume : Measure Phys)

/-- Keep the form and the crop in the chart's own Hilbert structure. -/
abbrev PhysicalOrderedAgreement {F A H : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F A (Lp H 2 μ) 3) (J : G.Mask) (ζ κ c d : ℝ)
    (S S' T R : F →L[ℂ] F) (B : F →L⋆[ℂ] F →L[ℂ] ℂ)
    {U : Set Phys} (ho : IsOpen U) : Prop :=
    let D := angularTransverseForm G.kinetic G.dy
      ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ κ
    ∀ (F₀ : ConormalChartForm F U) (P : F →L[ℂ] F), (∀ f, P (J.full f) = J.full f) →
    let Glit := yQuotientChartForm ho (F₀.addConstant ho D) c S S'
    let Gi := yQuotientChartForm ho F₀ c S S'
    let Ghat := physicalTestCrop P (yQuotientChartForm ho Gi d T R)
    ∀ f x w, (yQuotientChartForm ho Glit d T R).val x (J.full (J.full f)) w =
      (Ghat.addConstant ho (physicalMixedForm B c d ζ T R)).val x (J.full (J.full f)) w

private theorem ordered_of_support {F A H : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F A (Lp H 2 μ) 3) (J : G.Mask) (ζ κ c d : ℝ)
    (S S' T R : F →L[ℂ] F) (B : F →L⋆[ℂ] F →L[ℂ] ℂ)
    {U : Set Phys} (ho : IsOpen U)
    (V : Set Phys)
    (support : ∀ u : Lp H 2 μ, ∀ᵐ y ∂μ, y ∉ V → J.value u y = 0)
    (back : ∀ f : F,
      (∀ᵐ z ∂μ, z ∉ V → G.kinetic (R (J.full (J.full f))) z = 0) ∧
        ∀ i, ∀ᵐ z ∂μ, z ∉ V → G.dy i (R (J.full (J.full f))) z = 0)
    (agree : ∀ (F₀ : ConormalChartForm F U) (a : F),
      (∀ᵐ y ∂μ, y ∉ V → G.kinetic a y = 0) →
      (∀ i, ∀ᵐ y ∂μ, y ∉ V → G.dy i a y = 0) →
      let D := angularTransverseForm G.kinetic G.dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ κ
      let Glit := yQuotientChartForm ho (F₀.addConstant ho D) c S S'
      let Gi := (yQuotientChartForm ho F₀ c S S').addConstant ho (((c:ℂ)*ζ) • B)
      ∀ x w, Glit.val x a w = Gi.val x a w) :
    PhysicalOrderedAgreement G J ζ κ c d S S' T R B ho := by
  unfold PhysicalOrderedAgreement
  intro D F₀ P fixed Glit Gi Ghat f
  have dir := mask_twice_vanish_of G J V support f
  have rev := back f
  exact physical_double_agree_at (ipF := ipF) ho Glit Gi B c d ζ T R P
    (J.full (J.full f)) (fixed (J.full f))
    (agree F₀ ((J.full.comp J.full) f) dir.1 dir.2)
    (agree F₀ (R (J.full (J.full f))) rev.1 rev.2)

/-- Use the first form identity at a and R a. Only the spectator
coefficient is cropped. The mixed drift still sees the actual shifts. -/
theorem physical_double_form_agree
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h k : Phys)
    (oh : ∀ y ∉ Y, η (y-h) = 0) (ok : ∀ y ∉ Y, η (y-k) = 0)
    (ζ κ c d : ℝ) (J : (supportedChart E inj mY).Mask)
    {A V : Set Phys} (hv : ∀ u, ∀ᵐ y ∂μ, y ∉ A → J.value u y = 0)
    (op : IsOpen V) (flat : EqOn η (fun _ => 1) V) (sub : A ⊆ V) (shift : ∀ y ∈ A, y+k ∈ V)
    {U : Set Phys} (ho : IsOpen U) :
    let G := supportedChart E inj mY
    let S := graphShift E mY η sm cp off h
    let S' := graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    PhysicalOrderedAgreement
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      G J ζ κ c d S S' T R B ho := by
  intro G S S' T R B
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY)
  have support (u : Lp K 2 μ) : ∀ᵐ y ∂μ, y ∉ V → J.value u y = 0 := by
    filter_upwards [hv u] with y hy outside
    exact hy (fun inside => outside (sub inside))
  exact ordered_of_support (ipF := ip) G J ζ κ c d S S' T R B ho V support
    (physical_reverse_test_support (Q := Q) (K := K) E inj mY η sm cp k ok J
      (S := A) (V := V) shift hv)
    (physical_yQuotient_agree E inj mY η sm cp off h (contDiff_shift sm h)
      (hasCompactSupport_shift cp h) oh ζ κ c V
      (fun _ hy => fderiv_eq_zero_of_eqOn_open op flat hy) ho)

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
