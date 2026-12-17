import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleAgreement
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs

/-! All three agreements at one literal radial gate. The same crop
is used for the mixed coefficient and its jet and mask estimates. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

abbrev PhysicalRungForms {F A K : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F A (Lp K 2 μ) 3) (J : G.Mask) (ζ κ c d : ℝ)
    (S S' T R : F →L[ℂ] F) (B B' : F →L⋆[ℂ] F →L[ℂ] ℂ)
    {U : Set Phys} (ho : IsOpen U) : Prop :=
    let D := angularTransverseForm G.kinetic G.dy
      ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ κ
    ∀ (F₀ : ConormalChartForm F U) (P : F →L[ℂ] F), (∀ f, P (J.full f) = J.full f) →
    let Fm := F₀.addConstant ho D
    let Hi := yQuotientChartForm ho Fm c S S'
    let Hj := yQuotientChartForm ho Fm d T R
    let Gi := yQuotientChartForm ho F₀ c S S'
    let Gj := yQuotientChartForm ho F₀ d T R
    let Ghat := physicalTestCrop P (yQuotientChartForm ho Gi d T R)
    (∀ f x w, Hi.val x (J.full (J.full f)) w =
      (Gi.addConstant ho (((c:ℂ)*ζ) • B)).val x (J.full (J.full f)) w) ∧
    (∀ f x w, Hj.val x (J.full (J.full f)) w =
      (Gj.addConstant ho (((d:ℂ)*ζ) • B')).val x (J.full (J.full f)) w) ∧
    ∀ f x w, (yQuotientChartForm ho Hi d T R).val x (J.full (J.full f)) w =
      (Ghat.addConstant ho (physicalMixedForm B c d ζ T R)).val x (J.full (J.full f)) w

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {b : ℝ} (mY : MeasurableSet (ball (0:Phys) b))

theorem physical_rung_forms {h₀ : ℝ} (hh₀ : 0 < h₀) (step : h₀ ≤ b/32)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j : ℕ) (hj : j ≤ top)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖k‖ < h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (ζ κ c d : ℝ) (J : (supportedChart E inj mY).Mask) (W : K →L[ℂ] K)
    (read : ∀ u, ∀ᵐ y ∂μ, J.value u y = rootRadialCut h₀ j y • W (u y))
    {U : Set Phys} (ho : IsOpen U) :
    let S := graphShift E mY η sm cp off h
    let S' := graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let B' := driftForm E inj mY η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    PhysicalRungForms
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      (supportedChart E inj mY) J ζ κ c d S S' T R B B' ho := by
  intro S S' T R B B'
  let A := closedBall (0:Phys) (b/4)
  have van (u : Lp K 2 μ) : ∀ᵐ y ∂μ, y ∉ A → J.value u y = 0 := by
    filter_upwards [read u] with y hy out
    have no : y ∉ tsupport (rootRadialCut h₀ j) :=
      fun mem => out (physical_radial_root_support hh₀ room j hj mem)
    rw [hy, image_eq_zero_of_notMem_tsupport no, zero_smul]
  have sub : A ⊆ ball (0:Phys) (b/2) := closedBall_subset_ball (by linarith : b/4 < b/2)
  have shift (y : Phys) (hy : y ∈ A) : y+k ∈ ball (0:Phys) (b/2) :=
    mem_ball_zero_iff.mpr ((norm_add_le y k).trans_lt (by linarith [mem_closedBall_zero_iff.mp hy]))
  unfold PhysicalRungForms
  intro D F₀ P fixed Fm Hi Hj Gi Gj Ghat
  refine ⟨?_, ?_, ?_⟩
  · exact physical_yQuotient_agree_twice E inj mY η sm cp off h (contDiff_shift sm h)
      (hasCompactSupport_shift cp h) oh ζ κ c J A van isOpen_ball flat sub ho F₀
  · exact physical_yQuotient_agree_twice E inj mY η sm cp off k (contDiff_shift sm k)
      (hasCompactSupport_shift cp k) ok ζ κ d J A van isOpen_ball flat sub ho F₀
  · exact physical_double_form_agree E inj mY η sm cp off h k oh ok ζ κ c d J van
      isOpen_ball flat sub shift ho F₀ P fixed

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
