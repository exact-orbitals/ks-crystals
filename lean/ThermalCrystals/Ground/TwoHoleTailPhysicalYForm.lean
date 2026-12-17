import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSplit
import ThermalCrystals.Ground.TwoHoleTailYWordEquation

/-!
# The masked-equivalent physical y-form

The literal y-quotient form `yQuotientChartForm ho (F₀.addConstant ho T) c S S'` of the physical
root carries the transverse constant `T` on both sides of the shift. Away from tests on which the
shift cutoff is flat, `T (a, S w) - T (S' a, w)` keeps the cutoff Leibniz terms of the shift, which
are `O(1)` per unit test, so the form is not uniform in the step after the factor `c`.

At a test `a` on which the cutoff is flat, `transverseForm_graphShift` gives
`T (a, S w) = T (S' a, w) + ζ * driftCommutator a w`. So at such a test the literal form agrees
with the masked-equivalent form

  `Gy' = (yQuotientChartForm ho F₀ c S S').addConstant ho ((c * ζ) • driftForm)`,

where `driftForm a w = driftCommutator a w` (`driftForm_apply`). `yQuotient_addConstant_agree`
is the abstract algebra; `physical_yQuotient_agree` is the physical instance.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

section generic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Agreement of the literal y-form with the masked-equivalent one at a test.** If the constant
form `T` moves the shift from the column to the test `a` up to `ζ • D`, the y-quotient form of
`F₀ + T` agrees at `a` with the y-quotient form of `F₀` plus the constant `(c ζ) • D`. -/
theorem yQuotient_addConstant_agree {U : Set Phys} (ho : IsOpen U) (F₀ : ConormalChartForm F U)
    (T D : F →L⋆[ℂ] F →L[ℂ] ℂ) (c ζ : ℝ) (S S' : F →L[ℂ] F) (a : F) (d : F → ℂ)
    (dD : ∀ w, D a w = d w) (move : ∀ w, T a (S w) = T (S' a) w + (ζ : ℂ) * d w) :
    ∀ y w, (yQuotientChartForm ho (F₀.addConstant ho T) c S S').val y a w =
      ((yQuotientChartForm ho F₀ c S S').addConstant ho (((c : ℂ) * ζ) • D)).val y a w := by
  intro y w
  have e1 : (yQuotientChartForm ho (F₀.addConstant ho T) c S S').val y a w =
      (c : ℂ) • ((F₀.val y + T) a (S w) - (F₀.val y + T) (S' a) w) :=
    yQuotientForm_apply _ c S S' y a w
  have e2 : ((yQuotientChartForm ho F₀ c S S').addConstant ho (((c : ℂ) * ζ) • D)).val y a w =
      (c : ℂ) • (F₀.val y a (S w) - F₀.val y (S' a) w) + ((c : ℂ) * ζ) * D a w := by
    show (yQuotientForm F₀.val c S S' y + ((c : ℂ) * ζ) • D) a w = _
    simp only [add_apply, yQuotientForm_apply, smul_apply,
      smul_eq_mul]
  rw [e1, e2]
  simp only [add_apply, move, dD, smul_eq_mul]
  ring

end generic

namespace TransverseDomain

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "volY" => (volume : Measure Phys)

section form

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y∉Y, η y=0) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))
  (off' : ∀ y∉Y, η (y-h)=0)

/-- The drift commutator as a constant sesquilinear form on the graph. -/
def driftForm : graph (embed E mY) →L⋆[ℂ] graph (embed E mY) →L[ℂ] ℂ :=
  ∑ i, (innerSL ℂ).bilinearComp
    ((driftComm _ (cutMul _ sη' cη') (-h) i).comp (supportedChart E inj mY).kinetic)
    ((supportedChart E inj mY).dy i)

omit [CompleteSpace Q] in
/-- The drift form evaluated: the sum of the drift commutator pairings (the right side of
`driftCommutator_eq`). Stated without `driftCommutator`, so no rewrite under it is needed. -/
theorem driftForm_apply_sum (a w : graph (embed E mY)) :
    driftForm E inj mY η h sη' cη' a w =
      ∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i ((supportedChart E inj mY).kinetic a))
        ((supportedChart E inj mY).dy i w) := by
  simp only [driftForm, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

omit [CompleteSpace Q] in
theorem driftForm_apply (a w : graph (embed E mY)) :
    driftForm E inj mY η h sη' cη' a w = driftCommutator E inj mY η h sη' cη' a w :=
  (driftForm_apply_sum E inj mY η h sη' cη' a w).trans (driftCommutator_eq E inj mY η h sη' cη' a w).symm

omit [CompleteSpace Q] in
/-- **The physical agreement.** At a test whose kinetic coordinate and transverse derivatives
vanish off a set on which the shift cutoff is flat, the literal y-quotient form of `F₀ + T`
(physical transverse form, radial velocity) agrees with the masked-equivalent form
`yQuotientChartForm F₀ + (c ζ) • driftForm`. -/
theorem physical_yQuotient_agree (ζ κ c : ℝ) (S : Set Phys) (flat : ∀ y ∈ S, fderiv ℝ η y = 0)
    {U : Set Phys} (ho : IsOpen U) (F₀ : ConormalChartForm (graph (embed E mY)) U)
    (a : graph (embed E mY))
    (ha : ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).kinetic a : Lp K 2 volY) y = 0)
    (hda : ∀ i, ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).dy i a : Lp K 2 volY) y = 0) :
    ∀ y w, (yQuotientChartForm ho (F₀.addConstant ho
        (@angularTransverseForm (graph (embed E mY)) (Lp K 2 volY) _
          (instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)) _ _ 3
          (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
          ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ))
        c (graphShift E mY η sη cη off h) (graphShift E mY _ sη' cη' off' (-h))).val y a w =
      ((yQuotientChartForm ho F₀ c (graphShift E mY η sη cη off h)
          (graphShift E mY _ sη' cη' off' (-h))).addConstant ho
        (((c : ℂ) * ζ) • driftForm E inj mY η h sη' cη')).val y a w := by
  have h' := yQuotient_addConstant_agree ho F₀
    (@angularTransverseForm (graph (embed E mY)) (Lp K 2 volY) _
        (instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)) _ _ 3
        (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ)
    (driftForm E inj mY η h sη' cη') c ζ
    (graphShift E mY η sη cη off h) (graphShift E mY _ sη' cη' off' (-h)) a
    (driftCommutator E inj mY η h sη' cη' a)
    (fun w => driftForm_apply E inj mY η h sη' cη' a w)
    (fun w => transverseForm_graphShift E inj mY η sη cη off h sη' cη' off' ζ κ S flat a w ha hda)
  exact h'

omit [CompleteSpace Q] in
/-- **The physical agreement at twice-masked tests.** If the value of the mask `J` vanishes off
`S` and the shift cutoff `η` is constant on an open set containing `S`, the literal and the
masked-equivalent y-forms agree at every test `J (J a)`. -/
theorem physical_yQuotient_agree_twice (ζ κ c : ℝ) (J : (supportedChart E inj mY).Mask) (S : Set Phys)
    (hv : ∀ u : Lp K 2 volY, ∀ᵐ y ∂volY, y ∉ S → (J.value u) y = 0)
    {V : Set Phys} (hV : IsOpen V) {η₀ : ℝ} (hη : EqOn η (fun _ => η₀) V) (hSV : S ⊆ V)
    {U : Set Phys} (ho : IsOpen U) (F₀ : ConormalChartForm (graph (embed E mY)) U)
    (a : graph (embed E mY)) :
    ∀ y w, (yQuotientChartForm ho (F₀.addConstant ho
        (@angularTransverseForm (graph (embed E mY)) (Lp K 2 volY) _
          (instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)) _ _ 3
          (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
          ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ))
        c (graphShift E mY η sη cη off h) (graphShift E mY _ sη' cη' off' (-h))).val y
          ((J.full.comp J.full) a) w =
      ((yQuotientChartForm ho F₀ c (graphShift E mY η sη cη off h)
          (graphShift E mY _ sη' cη' off' (-h))).addConstant ho
        (((c : ℂ) * ζ) • driftForm E inj mY η h sη' cη')).val y ((J.full.comp J.full) a) w := by
  have van := mask_twice_vanish_of (supportedChart E inj mY) J S hv a
  have key := physical_yQuotient_agree E inj mY η sη cη off h sη' cη' off' ζ κ c S
    (fun y hy => fderiv_eq_zero_of_eqOn_open hV hη (hSV hy)) ho F₀ ((J.full.comp J.full) a) van.1 van.2
  exact key

end form

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine
