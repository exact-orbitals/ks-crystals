import ThermalCrystals.Ground.TwoHoleTailYShiftMasked
import ThermalCrystals.Ground.TwoHoleTailYShiftHardy
import ThermalCrystals.Ground.GenericConormalPhysicalQuotient
import ThermalCrystals.Ground.GenericConormalTransverseForm

/-!
# The shifted row

For a bounded operator `S` on the energy domain (the cut-off y-shift `graphShift`) with a reverse
`S'` (the reverse cut-off shift), the original row of the shifted column `x ↦ S (u x)`, tested at
`a`, is the row of `u` tested at `S' a` plus the difference of the two form integrals:

* `tagFormRow_shift`: generic; only the kinetic adjoint relation `⟪E a, E (S w)⟫ = ⟪E (S' a), E w⟫`
  is used (the Coulomb part of the row moves exactly).
* `transverseForm_shift`: generic; if the y-gradient pairing moves exactly and the drift pairing
  moves up to a commutator `c`, then the transverse form `½ Σ ⟪∂_i ·, ∂_i ·⟫ + ζ ⟪·, e·∇ ·⟫ − κ ⟪·, ·⟫`
  moves up to `ζ c`.
* `transverseForm_graphShift`: the physical transverse chart; for a test vanishing off a set on
  which the shift cutoff is flat, the commutator is `Σ_i ⟪[τ̃_{-h}, e_i] (kinetic a), ∂_i w⟫`.
* `drift_source_bound`: that commutator is at most `4 Cη |h| √3 (Σ‖∂_j a‖²)^{1/2} (Σ‖∂_i w‖²)^{1/2}`
  (item 1).

The full form is `F₀ + T` with `T` the transverse form, so the form-integral difference splits into
the `F₀` difference (the spectator form; on the physical chart `∫_{Y₀} referenceChartPair`, bounded by
item 3, `GroundCell.referenceChartPair_cutShift`) and `ζ` times the drift commutator.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section generic
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] in
/-- **The row of a shifted column.** If `S'` is the kinetic adjoint of `S`, the original row of
`x ↦ S (u x)` tested at `a` is the row of `u` tested at `S' a` plus the difference of the two
form integrals. -/
theorem tagFormRow_shift (E : F →L[ℂ] H) (Z : ℝ) (Fm : Phys → F →L⋆[ℂ] F →L[ℂ] ℂ) (u : Phys → F)
    (φ : Phys → ℝ) (S S' : F →L[ℂ] F) (a : F) (hk : ∀ w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ) :
    tagFormRow E Z Fm (fun x => S (u x)) φ a =
      tagFormRow E Z Fm u φ (S' a) +
        ((∫ x : Phys, φ x • Fm x a (S (u x))) - ∫ x : Phys, φ x • Fm x (S' a) (u x)) := by
  unfold tagFormRow
  have e : (∫ x : Phys, tagCoulombTest Z φ x • ⟪E a, E (S (u x))⟫_ℂ) =
      ∫ x : Phys, tagCoulombTest Z φ x • ⟪E (S' a), E (u x)⟫_ℂ :=
    integral_congr_ae (.of_forall fun x => by simp only [hk])
  rw [e]
  ring

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- **The transverse form under a shift.** If the kinetic and y-gradient pairings move `S` to `S'`
exactly and the drift pairing moves it up to `c`, the transverse form moves it up to `ζ c`. -/
theorem transverseForm_shift {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (E : Q →L[ℂ] H) (dy : Fin 3 → Q →L[ℂ] H) (dr : Q →L[ℂ] H) (ζ κ : ℝ) (S S' : Q →L[ℂ] Q)
    (a w : Q) (c : ℂ)
    (hk : ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ)
    (hd : ∀ i, ⟪dy i a, dy i (S w)⟫_ℂ = ⟪dy i (S' a), dy i w⟫_ℂ)
    (hr : ⟪E a, dr (S w)⟫_ℂ = ⟪E (S' a), dr w⟫_ℂ + c) :
    angularTransverseForm E dy dr ζ κ a (S w) = angularTransverseForm E dy dr ζ κ (S' a) w + ζ * c := by
  simp only [angularTransverseForm, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hd i, hk, hr]
  ring

/-- Three pairings, each with a left factor of norm at most `M`. -/
theorem norm_sum_inner_le {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (c d : Fin 3 → B) {M : ℝ} (hc : ∀ i, ‖c i‖ ≤ M) :
    ‖∑ i, ⟪c i, d i⟫_ℂ‖ ≤ M * Real.sqrt 3 * Real.sqrt (∑ i, ‖d i‖^2) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hc 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖⟪c i, d i⟫_ℂ‖ ≤ ∑ i, M * ‖d i‖ :=
        Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _))
    _ = M * ∑ i, ‖d i‖ := by rw [Finset.mul_sum]
    _ ≤ M * (Real.sqrt 3 * Real.sqrt (∑ i, ‖d i‖^2)) := by
        gcongr
        have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1:ℝ)) (fun i => ‖d i‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at cs
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg (d i)), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast cs)
    _ = _ := by ring

end generic

namespace TransverseDomain

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "volY" => (volume : Measure Phys)

/-- From `‖c‖² ≤ 16 C² |h|² Σ`, the norm bound `‖c‖ ≤ 4 C |h| √Σ`. -/
theorem norm_le_of_sq_le {B : Type*} [NormedAddCommGroup B] {c : B} {Cη t s : ℝ} (hC : 0 ≤ Cη)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (sq : ‖c‖^2 ≤ 16*Cη^2*t^2 * s) : ‖c‖ ≤ 4 * Cη * t * Real.sqrt s := by
  have r : 16*Cη^2*t^2 * s = (4 * Cη * t * Real.sqrt s)^2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs]; ring
  rw [r] at sq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp sq

section graph

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y∉Y, η y=0) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))
  (off' : ∀ y∉Y, η (y-h)=0)

/-- The drift commutator of a test with a column, summed over the three directions. -/
def driftCommutator (a w : graph (embed E mY)) : ℂ :=
  ∑ i, inner ℂ (cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
      radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a)))
    ((supportedChart E inj mY).dy i w)

omit [CompleteSpace Q] in
/-- **The transverse form under the cut-off y-shift.** For a test that vanishes off a set on which
the shift cutoff is flat, the physical transverse form (velocity `radialVelocity 0`) moves the shift
from the column to the test up to `ζ` times the drift commutator. The graph's inner product is the
canonical one, `instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph`, passed explicitly. -/
theorem transverseForm_graphShift (ζ κ : ℝ) (S : Set Phys) (flat : ∀ y ∈ S, fderiv ℝ η y = 0)
    (a w : graph (embed E mY))
    (ha : ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).kinetic a : Lp K 2 volY) y = 0)
    (hda : ∀ i, ∀ᵐ y ∂volY, y ∉ S → ((supportedChart E inj mY).dy i a : Lp K 2 volY) y = 0) :
    @angularTransverseForm (graph (embed E mY)) (Lp K 2 volY) _
        (instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)) _ _ 3 (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ a
        (graphShift E mY η sη cη off h w) =
      @angularTransverseForm (graph (embed E mY)) (Lp K 2 volY) _
        (instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)) _ _ 3 (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
        ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ
        (graphShift E mY _ sη' cη' off' (-h) a) w +
      ζ * driftCommutator E inj mY η h sη' cη' a w := by
  let ip := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (embed E mY)
  have hk := kinetic_inner_graphShift E inj mY η sη cη off h sη' cη' off' a w
  have hd := fun i => dy_inner_graphShift_of_vanish E inj mY η sη cη off h sη' cη' off' S flat i a w ha (hda i)
  have hr := drift_inner_graphShift_of_vanish E inj mY η sη cη off h sη' cη' off' S flat a w ha
  exact @transverseForm_shift (Lp K 2 volY) _ _ (graph (embed E mY)) _ ip
    (supportedChart E inj mY).kinetic (supportedChart E inj mY).dy
    ((radialVelocity 0).comp (ContinuousLinearMap.pi (supportedChart E inj mY).dy)) ζ κ
    (graphShift E mY η sη cη off h) (graphShift E mY _ sη' cη' off' (-h)) a w
    (driftCommutator E inj mY η h sη' cη' a w) hk hd hr

variable [TopologicalSpace.SeparableSpace K]

omit [CompleteSpace Q] in
/-- **The drift source bound (item 1 applied).** With `|η| ≤ Cη`,
`|Σ_i ⟪[τ̃_{-h}, e_i] (kinetic a), ∂_i w⟫| ≤ 4 Cη |h| √3 (Σ_j ‖∂_j a‖²)^{1/2} (Σ_i ‖∂_i w‖²)^{1/2}`. -/
theorem drift_source_bound {Cη : ℝ} (hη : ∀ y, |η y| ≤ Cη) (a w : graph (embed E mY)) :
    ‖driftCommutator E inj mY η h sη' cη' a w‖ ≤
      4 * Cη * ‖h‖ * Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j a‖^2) * Real.sqrt 3 *
        Real.sqrt (∑ i, ‖(supportedChart E inj mY).dy i w‖^2) := by
  have comm (i : Fin 3) : ‖cutShift _ (cutMul _ sη' cη') (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
      radialObs i (cutShift _ (cutMul _ sη' cη') (-h) ((supportedChart E inj mY).kinetic a))‖ ≤
        4 * Cη * ‖h‖ * Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j a‖^2) :=
    norm_le_of_sq_le ((abs_nonneg _).trans (hη 0)) (norm_nonneg h)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm_drift_commutator_graph E inj mY i η h hη (cutMul _ sη' cη') a)
  exact norm_sum_inner_le _ _ comm

end graph

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine
