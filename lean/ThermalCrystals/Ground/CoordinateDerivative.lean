module

public import ThermalCrystals.Ground.LiftWeightedIMS
public import ThermalCrystals.Ground.LiftDifferenceSobolev
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Coordinate derivatives of square-integrable columns

A column `f ∈ L²(ℝⁿ; H)` has the derivative `g ∈ L²(ℝⁿ; H)` along a coordinate when its
difference quotients converge to `g` in `L²`. Iterated derivatives are indexed by finite
multisets of coordinates, so the order of differentiation plays no role. The main result,
`tendsto_differenceProduct`, says that a product of difference quotients with one common step
converges to the iterated derivative as soon as all the intermediate derivatives exist.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The difference quotient along the `i`-th coordinate, as a bounded operator. -/
def coordinateDifference (i : Fin n) (h : ℝ) : Column n H →L[ℝ] Column n H :=
  h⁻¹ • ((translate (h • EuclideanSpace.single i (1:ℝ))).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ _)

theorem coordinateDifference_apply (i : Fin n) (h : ℝ) (f : Column n H) :
    coordinateDifference i h f = difference (EuclideanSpace.single i (1:ℝ)) h f := rfl

theorem coordinateDifference_comm (i j : Fin n) (h k : ℝ) (f : Column n H) :
    coordinateDifference i h (coordinateDifference j k f) =
      coordinateDifference j k (coordinateDifference i h f) := by
  simp only [coordinateDifference_apply, difference, map_smul, map_sub, translate_add,
    add_comm (h • _) (k • _), smul_sub, smul_comm h⁻¹ k⁻¹]
  abel

/-- `g` is the derivative of `f` along the `i`-th coordinate: the `L²` limit of the difference
quotients. -/
def HasCoordinateDerivative (i : Fin n) (f g : Column n H) : Prop :=
  Tendsto (fun h => coordinateDifference i h f) (𝓝[≠] 0) (𝓝 g)

namespace HasCoordinateDerivative

variable {i : Fin n} {f g f' g' : Column n H}

theorem unique (hf : HasCoordinateDerivative i f g) (hf' : HasCoordinateDerivative i f g') :
    g = g' := tendsto_nhds_unique hf hf'

theorem of_weakGradient {d : Fin n → Column n H}
    (weak : HasHilbertWeakGradientN f (fun j => d j)) (i : Fin n) :
    HasCoordinateDerivative i f (d i) := difference_tendsto f d weak i

theorem add (hf : HasCoordinateDerivative i f g) (hf' : HasCoordinateDerivative i f' g') :
    HasCoordinateDerivative i (f + f') (g + g') := by
  simpa only [HasCoordinateDerivative, map_add] using Tendsto.add hf hf'

theorem sub (hf : HasCoordinateDerivative i f g) (hf' : HasCoordinateDerivative i f' g') :
    HasCoordinateDerivative i (f - f') (g - g') := by
  simpa only [HasCoordinateDerivative, map_sub] using Tendsto.sub hf hf'

/-- A bounded operator that commutes with the translations preserves derivatives. -/
theorem map (L : Column n H →L[ℝ] Column n V)
    (comm : ∀ h f, L (coordinateDifference i h f) = coordinateDifference i h (L f))
    (hf : HasCoordinateDerivative i f g) : HasCoordinateDerivative i (L f) (L g) := by
  simpa only [HasCoordinateDerivative, Function.comp_def, comm] using
    (L.continuous.tendsto g).comp hf

/-- A bounded operator on the values preserves derivatives. -/
theorem fibre (K : H →L[ℝ] V) (hf : HasCoordinateDerivative i f g) :
    HasCoordinateDerivative i (K.compLpL 2 volume f) (K.compLpL 2 volume g) :=
  hf.map (K.compLpL 2 volume) fun _ _ => difference_fiber K _ _ _

/-- Difference quotients of a differentiable column are differentiable. -/
theorem difference (hf : HasCoordinateDerivative i f g) (j : Fin n) (h : ℝ) :
    HasCoordinateDerivative i (coordinateDifference j h f) (coordinateDifference j h g) :=
  hf.map _ fun k u => coordinateDifference_comm j i h k u

/-- The orbit of a differentiable column under translations is differentiable. -/
private theorem hasDerivAt_translate (hf : HasCoordinateDerivative i f g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translate (s • EuclideanSpace.single i (1:ℝ)) f)
      (translate (t • EuclideanSpace.single i (1:ℝ)) g) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have lim :=
    ((translate (H := H) (t • EuclideanSpace.single i (1:ℝ))).continuous.tendsto g).comp hf
  refine lim.congr fun h => ?_
  simp only [Function.comp_apply, coordinateDifference_apply, LiftRegularity.difference, map_smul,
    map_sub, translate_add, add_smul]

/-- A difference quotient is bounded by the derivative, for every step. -/
theorem norm_difference_le (hf : HasCoordinateDerivative i f g) (h : ℝ) :
    ‖coordinateDifference i h f‖ ≤ ‖g‖ := by
  by_cases hz : h = 0
  · simp [hz, coordinateDifference_apply, LiftRegularity.difference]
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := ‖g‖)
    (s := univ) (x := 0) (y := h)
    (fun t _ => (hf.hasDerivAt_translate t).hasDerivWithinAt)
    (fun t _ => ((translate _).norm_map g).le) convex_univ (mem_univ _) (mem_univ _)
  rw [coordinateDifference_apply, LiftRegularity.difference, norm_smul, norm_inv]
  refine (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).2 ?_
  simpa only [zero_smul, translate_zero, sub_zero, mul_comm] using bound

end HasCoordinateDerivative

/-! ## Products of difference quotients -/

/-- The product of the difference quotients along the letters of `a`, all with the step `h`. -/
def differenceProduct (a : List (Fin n)) (h : ℝ) : Column n H →L[ℝ] Column n H :=
  (a.map fun i => coordinateDifference i h).prod

@[simp] theorem differenceProduct_nil (h : ℝ) (f : Column n H) :
    differenceProduct [] h f = f := rfl

theorem differenceProduct_cons (i : Fin n) (a : List (Fin n)) (h : ℝ) (f : Column n H) :
    differenceProduct (i :: a) h f = coordinateDifference i h (differenceProduct a h f) := rfl

theorem differenceProduct_difference (a : List (Fin n)) (i : Fin n) (h k : ℝ) (f : Column n H) :
    differenceProduct a h (coordinateDifference i k f) =
      coordinateDifference i k (differenceProduct a h f) := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rw [differenceProduct_cons, ih, coordinateDifference_comm, differenceProduct_cons]

theorem differenceProduct_perm {a b : List (Fin n)} (p : a.Perm b) (h : ℝ) (f : Column n H) :
    differenceProduct a h f = differenceProduct b h f := by
  induction p with
  | nil => rfl
  | cons i _ ih => rw [differenceProduct_cons, differenceProduct_cons, ih]
  | swap i j a =>
    simp only [differenceProduct_cons]
    exact coordinateDifference_comm _ _ _ _ _
  | trans _ _ h₁ h₂ => rw [h₁, h₂]

theorem differenceProduct_fibre (K : H →L[ℝ] V) (a : List (Fin n)) (h : ℝ) (f : Column n H) :
    K.compLpL 2 volume (differenceProduct a h f) =
      differenceProduct a h (K.compLpL 2 volume f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [differenceProduct_cons, differenceProduct_cons, ← ih]
    exact difference_fiber K _ _ _

/-- `J` lists the iterated derivatives of `f` for all the sub-multisets of `a`. -/
structure HasDerivativesBelow (a : Multiset (Fin n)) (f : Column n H)
    (J : Multiset (Fin n) → Column n H) : Prop where
  zero : J 0 = f
  step : ∀ (i : Fin n) (b : Multiset (Fin n)), i ::ₘ b ≤ a →
    HasCoordinateDerivative i (J b) (J (i ::ₘ b))

namespace HasDerivativesBelow

variable {a b : Multiset (Fin n)} {f f' : Column n H} {J J' : Multiset (Fin n) → Column n H}

theorem mono (h : HasDerivativesBelow a f J) (le : b ≤ a) : HasDerivativesBelow b f J :=
  ⟨h.zero, fun i c hc => h.step i c (hc.trans le)⟩

theorem sub (h : HasDerivativesBelow a f J) (h' : HasDerivativesBelow a f' J') :
    HasDerivativesBelow a (f - f') (fun b => J b - J' b) :=
  ⟨by rw [h.zero, h'.zero], fun i c hc => (h.step i c hc).sub (h'.step i c hc)⟩

theorem difference (h : HasDerivativesBelow a f J) (i : Fin n) (k : ℝ) :
    HasDerivativesBelow a (coordinateDifference i k f) (fun b => coordinateDifference i k (J b)) :=
  ⟨by rw [h.zero], fun j c hc => (h.step j c hc).difference i k⟩

/-- The first derivative of a differentiable family. -/
theorem tail {i : Fin n} (h : HasDerivativesBelow (i ::ₘ a) f J) :
    HasDerivativesBelow a (J {i}) (fun b => J (i ::ₘ b)) := by
  refine ⟨rfl, fun j c hc => ?_⟩
  have := h.step j (i ::ₘ c) (by rw [Multiset.cons_swap]; exact Multiset.cons_le_cons i hc)
  rwa [Multiset.cons_swap] at this

/-- Products of difference quotients are bounded by the iterated derivative. -/
theorem norm_differenceProduct_le (a : List (Fin n)) {f : Column n H}
    {J : Multiset (Fin n) → Column n H} (h : HasDerivativesBelow (a : Multiset (Fin n)) f J)
    (k : ℝ) :
    ‖differenceProduct a k f‖ ≤ ‖J a‖ := by
  induction a generalizing f J with
  | nil => rw [differenceProduct_nil, ← h.zero]; rfl
  | cons i a ih =>
    rw [← Multiset.cons_coe] at h ⊢
    rw [differenceProduct_cons, ← differenceProduct_difference]
    refine (ih ((h.mono (Multiset.le_cons_self _ _)).difference i k)).trans ?_
    exact (h.step i a le_rfl).norm_difference_le k

/-- Products of difference quotients with a common step converge to the iterated derivative. -/
theorem tendsto_differenceProduct (a : List (Fin n)) {f : Column n H}
    {J : Multiset (Fin n) → Column n H} (h : HasDerivativesBelow (a : Multiset (Fin n)) f J) :
    Tendsto (fun k => differenceProduct a k f) (𝓝[≠] 0) (𝓝 (J a)) := by
  induction a generalizing f J with
  | nil =>
    simp only [differenceProduct_nil]
    rw [show J (([] : List (Fin n)) : Multiset (Fin n)) = f from h.zero]
    exact tendsto_const_nhds
  | cons i a ih =>
    rw [← Multiset.cons_coe] at h ⊢
    have main := ih h.tail
    have small : Tendsto (fun k => differenceProduct a k (coordinateDifference i k f - J {i}))
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => ‖coordinateDifference i k (J a) - J (i ::ₘ a)‖)
        (fun k => ?_) ?_
      · exact norm_differenceProduct_le a
          (((h.mono (Multiset.le_cons_self _ _)).difference i k).sub h.tail) k
      · exact tendsto_iff_norm_sub_tendsto_zero.mp (h.step i a le_rfl)
    have total := small.add main
    rw [zero_add] at total
    refine total.congr fun k => ?_
    rw [map_sub, sub_add_cancel, differenceProduct_difference, differenceProduct_cons]

end HasDerivativesBelow

end ThermalCrystals.Ground.LiftRegularity
