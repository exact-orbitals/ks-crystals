import ThermalCrystals.Ground.TwoHoleTailYShiftRow
import ThermalCrystals.Ground.ColumnHardy

/-!
# The drift commutator on graph vectors (y-Hardy)

`norm_drift_commutator_sq` bounds the commutator of the reverse cut-off shift with one component
of the unit direction `e = y/|y|` by `4 Cη² |h|² ∫ ‖v‖²/|y|²`. For a vector of the y-H¹ graph,
`v = kinetic a` has the weak gradient `(dy_i a)_i` (`chart_weak`), so the Hilbert-valued Hardy
inequality `hardy_hilbert_integral` at the origin bounds the singular integral by
`4 Σ ‖dy_i a‖²`:

* `norm_drift_commutator_graph`: the commutator is at most `16 Cη² |h|² Σ ‖dy_i a‖²`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace K]

section generic

omit [TopologicalSpace.SeparableSpace K] [CompleteSpace K] in
/-- The squared `L²` norms of three vectors, as one integral. -/
theorem integral_sum_sq (d : Fin 3 → Lp K 2 volY) :
    ∫ y, ∑ j, ‖d j y‖^2 = ∑ j, ‖d j‖^2 := by
  rw [integral_finsetSum _ fun j _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)]
  exact Finset.sum_congr rfl fun j _ => (norm_sq_eq_integral _).symm

/-- y-Hardy for an `L²` vector with an `L²` weak gradient. -/
theorem hardy_lp (v : Lp K 2 volY) (d : Fin 3 → Lp K 2 volY)
    (hw : HasHilbertWeakGradient (fun y => v y) (fun j y => d j y)) :
    Integrable (fun y => ‖v y‖^2/‖y‖^2) volY ∧ ∫ y, ‖v y‖^2/‖y‖^2 ≤ 4 * ∑ j, ‖d j‖^2 := by
  have I := hardy_hilbert_integrable (H := K) 0 (Lp.memLp v) (fun j => Lp.memLp (d j)) hw
  have B := hardy_hilbert_integral (H := K) 0 (Lp.memLp v) (fun j => Lp.memLp (d j)) hw
  simp only [sub_zero] at I B
  exact ⟨I, B.trans_eq (by rw [integral_sum_sq d])⟩

/-- The drift commutator for an `L²` vector with an `L²` weak gradient. -/
theorem norm_drift_commutator_lp (i : Fin 3) (η : Phys → ℝ) (h : Phys) {Cη : ℝ}
    (hη : ∀ y, |η y| ≤ Cη) (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY)
    (v : Lp K 2 volY) (d : Fin 3 → Lp K 2 volY)
    (hw : HasHilbertWeakGradient (fun y => v y) (fun j y => d j y)) :
    ‖cutShift _ mη' (-h) (radialObs i v) - radialObs i (cutShift _ mη' (-h) v)‖^2 ≤
      16*Cη^2*‖h‖^2 * ∑ j, ‖d j‖^2 := by
  obtain ⟨I, B⟩ := hardy_lp v d hw
  refine (norm_drift_commutator_sq i η h hη mη' v I).trans ?_
  calc 4*Cη^2*‖h‖^2 * ∫ z, ‖v z‖^2/‖z‖^2 ≤ 4*Cη^2*‖h‖^2 * (4 * ∑ j, ‖d j‖^2) := by gcongr
    _ = _ := by ring

end generic

section hardy

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace K] in
/-- The kinetic coordinate of a graph vector has the y-derivatives as weak gradient. -/
theorem kinetic_weak (a : graph (embed E mY)) :
    HasHilbertWeakGradient (fun y => ((supportedChart E inj mY).kinetic a : Lp K 2 volY) y)
      (fun j y => ((supportedChart E inj mY).dy j a : Lp K 2 volY) y) :=
  chart_weak (embed E mY) (embed_injective E inj mY) a

omit [CompleteSpace Q] in
/-- **Hardy corollary for graph vectors.** The commutator of the reverse cut-off
shift with a component of the unit direction, applied to the kinetic coordinate of a graph
vector, is bounded by its y-derivatives: `‖[τ̃_{-h}, e_i] (kinetic a)‖² ≤ 16 Cη² |h|² Σ ‖dy_j a‖²`. -/
theorem norm_drift_commutator_graph (i : Fin 3) (η : Phys → ℝ) (h : Phys) {Cη : ℝ}
    (hη : ∀ y, |η y| ≤ Cη) (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY) (a : graph (embed E mY)) :
    ‖cutShift _ mη' (-h) (radialObs i ((supportedChart E inj mY).kinetic a)) -
        radialObs i (cutShift _ mη' (-h) ((supportedChart E inj mY).kinetic a))‖^2 ≤
      16*Cη^2*‖h‖^2 * ∑ j, ‖(supportedChart E inj mY).dy j a‖^2 :=
  norm_drift_commutator_lp i η h hη mη' _ (fun j => (supportedChart E inj mY).dy j a) (kinetic_weak E inj mY a)

end hardy

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
