import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientBounds
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming

/-!
# The plain y-quotient bound of a physical graph column

`yQuot_weakTo` takes the plain bound `∫ ‖yQuot j h (W x)‖² ≤ M` on the unmasked column, uniformly
in the step, and `pays_of_plain_bound` turns the same bound into the assembly's root cap. For a
column `u ∈ L²_x(graph)` of the physical transverse chart the kinetic column `W = kinetic ∘ u` has
the slice weak y-derivative `G = dy_j ∘ u` (the graph membership, `chart_weak`), so
`slice_diffQuot_le` (DifferenceQuotientBound) gives

  `∫ ‖yQuot j h (W x)‖² ≤ ∫ ‖dy_j (u x)‖² ≤ ‖u‖²`  for every `h ≠ 0`

(`physical_plain_quotient_bound`, `physical_plain_quotient_le_mass`). No mask or cutoff enters.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section slices

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "H" => Lp K 2 μ

private theorem axisWeak_compLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V : F →L[ℂ] H) (D : Fin 3 → F →L[ℂ] H)
    (hw : ∀ f, HasHilbertWeakGradient (fun y => V f y) (fun i y => D i f y))
    (u : Lp F 2 μ) (j : Fin 3) :
    HasSliceAxisDerivative j (V.compLp u) ((D j).compLp u) := by
  unfold HasSliceAxisDerivative
  filter_upwards [V.coeFn_compLp u, (D j).coeFn_compLp u] with x hV hD φ hφ hc
  rw [hV, hD]
  have key := hw (u x) φ hφ hc (EuclideanSpace.single j 1)
  have axis (y : Phys) : (∑ i, (EuclideanSpace.single j (1 : ℝ)) i • D i (u x) y) =
      D j (u x) y := by
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [PiLp.single_apply, hij])
      (by simp)]
    simp [PiLp.single_apply]
  beta_reduce at key
  simpa only [axis] using key


private theorem derivative_mass_compLp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (D : F →L[ℂ] H)
    (pointwise : ∀ f, ‖D f‖ ^ 2 ≤ ‖f‖ ^ 2) (u : Lp F 2 μ) :
    ∫ x, ‖D.compLp u x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have md := Lp.memLp (D.compLp u)
  have mu := Lp.memLp u
  have id := (memLp_two_iff_integrable_sq_norm md.aestronglyMeasurable).1 md
  have iu := (memLp_two_iff_integrable_sq_norm mu.aestronglyMeasurable).1 mu
  calc
    _ ≤ ∫ x, ‖u x‖ ^ 2 := by
      refine integral_mono_ae id iu ?_
      filter_upwards [D.coeFn_compLp u] with x hx
      simpa only [hx] using pointwise (u x)
    _ = _ := DifferenceQuotientLimit.integral_norm_sq u

end slices

section graph_chart


variable {Q : Type*} {K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (L : Q →L[ℂ] Lp K 2 μ) (injL : Function.Injective L)

private theorem axisWeak_chart (u : Lp (graph L) 2 μ) (j : Fin 3) :
    HasSliceAxisDerivative j (((chart L injL).kinetic).compLp u)
      (((chart L injL).dy j).compLp u) :=
  axisWeak_compLp (F := graph L) (chart L injL).kinetic (chart L injL).dy
    (chart_weak L injL) u j

private theorem chart_dy_sq_le (j : Fin 3) (f : graph L) :
    ‖(chart L injL).dy j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [chart_norming L injL f]
  have hj : ‖(chart L injL).dy j f‖ ^ 2 ≤ ∑ i, ‖(chart L injL).dy i f‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖(chart L injL).dy i f‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact hj.trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem chart_derivative_mass (u : Lp (graph L) 2 μ) (j : Fin 3) :
    ∫ x, ‖((chart L injL).dy j).compLp u x‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  derivative_mass_compLp (F := graph L) ((chart L injL).dy j) (chart_dy_sq_le L injL j) u

end graph_chart

section supported_chart


variable {Q : Type*} {K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "Wg" => (graph (embed E mY))
local notation "Gc" => (supportedChart E inj mY)

local instance supportedGraphNormedAdd :
    NormedAddCommGroup (graph (embed E mY)) :=
  Submodule.normedAddCommGroup (graph (embed E mY))


/-- The native graph kinetic column has the graph's derivative as its slice derivative. -/
theorem kinetic_column_weak (u : Lp Wg 2 μ) (j : Fin 3) :
    HasSliceAxisDerivative j ((Gc).kinetic.compLp u) (((Gc).dy j).compLp u) :=
  axisWeak_chart (embed E mY) (embed_injective E inj mY) u j

/-- The derivative column has mass at most the graph mass of the column. -/
theorem derivative_column_le_mass (u : Lp Wg 2 μ) (j : Fin 3) :
    ∫ x, ‖((Gc).dy j).compLp u x‖ ^ 2 ≤
      ‖u‖ ^ 2 :=
  chart_derivative_mass (embed E mY) (embed_injective E inj mY) u j

variable [TopologicalSpace.SeparableSpace K]

/-- Every plain y-difference quotient of a physical graph column is paid by
the matching physical y derivative, uniformly in the step. -/
theorem physical_plain_quotient_bound (u : Lp Wg 2 μ) (j : Fin 3) (h : ℝ) (hh : h ≠ 0) :
    ∫ x, ‖yQuot j h (((Gc).kinetic.compLp u) x)‖ ^ 2 ≤
      ∫ x, ‖((Gc).dy j).compLp u x‖ ^ 2 :=
  yQuot_mass_le_of_axis _ _ (kinetic_column_weak E inj mY u j) h hh

/-- The plain quotient mass is bounded by the original graph-column mass. -/
theorem physical_plain_quotient_le_mass (u : Lp Wg 2 μ) (j : Fin 3) (h : ℝ) (hh : h ≠ 0) :
    ∫ x, ‖yQuot j h (((Gc).kinetic.compLp u) x)‖ ^ 2 ≤
      ‖u‖ ^ 2 :=
  (physical_plain_quotient_bound E inj mY u j h hh).trans (derivative_column_le_mass E inj mY u j)

end supported_chart

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
