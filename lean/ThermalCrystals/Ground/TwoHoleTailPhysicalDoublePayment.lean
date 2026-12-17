import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleGraph
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming

/-! The iterated drift at the squared physical test. The three
wider graphs are the first-y limits at this word and angular slot. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- Integrate the transverse estimate on the x column. The norms of the
three wider graphs are squared before summation. -/
theorem physical_double_drift_mass {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : Lp F 2 μ) (U : Fin 3 → Lp F 2 μ) (E₁ : Fin 3 → ℝ)
    (wide : ∀ i, ‖U i‖^2 ≤ E₁ i) {ζ ζmax : ℝ} (pos : 0 ≤ ζ) (cap : ζ ≤ ζmax)
    (φ : Phys → ℂ)
    (point : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 32 * ‖A x‖ * Real.sqrt (∑ i, ‖U i x‖^2)) :
    ‖(-ζ) • ∫ x, φ x‖ ≤ 32 * ζmax * ‖A‖ * Real.sqrt (∑ i, E₁ i) := by
  have sq (v : Lp F 2 μ) : Integrable (fun x => ‖v x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have su : Integrable (fun x => ∑ i, ‖U i x‖^2) μ := integrable_finsetSum _ fun i _ => sq (U i)
  have cost : (∫ x, ∑ i, ‖U i x‖^2) ≤ ∑ i, E₁ i := by
    rw [integral_finsetSum _ (fun i _ => sq (U i))]
    exact Finset.sum_le_sum fun i _ => (DifferenceQuotientLimit.integral_norm_sq (U i)).trans_le (wide i)
  have pair : ‖∫ x, φ x‖ ≤ 32 * Real.sqrt (∫ x, ‖A x‖^2) *
      Real.sqrt (∫ x, ∑ i, ‖U i x‖^2) := by
    refine physical_sqrt_pair (by norm_num) (sq A) su (fun _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    filter_upwards [point] with x hx
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact hx
  rw [DifferenceQuotientLimit.integral_norm_sq, Real.sqrt_sq (norm_nonneg _)] at pair
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg pos]
  refine (mul_le_mul cap pair (norm_nonneg _) (pos.trans cap)).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_comm ζmax]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cost) (by have := pos.trans cap; positivity)

namespace TransverseDomain

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {Y : Set Phys} (mY : MeasurableSet Y)

local notation "G₀" => (supportedChart E inj mY)
local notation "F₀" => (graph (embed E mY))

private theorem moved_on_chart {F V : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (G : AngularChartDomain F V (Lp K 2 μ) 3)
    (weak : ∀ v, HasHilbertWeakGradient (fun y => G.kinetic v y) (fun i y => G.dy i v y))
    (norming : ∀ v, ‖v‖^2 = ‖G.spectator v‖^2 + ∑ i, ‖G.dy i v‖^2)
    (h k : Phys)
    (T W M : K →L[ℂ] K) (self : T.adjoint = T)
    (factor : ∀ v, M (W v) = T v) (unit : ‖M‖ ≤ 1)
    (ρ σ : Phys → ℝ) (a b : ℝ) (nest : |a| ≤ b)
    (hr : ∀ y, |ρ y| ≤ 1) (shift : ∀ y, ρ y ≠ 0 → σ (y+h+k) = 1)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (J : G.Mask) (read : ∀ v, ∀ᵐ y ∂μ, J.value v y = ρ y • T (v y))
    (f w : F) (U : Fin 3 → F)
    (wide : ∀ i, ∀ᵐ z ∂μ, G.kinetic (U i) z = b • (σ z • W (G.dy i w z)))
    (lhs : ℂ)
    (key : (∀ᵐ y ∂μ, G.kinetic (a^2 • J.full (J.full f)) y =
      a^2 • (ρ y • T (ρ y • T (G.kinetic f y)))) →
      lhs = ∫ y, physicalDoubleDriftDensity T ρ a h k c d (G.kinetic f) (fun i => G.dy i w) y) :
    ‖lhs‖ ≤ 32 * ‖a • J.full f‖ * Real.sqrt (∑ i, ‖U i‖^2) := by
  let test := a^2 • J.full (J.full f)
  let A := a • J.full f
  let v := G.kinetic f
  have singly : ∀ᵐ y ∂μ, G.kinetic A y = a • (ρ y • T (v y)) := by
    unfold A
    rw [G.kinetic.map_smul_of_tower, J.kinetic]
    filter_upwards [Lp.coeFn_smul a (J.value v), read v] with y hy hv
    rw [hy, Pi.smul_apply, hv]
  have twice : ∀ᵐ y ∂μ, G.kinetic test y = a^2 • (ρ y • T (ρ y • T (v y))) := by
    unfold test
    rw [G.kinetic.map_smul_of_tower, J.kinetic, J.kinetic]
    filter_upwards [Lp.coeFn_smul (a^2) (J.value (J.value v)), read (J.value v), read v] with y hy h₁ h₂
    rw [hy, Pi.smul_apply, h₁, h₂]
  refine (congrArg (fun z : ℂ => ‖z‖) (key twice)).trans_le ?_
  have paid := physical_double_moved T W M self factor unit ρ σ a b nest h k hr shift c d hs ks
    v (fun i => G.dy i w) (G.kinetic A) (fun i => G.kinetic (U i)) singly wide
    (fun j => G.dy j A) (fun i j => G.dy j (U i))
    (weak A) (fun i => weak (U i))
  have le (g : F) : (∑ j, ‖G.dy j g‖^2) ≤ ‖g‖^2 := by
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (norming g).symm
  have left := Real.sqrt_le_sqrt (le A)
  rw [Real.sqrt_sq (norm_nonneg _)] at left
  exact paid.trans (mul_le_mul (mul_le_mul_of_nonneg_left left (by norm_num))
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => le (U i))) (Real.sqrt_nonneg _) (by positivity))

/-- A single x slice. The wider readout is the kinetic projection of
a weighted first-y graph, not the derivative of a masked root. -/
theorem physical_double_supported_bound
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h k : Phys) (ok : ∀ y ∉ Y, η (y-k) = 0)
    (T W M : K →L[ℂ] K) (self : T.adjoint = T)
    (factor : ∀ v, M (W v) = T v) (unit : ‖M‖ ≤ 1)
    (ρ σ : Phys → ℝ) (a b : ℝ) (nest : |a| ≤ b)
    (hr : ∀ y, |ρ y| ≤ 1) (shift : ∀ y, ρ y ≠ 0 → σ (y+h+k) = 1)
    (flat : ∀ y, ρ y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ η (y+h) = 1 ∧ fderiv ℝ η (y+h) = 0)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (J : (G₀).Mask) (read : ∀ v, ∀ᵐ y ∂μ, J.value v y = ρ y • T (v y))
    (f w : F₀) (U : Fin 3 → F₀)
    (wide : ∀ i, ∀ᵐ z ∂μ, (G₀).kinetic (U i) z = b • (σ z • W ((G₀).dy i w z))) :
    let S := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let test := a^2 • J.full (J.full f)
    ‖(c*d) • (B test (S w) - B (R test) w)‖ ≤
      32 * ‖a • J.full f‖ * Real.sqrt (∑ i, ‖U i‖^2) := by
  intro S R B test
  refine moved_on_chart (F := ↥(graph (embed E mY))) (V := ↥(supported Q mY)) (K := K)
    (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY))
    (supportedChart E inj mY) (kinetic_weak E inj mY)
    (chart_norming (embed E mY) (embed_injective E inj mY))
    h k T W M self factor unit ρ σ a b nest hr shift c d hs ks J read f w U wide _ ?_
  intro twice
  exact physical_double_graph_read E inj mY η sm cp off h k ok T ρ a c d
    ((G₀).kinetic f) test w twice flat

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
