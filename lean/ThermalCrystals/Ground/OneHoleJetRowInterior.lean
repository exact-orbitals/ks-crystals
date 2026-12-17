import ThermalCrystals.Ground.OneHoleJetRowHolds
import ThermalCrystals.Ground.OneHoleJetTop

/-! # Restricting chart forms

A chart form of order `k` on an open set restricts to any smaller set and any lower order
(`restrictOrder`, `lowerOrder`). The realization carrier of a norming form realization in a
separable space is separable (`NormingFormRealization.separableSpace_carrier`).
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

namespace ColumnEngine.AngularChartDomain.Mask.ChartForm

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask} {U : Set Phys} {σ C₁ C₂ : ℝ}

/-- Restrict a chart form to a smaller set and a lower order (`ChartForm.restrict` keeps the order). -/
def restrictOrder (A : J.ChartForm U k m σ C₁ C₂) {O : Set Phys} (hO : O ⊆ U) {j : ℕ} (hj : j ≤ k) :
    J.ChartForm O j m σ C₁ C₂ where
  frozen := A.frozen
  spec := A.spec
  pair := A.pair
  spec_smooth f h := ((A.spec_smooth f h).of_le (by exact_mod_cast hj)).mono hO
  pair_smooth f h := ((A.pair_smooth f h).of_le (by exact_mod_cast hj)).mono hO
  spec_bound i hi x hx f h := A.spec_bound i (hi.trans hj) x (hO hx) f h
  pair_bound i hi x hx f h := A.pair_bound i (hi.trans hj) x (hO hx) f h
  multiply x hx f h := A.multiply x (hO hx) f h
  derivative := A.derivative
  ims x hx f := A.ims x (hO hx) f
  coercive x hx f := A.coercive x (hO hx) f

omit [CompleteSpace F] [CompleteSpace Q] in
@[simp] theorem restrictOrder_full (A : J.ChartForm U k m σ C₁ C₂) {O : Set Phys} (hO : O ⊆ U) {j : ℕ}
    (hj : j ≤ k) (x : Phys) : (A.restrictOrder hO hj).full x = A.full x := rfl

omit [CompleteSpace F] [CompleteSpace Q] in
@[simp] theorem restrictOrder_derivative (A : J.ChartForm U k m σ C₁ C₂) {O : Set Phys} (hO : O ⊆ U)
    {j : ℕ} (hj : j ≤ k) : (A.restrictOrder hO hj).derivative = A.derivative := rfl

end ColumnEngine.AngularChartDomain.Mask.ChartForm

namespace OneTagPhysicalRow

open ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {G : AngularChartDomain Q Q H 0} {k : ℕ} {ρ Z κ σ C₁ C₂ : ℝ} {u : Lp Q 2 μ}

variable (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
  (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
  {r b R : ℝ} (hr : 0 ≤ r) (hrb : r < b) (hbR : b < R) (hRρ : R < ρ)
  (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
  (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
  (outside : ∀ s > r, χ s = 0) (diff : ∀ s > 0, DifferentiableAt ℝ χ s)

end OneTagPhysicalRow

/-- The carrier of a norming form realization in a separable space is separable. -/
instance NormingFormRealization.separableSpace_carrier {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] {domain : Set K}
    {pair : K → K → ℂ} (Q : NormingFormRealization K domain pair) :
    TopologicalSpace.SeparableSpace Q.Carrier :=
  OneHoleJetTop.separableSpace_of_injective Q.evaluation Q.evaluation_injective'

end ThermalCrystals.Ground
