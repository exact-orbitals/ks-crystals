import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailYQuotientColumns
import ThermalCrystals.Ground.TwoHoleTailYShift

/-! A single supported forward quotient for every rung of the chart. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section chart

variable {F A H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem shift_chart_separable (G : AngularChartDomain F A H 3) :
    TopologicalSpace.SeparableSpace F :=
  separable_of_embedding G.kinetic (G.embed_inj.comp G.spec_inj)

private def shiftColumns (G : AngularChartDomain F A H 3) {N : ℕ}
    (Cr : ConormalChartColumns G.kinetic N) (c : ℝ) (S : F →L[ℂ] F) (T : H →L[ℂ] H)
    (same : ∀ f, G.kinetic (S f) = T (G.kinetic f)) :
    ConormalChartColumns G.kinetic N := by
  letI : TopologicalSpace.SeparableSpace F := shift_chart_separable G
  exact Cr.quotient c S T same

/-- Take the difference in the same L² space as the input column. -/
abbrev physicalCutDifference (S : F →L[ℂ] F) (u : Lp F 2 μ) (c : ℝ) : Lp F 2 μ :=
  c • (S.compLp u - u)

end chart

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "Gₛ" => (supportedChart E inj mY)
local notation "ipₛ" => (physicalGraphIP E mY)

/-- This family has no rung index. Its graph shift and the kinetic
shift used on the x-gradients are the same for every tested rung. -/
def physicalCutQuotient
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h : Phys)
    {N : ℕ} (Cr : PhysicalChartColumns (ipF := ipₛ) (Gₛ).kinetic N) (c : ℝ) :
    PhysicalChartColumns (ipF := ipₛ) (Gₛ).kinetic N :=
  shiftColumns (F := ↥(graph (embed E mY))) (ipF := ipₛ) (A := ↥(supported Q mY))
    (H := Lp K 2 μ) Gₛ Cr c (graphShift E mY η sm cp off h)
    (cutShift (B := K) _ (cutMul η sm cp) h) (graphShift_kinetic E mY η sm cp off h inj)

variable (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h : Phys)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
