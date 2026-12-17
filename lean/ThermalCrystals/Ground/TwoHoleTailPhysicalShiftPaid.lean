import ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient
import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidRung
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralDrift

/-! The translated adjoint and the single corrected term on each rung. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ConormalInteriorStep

open private shift_chart_separable from ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient

local notation "μ" => (volume : Measure Phys)

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section chart

variable {F A H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Use the same root column for the forward row and the adjoint test. -/
abbrev physicalShiftRoot (G : AngularChartDomain F A H 3) {N : ℕ}
    (Cr : ConormalChartColumns G.kinetic N) : Lp F 2 μ :=
  Cr.column []

/-- Take the difference of the original chart form before adding the drift. -/
abbrev physicalShiftForm (G : AngularChartDomain F A H 3) (s : ConormalInteriorStep G)
    (c : ℝ) (S T : F →L[ℂ] F) : ConormalChartForm F s.U :=
  yQuotientChartForm s.openU s.F₀ c S T

end chart

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "Gₛ" => (supportedChart E inj mY)
local notation "ipₛ" => (physicalGraphIP E mY)

variable (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h : Phys)
    (sm' : ContDiff ℝ ∞ (fun y => η (y-h))) (cp' : HasCompactSupport (fun y => η (y-h)))
    (off' : ∀ y ∉ Y, η (y-h) = 0)

theorem physical_shift_paid_rung {N : ℕ} (Cr : PhysicalChartColumns (ipF := ipₛ) (Gₛ).kinetic N)
    (s : ConormalInteriorStep Gₛ) (J J₂ wide : (Gₛ).Mask) (v : J.Velocity)
    (hv : v.row = radialVelocity 0) {U : Set Phys} {ψ : ℝ → ℝ} {Z ζ C : ℝ}
    {act : Phys → supported Q mY → supported Q mY → ℂ}
    (data : s.PhysicalReadout J U ψ Z ζ C act)
    (row : s.Row (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (A := ↥(supported Q mY)) (H := Lp K 2 μ) Gₛ Cr))
    (reverse : PhysicalReverseTest (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (A := ↥(supported Q mY)) (K := K) (G := Gₛ) s
      (physicalShiftRoot (F := ↥(graph (embed E mY))) (ipF := ipₛ)
        (A := ↥(supported Q mY)) (H := Lp K 2 μ) Gₛ Cr)
      (graphShift E mY _ sm' cp' off' (-h)))
    {T V : Set Phys} (van : ∀ u, ∀ᵐ y ∂μ, y ∉ T → J.value u y = 0)
    (op : IsOpen V) (flat : EqOn η (fun _ => 1) V) (inside : T ⊆ V)
    {c ζmax Cη A : ℝ}
    (paid : PhysicalDriftPayment E inj mY η h sm' cp' J J₂ wide c ζ ζmax Cη A)
    (hn : 0 ≤ physicalDriftCost ζmax Cη A)
    (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (compact : HasCompactSupport (fun x : Phys => χ ‖x‖)) {radius : ℝ}
    (vanish : ∀ r > radius, χ r = 0) (sub : closedBall (0:Phys) radius ⊆ U) :
    PhysicalPaidRung (F := ↥(graph (embed E mY))) (ipF := ipₛ)
      (Q := ↥(supported Q mY)) (K := K) (G := Gₛ) s Cr
      (physicalCutQuotient E inj mY η sm cp off h Cr c)
      J v (physicalShiftForm (F := ↥(graph (embed E mY))) (ipF := ipₛ)
        (A := ↥(supported Q mY)) (H := Lp K 2 μ) Gₛ s c (graphShift E mY η sm cp off h)
        (graphShift E mY _ sm' cp' off' (-h))) J₂.full wide χ Z ζ (C+ζ^2/2)
      (physicalDriftCost ζmax Cη A) := by
  let F := ↥(graph (embed E mY))
  let B := ↥(supported Q mY)
  letI ip : InnerProductSpace ℂ F := ipₛ
  letI : TopologicalSpace.SeparableSpace F :=
    shift_chart_separable (F := F) (ipF := ip) (A := B) (H := Lp K 2 μ) Gₛ
  have same := physical_yQuotient_agree_twice E inj mY η sm cp off h sm' cp' off'
    ζ (C+ζ^2/2) c J T van op flat inside s.openU s.F₀
  have build := physical_paid_rung (F := F) (ipF := ip) (Q := B) (K := K) (G := Gₛ) s Cr c
    (graphShift E mY η sm cp off h) (graphShift E mY _ sm' cp' off' (-h))
    (cutShift (B := K) _ (cutMul η sm cp) h) (graphShift_kinetic E mY η sm cp off h inj)
    (kinetic_inner_graphShift E inj mY η sm cp off h sm' cp' off') J v hv data
  have rows := build row reverse
  have result := rows
    (physicalShiftForm (F := F) (ipF := ip) (A := B) (H := Lp K 2 μ) Gₛ s c
      (graphShift E mY η sm cp off h) (graphShift E mY _ sm' cp' off' (-h)))
    (((c:ℂ)*ζ) • driftForm E inj mY η h sm' cp') same
    J₂.full wide paid hn χ smooth compact vanish sub
  exact result

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
