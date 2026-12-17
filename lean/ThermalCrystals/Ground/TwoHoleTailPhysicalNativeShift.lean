import ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep

/-! Identify one finite cut on the physical carrier before assembling a pair. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private shiftColumns from ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- The same shift acts on any input family, including its x-gradients. -/
theorem physical_native_shift_columns {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C D b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) (Ncol : ℕ) (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (h : Phys) (c : ℝ) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let ip := physicalGraphIP E (mYb b)
    let Col := PhysicalChartColumns (ipF := ip) G.kinetic Ncol
    (fun U : Col =>
      shiftColumns (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (A := ↥(supported Q.Carrier (mYb b)))
        (H := Lp (ColumnSpace' (Λ.supercell l hl) n) 2 (volume : Measure Phys))
        G U c (graphShift E (mYb b) η sm cp off h)
        (cutShift (B := ColumnSpace' (Λ.supercell l hl) n) _ (cutMul η sm cp) h)
        (graphShift_kinetic E (mYb b) η sm cp off h inj)) =
      (fun U : Col => physicalCutQuotient E inj (mYb b) η sm cp off h U c) := by
  intro E inj G ip Col
  rfl

end ThermalCrystals.Ground.GroundCell
