import ThermalCrystals.Ground.ColdSeedColumn
import ThermalCrystals.Ground.ColdCountObservation
import ThermalCrystals.Ground.LiftSliceTransport

/-! # The factored observation on padded seed columns -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : Q →L[ℝ] H} {A J : H →L[ℝ] H}
local notation "Word" => List (Fin 3)

/-- Read the factored observation on padded words before choosing X states. -/
theorem SeedReads.paddedBox {n : ℕ} {α : Cutoff n} {β : Cutoff 3} {f : Space n × Phys → H}
    {s : YSeed I (topZeroBox α β f)} {U : Word → Space n × Phys → H}
    (read : SeedReads I A J α β (f := f) s U)
    (T : H →L[ℝ] H) (O : Column 3 H →L[ℝ] Column 3 H)
    (factor : ∀ u, O u = T.compLpL 2 volume (A.compLpL 2 volume u))
    (ξ : Cutoff n) (padY : Cutoff 3) (Ω : Set Phys) (ho : IsOpen Ω)
    (flatX : ∀ x ∈ tsupport (⇑ξ), α x = 1) (flatY : ∀ y ∈ Ω, β y = 1)
    (sub : tsupport (⇑padY) ⊆ Ω)
    {v : Word} (hv : v.length ≤ 2) (mem : MemLp (U v) 2 volume) :
    O.compLpL 2 volume (seedColumn I J ξ padY s v) =
      m1_box ξ padY (fun z => T (U v z)) := by
  exact observeBoxOfFactor (A.compLpL 2 (volume : Measure Phys)) T O factor mem
    (read ξ padY Ω ho flatX flatY sub v hv)

end ThermalCrystals.Ground.ColdGain
