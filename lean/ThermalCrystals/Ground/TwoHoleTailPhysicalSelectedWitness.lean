import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! Extend a paid family on the original physical chart. -/

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine.SelectedPad

local notation "μ" => (volume : Measure Phys)

/-- Transport the unused equation along the selected crop equality. The
pair constructor receives the same column and tower that carry the first
pad. The wide family and first pad pass through unchanged. The
empty column is the physical shift root by definition. -/
theorem attachPair {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
    (outer : ConormalInteriorStep G) {u : Lp F 2 μ}
    {rows pair : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol →
      (ℕ → ConormalInteriorStep G) → Prop}
    {wide first : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol → Prop}
    (unused : outer.Row u)
    (chosen : ∃ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol)
        (s : ℕ → ConormalInteriorStep G),
      Cr.column [] = u ∧ rows Cr s ∧ wide Cr ∧ first Cr)
    (attach : ∀ Cr s, rows Cr s → outer.Row (Cr.column []) → pair Cr s) :
    ∃ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      Cr.column [] = u ∧ rows Cr s ∧ wide Cr ∧ first Cr ∧ pair Cr s := by
  obtain ⟨Cr, s, crop, data, allWide, paid⟩ := chosen
  have origin := (congrArg (fun v => outer.Row v) crop).mpr unused
  exact ⟨Cr, s, crop, data, allWide, paid, attach Cr s data origin⟩

end ThermalCrystals.Ground.ColumnEngine.SelectedPad
