import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedEnergy

/-! Keep the unused outer equation on the selected column before either
displacement is chosen. Both pad constructions take these same rows. -/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- Restrict the tested rungs without changing the cropped root or any of
its attained sections. The unused equation is transported by the root identity. -/
theorem physical_selected_rows {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol j₀ m₀ N top : ℕ} {ε r Z ζ C E : ℝ} (act : Phys → Q → Q → ℂ)
    (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 μ)
    (family : PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u E)
    (unused : (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) u))
    (room : top ≤ 2*(N + conormalDepth j₀ m₀)+4) :
    ∃ (Cr : ConormalChartColumns G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      Cr.column [] = (List.range Ncol).foldl (fun v i => (outer i).crop v) u ∧
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (Cr.column [])) ∧
      (outer Ncol).Row (Cr.column []) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalOutputRungs G J χ Cr.column j₀ m₀ N ε δ E := by
  obtain ⟨Cr, s, crop, data, wide⟩ := family
  refine ⟨Cr, s, crop, fun j hj => data j (hj.trans room), ?_, wide⟩
  exact (congrArg (fun v => (outer Ncol).Row v) crop).mpr unused

end ThermalCrystals.Ground.ColumnEngine
