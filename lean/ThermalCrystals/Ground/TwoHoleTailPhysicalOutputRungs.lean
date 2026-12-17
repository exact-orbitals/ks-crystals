import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot

/-! The same x assembly pays both the statement gate and the wider
source gates. Taking the whole interval before selecting a column
keeps the sections on one family, with one bound. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section rungs

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

def PhysicalOutputRungs (G : AngularChartDomain F Q H n)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (col : List ConormalGenerator → Lp F 2 μ) (j₀ m₀ N : ℕ) (ε δ E : ℝ) : Prop :=
  ∀ j ≤ 2*N + 3, ∀ (w : List ConormalGenerator) (st : ConormalStage),
    w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
    PhysicalRootSection G (J j) (χ j) (col w) st.lemK (st.lemA ε) δ E

theorem PhysicalOutputRungs.wider {G : AngularChartDomain F Q H n}
    {J : ℕ → G.Mask} {χ : ℕ → ℝ → ℝ} {col : List ConormalGenerator → Lp F 2 μ}
    {j₀ m₀ N : ℕ} {ε δ E : ℝ}
    (paid : PhysicalOutputRungs G J χ col j₀ m₀ N ε δ E) :
    PhysicalWiderRoot G J χ col j₀ m₀ N ε δ E :=
  fun j hj => paid (j+1) (by omega)

end rungs

/-- No payment at a fictitious predecessor of zero is needed.
The input root masses are still exactly those at the source gates. -/
theorem physical_output_root_rungs (n j₀ m₀ N K₂ : ℕ)
    {ε Zmax ζmax κmax σmax C₁ C₂ Rb B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax) (hσmax : 0 ≤ σmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hK₂ : m₀ + 2 + j₀ ≤ K₂)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hRb : 0 ≤ Rb) :
    ∃ Kx ≥ (0 : ℝ),
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (G : AngularChartDomain F Q H n) {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : XPadDataOrders G Cr K₂ (2*(N + conormalDepth j₀ m₀)+4)
        Zmax ζmax κmax σmax C₁ C₂ Rb B c) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ Mx ≥ (0 : ℝ),
      (∀ j ≤ 2*(N + conormalDepth j₀ m₀)+3,
        Pays (fun r => P.χ (j+1) r * angularWeight 0 δ r) (P.J (j+1)).value
          (angularTail 0 (G.kinetic.compLp (Cr.column []))) Mx) →
      PhysicalOutputRungs G P.J P.χ Cr.column j₀ m₀ N ε δ
        (padBound Kx Mx (conormalDepth j₀ m₀)) := by
  obtain ⟨Kx, hKx, root⟩ := xword_pad_assembly_orders n j₀ m₀ (N + conormalDepth j₀ m₀) K₂
    hε he hZmax hζmax hκmax hσmax hc₁ hc₂ hK₂ hB hc hRb
  refine ⟨Kx, hKx, ?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ G Ncol Cr hN P δ hδ hδ1 Mx hMx cap j hj w st hw hst
  have had : (ConormalIndex.mk w [] st).admissible j₀ m₀ := ⟨hw, by simp, hst⟩
  have hr := ConormalIndex.rank_lt_depth had
  have result := root G Cr hN P hδ hδ1 Mx hMx cap w st j hw hst (by omega)
  exact physical_root_section_of_inf G (P.J j) (P.χ j) (Cr.column w)
    (k := st.lemK) (a := st.lemA ε) (δ := δ) result.1 (result.2.trans (padBound_mono Kx Mx hr.le))

end ThermalCrystals.Ground.ColumnEngine
