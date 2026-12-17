import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputRungs
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectRoot

/-! Transfer the actual finite-family root to uniform attained sections. -/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- Neither the family nor the constant depends on the regularization.
The identity of the actual root and the tested native rows are retained
for the quotient equation. -/
def PhysicalWiderFamily {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (Ncol j₀ m₀ N : ℕ) (ε r Z ζ C : ℝ) (act : Phys → Q → Q → ℂ)
    (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 μ) (E : ℝ) : Prop :=
  ∃ (Cr : ConormalChartColumns G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
    Cr.column [] = (List.range Ncol).foldl (fun w i => (outer i).crop w) u ∧
    (∀ j ≤ 2*(N + conormalDepth j₀ m₀)+4,
      (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧ (s j).Row (Cr.column [])) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalOutputRungs G J χ Cr.column j₀ m₀ N ε δ E

private theorem assemble_wider_family {F Q K : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol : ℕ} (j₀ m₀ N : ℕ) {ε r Z ζ C Mx E : ℝ} (act : Phys → Q → Q → ℂ)
    (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 μ)
    (selected : PhysicalSelectedRoot G J χ Ncol (2*(N + conormalDepth j₀ m₀)+4) r Z ζ C act outer u)
    (pay : PhysicalBasePads G J χ (2*(N + conormalDepth j₀ m₀)+4) u Mx)
    (solve : ∀ (Cr : ConormalChartColumns G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      (∀ j ≤ 2*(N + conormalDepth j₀ m₀)+4,
        (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act) →
      (∀ j ≤ 2*(N + conormalDepth j₀ m₀)+4, (s j).Row (Cr.column [])) →
      PhysicalBasePads G J χ (2*(N + conormalDepth j₀ m₀)+4) (Cr.column []) Mx →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalOutputRungs G J χ Cr.column j₀ m₀ N ε δ E) :
    PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u E := by
  obtain ⟨Cr, s, eq, data, rows, transfer⟩ := selected
  exact ⟨Cr, s, eq, fun j hj => ⟨data j hj, rows j hj⟩,
    solve Cr s data rows (transfer Mx pay)⟩

private theorem output_rungs_of_orders {F Q H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : AngularChartDomain F Q H 3} {J J' : ℕ → G.Mask} {χ χ' : ℕ → ℝ → ℝ}
    (sameJ : J' = J) (sameχ : χ' = χ)
    {col : List ConormalGenerator → Lp F 2 μ} {j₀ m₀ N : ℕ} {ε δ E : ℝ}
    (out : PhysicalOutputRungs G J' χ' col j₀ m₀ N ε δ E) :
    PhysicalOutputRungs G J χ col j₀ m₀ N ε δ E := by
  subst J
  subst χ
  exact out

private theorem next_base_of_pads {F Q K : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F Q (Lp K 2 μ) 3} {J J' : ℕ → G.Mask} {χ χ' : ℕ → ℝ → ℝ}
    (sameJ : J' = J) (sameχ : χ' = χ) (top : ℕ)
    {u : Lp F 2 μ} {Mx : ℝ} (paid : PhysicalBasePads G J χ (top+1) u Mx) (δ : ℝ) :
    ∀ j ≤ top, Pays (fun r => χ' (j+1) r * angularWeight 0 δ r) (J' (j+1)).value
      (angularTail 0 (G.kinetic.compLp u)) Mx := by
  subst J'
  subst χ'
  exact fun j hj => paid δ (j+1) (Nat.succ_le_succ hj)

theorem physical_selected_energy (j₀ m₀ N K₂ : ℕ)
    {ε Zmax ζmax κmax C₁ C₂ r B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hK₂ : m₀ + 2 + j₀ ≤ K₂)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ∃ Kx ≥ (0 : ℝ),
    ∀ {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
      (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
      {Ncol : ℕ}, j₀ < Ncol → ∀ {Z ζ C : ℝ} (act : Phys → Q → Q → ℂ)
      (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 μ),
      let top := 2*(N + conormalDepth j₀ m₀)+4
      PhysicalSelectedRoot G J χ Ncol top r Z ζ C act outer u →
      (∀ (Cr : ConormalChartColumns G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
        (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act) →
        (∀ j ≤ top, (s j).Row (Cr.column [])) →
        ∃ P : XPadDataOrders G Cr K₂ top Zmax ζmax κmax 0 C₁ C₂ r B c, P.J = J ∧ P.χ = χ) →
      ∀ Mx ≥ (0 : ℝ), PhysicalBasePads G J χ top u Mx →
      PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u
        (padBound Kx Mx (conormalDepth j₀ m₀)) := by
  refine (physical_output_root_rungs 3 j₀ m₀ N K₂ hε he
    hZmax hζmax hκmax (le_refl 0) hc₁ hc₂ hK₂ hB hc hr).elim fun Kx uniform =>
      ⟨Kx, uniform.1, ?_⟩
  intro F Q K _ _ _ _ _ _ _ _ _ _ _ _ G J χ Ncol hN Z ζ C act outer u top selected orders Mx hMx pay
  refine assemble_wider_family G J χ j₀ m₀ N act outer u selected pay ?_
  intro Cr s data rows cap δ hδ small
  refine (orders Cr s data rows).elim fun P same => ?_
  have nextPay := next_base_of_pads (G := G) same.1 same.2 (2*(N + conormalDepth j₀ m₀)+3) cap δ
  exact output_rungs_of_orders (G := G) same.1 same.2
    (uniform.2 G Cr hN P hδ small Mx hMx nextPay)

end ThermalCrystals.Ground.ColumnEngine
