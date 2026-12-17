import ThermalCrystals.Ground.TwoHoleTailAssemblyXLayerOrders
import ThermalCrystals.Ground.TwoHoleTailEnergyUnique

/-!
# Attained root energies on the physical wider pads

Run the fixed-order x-layer with enough extra pads for the y-source at
the endpoint. The chart fibre has single-valued derivatives, so every
section of the specified vector attains its infimum. The resulting
section has exactly the next mask, cutoff, word and angular stage.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section sections

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (G : AngularChartDomain F Q H n)

/-- A section of the specified column and gate, with its actual form representative. -/
def PhysicalRootSection (J : G.Mask) (χ : ℝ → ℝ) (u : Lp F 2 μ)
    (k : ℕ) (a δ E : ℝ) : Prop :=
  ∃ D : AngularEnergySection G.fibre k a δ,
    D.u = G.kinetic.compLp u ∧ D.J = J.value ∧ D.χ = χ ∧
    D.formRep =ᵐ[μ] ConormalChartColumns.slotForm J k a δ χ u ∧ D.energy ≤ E

theorem physical_root_section_of_inf (J : G.Mask) (χ : ℝ → ℝ) (u : Lp F 2 μ)
    {k : ℕ} {a δ E : ℝ}
    (ne : (secEnergySet G.fibre k a δ (G.kinetic.compLp u) J.value χ
      (ConormalChartColumns.slotForm J k a δ χ u)).Nonempty)
    (bound : secEnergy G.fibre k a δ (G.kinetic.compLp u) J.value χ
      (ConormalChartColumns.slotForm J k a δ χ u) ≤ E) :
    PhysicalRootSection G J χ u k a δ E := by
  obtain ⟨_, D, hu, hJ, hχ, hf, _⟩ := ne
  refine ⟨D, hu, hJ, hχ, hf, le_trans ?_ bound⟩
  apply le_csInf (show (secEnergySet G.fibre k a δ (G.kinetic.compLp u) J.value χ
    (ConormalChartColumns.slotForm J k a δ χ u)).Nonempty from
    ⟨D.energy, D, hu, hJ, hχ, hf, rfl⟩)
  rintro _ ⟨D', hu', hJ', hχ', _, rfl⟩
  exact (AngularEnergySection.energy_eq G.fibre_single D D'
    (hu.trans hu'.symm) (hJ.trans hJ'.symm) (hχ.trans hχ'.symm)).le

/-- The pad family is explicit so the physical producer can retain the
literal gates and cutoffs, without transporting a selected section. -/
def PhysicalWiderRoot (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (col : List ConormalGenerator → Lp F 2 μ) (j₀ m₀ N : ℕ) (ε δ E : ℝ) : Prop :=
  ∀ j ≤ 2*N + 2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
    w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
    PhysicalRootSection G (J (j+1)) (χ (j+1)) (col w) st.lemK (st.lemA ε) δ E

end sections

end ThermalCrystals.Ground.ColumnEngine
