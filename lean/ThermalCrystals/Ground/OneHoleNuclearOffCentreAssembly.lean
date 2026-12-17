import ThermalCrystals.Ground.OneHoleNuclearCoincidentChart

/-!
# Off-centre reduction for the frozen nuclear-chart statement

Only the analytic estimates at distinct projected centres are needed. At equal projected
centres the uniform bounds are zero, and the structural conclusions hold in both cases.
-/

noncomputable section

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Assemble Statement (4) from its two off-centre estimates. This is a reduction, not a
proof of the off-centre estimates. There is no requirement that the estimates use the same
constants or threshold as any residual input. -/
theorem oneHoleNuclear_regularity_of_offCentre (offCentre :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (hr₀ : 0 < r₀),
      2 * r₀ ≤ ρ_c → 2 * r₀ ≤ oneHolePhysRadius Λ δ → ∀ (k : ℕ),
        ∃ (K : ℝ) (L₀ : ℕ), 0 ≤ K ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
            ∀ (E : GroundCell M l hl)
              (hn : spectators M l = (spectators M l - 1) + 1)
              (a : Fin (2 * k + 1))
              (p : (_ : M.Site) × (Fin 3 → ℤ)),
              let S := Λ.supercell l hl
              let y := crystalNucleus M p
              let z := oneHoleMaskedTrace E c Z δ k a
              let f := Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ y) z
              greenProjection S c ≠ greenProjection S y →
                (Summable fun i => physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖f i‖ ^ 2) ∧
                (spectators M l : ℝ) * physicalSpectatorSobolevNormSq S (7 / 4 : ℝ) f ≤ K ∧
                OneHoleNuclearSliceJetBound S hn 1 y r₀ K z) :
    oneHole_nuclear_chart_regularity_statement := by
  intro Λ M c ρ_c Z δ r₀ hc hδ hr₀ hrρ hrδ k
  obtain ⟨K, L₀, hK, h⟩ := offCentre M c ρ_c Z δ r₀ hc hδ hr₀ hrρ hrδ k
  refine ⟨K, L₀, hK, ?_⟩
  intro l hl hlarge E hn a p
  have hs := oneHoleNuclear_maskedTrace_structure E c Z hδ hrδ k a
  by_cases hp : greenProjection (Λ.supercell l hl) c =
      greenProjection (Λ.supercell l hl) (crystalNucleus M p)
  · obtain ⟨hsumm, hnorm, hjet⟩ :=
      oneHoleNuclear_projected_coincident_chart E c (crystalNucleus M p) Z hp hδ hr₀ hrδ k a hn
    exact ⟨hsumm, hnorm.trans hK, hjet.mono_K hK, hs⟩
  · obtain ⟨hsumm, hnorm, hjet⟩ := h l hl hlarge E hn a p hp
    exact ⟨hsumm, hnorm, hjet, hs⟩

end ThermalCrystals.Ground
