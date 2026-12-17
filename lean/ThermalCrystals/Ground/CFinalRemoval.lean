import ThermalCrystals.Ground.AuxiliaryHoleRemoval
import ThermalCrystals.Ground.OneHoleGlueAdapter
import ThermalCrystals.Ground.OneHoleStatements

/-!
# The removal inputs from 1H Statement (4)

For the surviving coefficient `z j = oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)` along a
ground sequence, 1H Statement (4) (`oneHole_nuclear_chart_regularity_statement`) gives, field by
field, the fractional split hypothesis at `t₁ = 7/4` at every crystal nucleus
(`cfinal_fractionalSplit_of_nuclearChart`). Spectator symmetry and the hole at `c` hold for the
masked trace unconditionally (`cfinal_removal_symm`, `cfinal_removal_hole`).
-/

noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- The fractional split bound at one nucleus from the three relevant clauses of 1H (4). -/
theorem oneHoleNuclearFractionalSplitBound_of_clauses (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (K : ℝ) (v : ColumnSpace S n)
    (hsum : Summable (fun k => physicalFourierWeight S k ^ (7 / 4 : ℝ) *
      ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2))
    (hnorm : (n : ℝ) * physicalSpectatorSobolevNormSq S (7 / 4 : ℝ)
      (Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v) ≤ K)
    (hjet : OneHoleNuclearSliceJetBound S hn 1 R r₀ K v) :
    OneHoleNuclearFractionalSplitBound S hn hr₀ (7 / 4) R K v := by
  refine ⟨⟨(summable_columnSpectatorCoeff_iff_s3aCutoff S hn hr₀ _ R v).mp hsum, ?_⟩, hjet⟩
  rw [← mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff S hn hr₀ _ R v]
  exact hnorm

/-- **Removal input from 1H (4).** Along a ground sequence, with any index choice `a j`, the
surviving masked traces satisfy the fractional split hypothesis at `t₁ = 7/4` about every crystal
nucleus, with one constant for all nuclei. -/
theorem cfinal_fractionalSplit_of_nuclearChart
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (hr₀ : 0 < r₀) (h2ρ : 2 * r₀ ≤ ρ_c) (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : (_ : M.Site) × (Fin 3 → ℤ),
      ∀ᶠ j in atTop, OneHoleNuclearFractionalSplitBound
        (Λ.supercell (G.size j) (G.size_pos j)) (hn j) hr₀ (7 / 4) (crystalNucleus M p) K
        (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)) := by
  obtain ⟨K, L₀, hK, h⟩ := h4 M c ρ_c Z δ r₀ hc hδ hr₀ h2ρ h2δ k
  refine ⟨K, hK, fun p => ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀] with j hj
  obtain ⟨hsum, hnorm, hjet, -⟩ :=
    h (G.size j) (G.size_pos j) hj (G.ensemble j) (hn j) (a j) p
  exact oneHoleNuclearFractionalSplitBound_of_clauses _ (hn j) hr₀ _ K _ hsum hnorm hjet

/-- Spectator symmetry of the surviving masked traces, in the removal form. -/
theorem cfinal_removal_symm (M : NeutralMotif Λ) (c : Phys) (Z δ : ℝ) (k : ℕ)
    (G : GroundSequence M) (a : ℕ → Fin (2 * k + 1)) :
    ∀ᶠ j in atTop, ∀ π : Equiv.Perm (Fin (spectators M (G.size j))),
      ∀ᵐ p ∂columnMeasure (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)),
        ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j) (spectatorPermIndex π p)‖ =
          ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j) p‖ :=
  Eventually.of_forall fun j =>
    (columnSpectatorSymm_oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)).norm_spectatorPermIndex

/-- The hole at `c` of the surviving masked traces, in the removal form. -/
theorem cfinal_removal_hole (M : NeutralMotif Λ) (c : Phys) (Z : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (G : GroundSequence M) (a : ℕ → Fin (2 * k + 1)) :
    ∀ᶠ j in atTop, Transport.HasHole (Λ.supercell (G.size j) (G.size_pos j)) c
      (oneHolePhysRadius Λ δ) (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)) :=
  Eventually.of_forall fun j => hasHole_oneHoleMaskedTrace (G.ensemble j) c Z hδ k (a j)

end ThermalCrystals.Ground
