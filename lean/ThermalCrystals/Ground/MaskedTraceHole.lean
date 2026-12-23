module

public import ThermalCrystals.Ground.NuclearCutoffRate
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.NuclearChartRegularity

/-!
# Removal of the auxiliary hole for the masked traces

Near the crystal nuclei the masked traces have `7/4` derivatives in the position of one spectator,
uniformly in the nuclei and along a ground sequence. An auxiliary hole of width `ρ` about a
nucleus therefore changes the contact there by at most `C ρ^(1/7)`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- The fractional bound at one nucleus from the regularity of the trace near the nuclei. -/
theorem nuclearFractionalBound_of_bounds (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (K : ℝ) (v : ColumnSpace S n)
    (hsum : Summable (fun k => supercellFourierWeight S k ^ (7 / 4 : ℝ) *
      ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2))
    (hnorm : (n : ℝ) * supercellSobolevNormSq S (7 / 4 : ℝ)
      (Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v) ≤ K)
    (hjet : OneHoleNuclearSliceJetBound S hn 1 R r₀ K v) :
    OneHoleNuclearFractionalSplitBound S hn hr₀ (7 / 4) R K v := by
  refine ⟨⟨(summable_columnSpectatorCoeff_iff_nuclearChartCutoff S hn hr₀ _ R v).mp hsum, ?_⟩, hjet⟩
  rw [← mul_supercellSobolevNormSq_columnSpectatorCoeff S hn hr₀ _ R v]
  exact hnorm

/-- Along a ground sequence, with any choice of the component `a j`, the masked traces satisfy the
fractional bound of order `7/4` about every crystal nucleus, with one constant for all nuclei. -/
theorem nuclearFractionalBound_of_trace
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (hr₀ : 0 < r₀) (h2ρ : 2 * r₀ ≤ ρ_c) (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : (_ : M.Site) × (Fin 3 → ℤ),
      ∀ᶠ j in atTop, OneHoleNuclearFractionalSplitBound
        (Λ.supercell (G.size j) (G.size_pos j)) (hn j) hr₀ (7 / 4) (crystalNucleus M p) K
        (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)) := by
  obtain ⟨K, L₀, hK, h⟩ := maskedTrace_regular_near_nucleus M c ρ_c Z δ r₀ hc hδ hr₀ h2ρ h2δ k
  refine ⟨K, hK, fun p => ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀] with j hj
  obtain ⟨hsum, hnorm, hjet, -⟩ :=
    h (G.size j) (G.size_pos j) hj (G.ensemble j) (hn j) (a j) p
  exact nuclearFractionalBound_of_bounds _ (hn j) hr₀ _ K _ hsum hnorm hjet

/-- **Removal of the auxiliary hole for the masked traces.** For the masked trace of a ground
ensemble in a large supercell, the contact at a nucleus exceeds the contact of its part without
spectators within `ρ` of the nucleus by at most `C ρ^(1/7)`. The constant `C` does not depend on
the supercell, the ensemble, the component `a`, the nucleus or `ρ`. -/
theorem secondElectronDensity_maskedTrace_le_add_rpow
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (hr₀ : 0 < r₀) (h2ρ : 2 * r₀ ≤ ρ_c) (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (hn : spectators M l = (spectators M l - 1) + 1) (a : Fin (2 * k + 1))
      (p : (_ : M.Site) × (Fin 3 → ℤ)) (ρ : ℝ), 0 < ρ →
        secondElectronDensity (Λ.supercell l hl) hn hr₀ (crystalNucleus M p)
            (oneHoleMaskedTrace E c Z δ k a) ≤
          cutoffSecondElectronDensity (Λ.supercell l hl) hn hr₀ c (crystalNucleus M p) ρ l
            (oneHoleMaskedTrace E c Z δ k a) + C * ρ ^ (1 / 7 : ℝ) := by
  obtain ⟨K, L₁, hK, h⟩ := maskedTrace_regular_near_nucleus M c ρ_c Z δ r₀ hc hδ hr₀ h2ρ h2δ k
  obtain ⟨C, hC, hrate⟩ := secondElectronDensity_le_cutoff_add Λ hr₀
    (oneHolePhysRadius_pos Λ hδ) hK
  obtain ⟨L₂, hfit⟩ := Transport.chartFits_supercell Λ (2 * r₀)
  refine ⟨C, max L₁ L₂, hC, fun l hl hL E hn a p ρ hρ => ?_⟩
  obtain ⟨hsum, hnorm, hjet, hsym, hhole⟩ := h l hl ((le_max_left _ _).trans hL) E hn a p
  exact hrate hl hn c _ _ (hfit l hl ((le_max_right _ _).trans hL)) hsym.norm_spectatorPermIndex
    hhole (nuclearFractionalBound_of_bounds _ hn hr₀ _ K _ hsum hnorm hjet) ρ hρ

end ThermalCrystals.Ground
