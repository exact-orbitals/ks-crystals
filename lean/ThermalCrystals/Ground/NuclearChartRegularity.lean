module

public import ThermalCrystals.Ground.OneHoleSelectedSpectatorRegularity
public import ThermalCrystals.Ground.OneHoleNuclearChartMass
public import ThermalCrystals.Ground.OneHoleNuclearSelectedSector
public import ThermalCrystals.Ground.SelectedChartRegularity

/-!
# Regularity of the trace near every nucleus

The trace, cut off near a nucleus, has a bounded norm of order `7 / 4` in the position of one
spectator. Weighted with one factor of the count it has a bounded first derivative near the
nucleus: its mass is a moment of the count and its derivative is the weighted kinetic energy of
the trace.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open Interacting Transport

/-- A bound of the mass and of the first derivatives gives a bound of order one. -/
theorem sliceJetBound_of_mass_of_derivative (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (y : Phys) (r₀ C W : ℝ) (z : ColumnSpace S n) (hC : 0 ≤ C)
    (hmass : (∫⁻ x in closedBall y (2 * r₀),
      ‖nuclearRestCountMul S m y (2 * r₀)
        (holdOneMoreL2 S hn z (reducePosition S x))‖ₑ ^ 2 ∂(volume : Measure Phys)) ≤
        ENNReal.ofReal C)
    {O : Set Phys} {J : List (Fin 3) → Phys → ColumnSpace' S m}
    (hO : IsOpen O) (hBO : closedBall y (2 * r₀) ⊆ O)
    (hJ : IsHilbertSobolevJetOn O 1 J)
    (hae : ∀ᵐ x ∂volume.restrict (closedBall y (2 * r₀)),
      J [] x = nuclearRestCountMul S m y (2 * r₀) (holdOneMoreL2 S hn z (reducePosition S x)))
    (hder : (∑ w : Fin 1 → Fin 3, ∫ x in closedBall y (2 * r₀),
      ‖J (List.ofFn w) x‖ ^ 2) ≤ W) :
    OneHoleNuclearSliceJetBound S hn 1 y r₀ (C + W) z := by
  have hzero : (∫ x in closedBall y (2 * r₀), ‖J [] x‖ ^ 2) ≤ C := by
    have hi : Integrable (fun x => ‖J [] x‖ ^ 2) (volume.restrict (closedBall y (2 * r₀))) :=
      ((hJ.memLp [] (by simp)).mono_measure
        (Measure.restrict_mono hBO le_rfl)).integrable_norm_pow (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff hC).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    refine (lintegral_congr_ae ?_).trans_le hmass
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hx]
  refine oneHoleNuclearSliceJetBound_of_ae S hn 1 y r₀ (C + W) z hO hBO hJ hae ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add ?_ hder
  simpa [Finset.sum_const, Fintype.card_fun] using hzero

/-- **Regularity of the trace near every nucleus, with one constant.** Fix a centre `c`, the width
`δ` of the hole, a radius `r₀` with `2 r₀ ≤ ρ_c` and `2 r₀` at most the radius of the hole, and a
degree `k`. There are `K` and `L₀` such that for every size `l ≥ L₀`, every ground state, every
component `a` and every crystal nucleus `R` the masked trace satisfies:

* its part near `R` has `7/4` derivatives in the position of one spectator, with the squared norm
  summed over the spectators at most `K`;
* weighted with the count near `R` it has one derivative on the ball of radius `2 r₀` about `R`,
  with squared norm at most `K`;
* its norm is symmetric in the spectators, and it vanishes if a spectator is in the hole about `c`.
  -/
theorem maskedTrace_regular_near_nucleus :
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
                let z := oneHoleMaskedTrace E c Z δ k a
                Summable (fun m_freq =>
                  supercellFourierWeight S m_freq ^ (7 / 4 : ℝ) *
                    ‖Transport.columnSpectatorCoeff S hn
                      (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) z m_freq‖ ^ 2) ∧
                (spectators M l : ℝ) *
                    supercellSobolevNormSq S (7 / 4 : ℝ)
                      (Transport.columnSpectatorCoeff S hn
                        (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) z) ≤ K ∧
                OneHoleNuclearSliceJetBound S hn 1 (crystalNucleus M p) r₀ K z ∧
                Transport.ColumnNormSymm S z ∧
                Transport.HasHole S c (oneHolePhysRadius Λ δ) z := by
  intro Λ M c ρ_c Z δ r₀ hc hδ hr₀ _ _ k
  have hr : 0 < 2 * r₀ := by positivity
  obtain ⟨F, hF, L₁, fourier⟩ := selected_fourier M c hc hδ hr₀ k
  obtain ⟨C, L₂, hC, count⟩ := oneHole_trace_count_moments
    M c ρ_c Z δ hc hδ k (2 * r₀) hr 1
  obtain ⟨W, hW, L₃, kin⟩ := oneHole_patch_kinetic M c hc hδ k hr
  obtain ⟨_, L₄, _, res⟩ := oneHole_trace_residual M c ρ_c Z δ hc hδ k
  obtain ⟨L₅, fit⟩ := chartFits_supercell Λ (2 * r₀)
  refine ⟨max F (C + W), max (max L₁ L₂) (max L₃ (max L₄ L₅)), hF.trans (le_max_left _ _), ?_⟩
  intro l hl hL E hn a p S z
  let y := crystalNucleus M p
  have hfit : ChartFits S (2 * r₀) := fit l hl (by omega)
  obtain ⟨_, residual, -⟩ := res l hl (by omega) E a
  have energy := kin l hl (by omega) E a y
  obtain ⟨hs, hnorm⟩ := fourier l hl (by omega) E a y hn
  obtain ⟨O, J, hO, hBO, hJ, hae, hder⟩ := oneHoleNuclear_selected_derivative E c y Z hδ hr₀ k a hn
    hfit residual.opDomain (energy.trans_lt ENNReal.ofReal_lt_top).ne
  have hjet := sliceJetBound_of_mass_of_derivative S hn y r₀ C W z hC
    (oneHoleNuclear_masked_chart_mass_le E c y Z δ k a hn hr.le hfit
      (count l hl (by omega) E a y)) hO hBO hJ hae
    (hder.trans (ENNReal.toReal_le_of_le_ofReal hW energy))
  exact ⟨(summable_columnSpectatorCoeff_iff_nuclearChartCutoff S hn hr₀ (7 / 4) y z).mpr hs,
    (mul_supercellSobolevNormSq_columnSpectatorCoeff S hn hr₀ (7 / 4) y z).le.trans
      (hnorm.trans (le_max_left _ _)), hjet.mono_K (le_max_right _ _),
    columnNormSymm_oneHoleMaskedTrace E c Z δ k a, hasHole_oneHoleMaskedTrace E c Z hδ k a⟩

end ThermalCrystals.Ground
