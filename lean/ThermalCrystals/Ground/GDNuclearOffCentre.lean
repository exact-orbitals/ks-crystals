import ThermalCrystals.Ground.GDNuclearKinetic
import ThermalCrystals.Ground.GDNuclearMass
import ThermalCrystals.Ground.OneHoleGlueAdapter
import ThermalCrystals.Ground.OneHoleNuclearOffCentreAssembly

/-!
# Off-centre inputs for retained contact

The two physical inputs in the final theorem are explicit. The first is
a local weak-derivative comparison for one cell. The second is a uniform
Fourier estimate for the selected column, including its square-root factor.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Missing local comparison at the very same ball as the sector bound.
The chart, domain and finiteness are available before this call. -/
def CFinalGDSelectedDerivative : Prop :=
  ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) (c : Phys) (ρ_c Z δ r₀ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → 0 < r₀ →
    2 * r₀ ≤ ρ_c → 2 * r₀ ≤ oneHolePhysRadius Λ δ →
    ∀ (k : ℕ) (hn : spectators M l = (spectators M l - 1) + 1)
      (a : Fin (2 * k + 1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
      let S := Λ.supercell l hl
      let y := crystalNucleus M p
      let z := oneHoleMaskedTrace E c Z δ k a
      let T := cfinalGD_sector_patch_energy S y (2 * r₀) z
      greenProjection S c ≠ greenProjection S y →
      Transport.ChartFits S (2 * r₀) →
      SpectatorOperatorDomain E (Transport.cellPoint S c) z → T ≠ ∞ →
      ∃ (O : Set Phys) (J : List (Fin 3) → Phys → ColumnSpace' S (spectators M l - 1)),
        IsOpen O ∧ closedBall y (2 * r₀) ⊆ O ∧ IsHilbertSobolevJetOn O 1 J ∧
        (∀ᵐ x ∂volume.restrict (closedBall y (2 * r₀)),
          J [] x = nuclearRestCountMul S (spectators M l - 1) y (2 * r₀)
            (singleSelection S hn z (Transport.cellPoint S x))) ∧
        (∑ w : Fin 1 → Fin 3, ∫ x in closedBall y (2 * r₀),
          ‖J (List.ofFn w) x‖ ^ 2) ≤ T.toReal

/-- Missing Fourier estimate. The selected column carries the full √n.
The observation site is chosen after both constants. -/
def CFinalGDSelectedFourier : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (hr₀ : 0 < r₀),
    2 * r₀ ≤ ρ_c → 2 * r₀ ≤ oneHolePhysRadius Λ δ → ∀ (k : ℕ),
      ∃ (F : ℝ) (L : ℕ), 0 ≤ F ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
          ∀ (E : GroundCell M l hl) (hn : spectators M l = (spectators M l - 1) + 1)
            (a : Fin (2 * k + 1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
            let S := Λ.supercell l hl
            let y := crystalNucleus M p
            let z := oneHoleMaskedTrace E c Z δ k a
            let g := UnitAddTorus.mFourierCoeff
              (fun θ => (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn z θ)
            greenProjection S c ≠ greenProjection S y →
              (Summable fun i => physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2) ∧
                physicalSpectatorSobolevNormSq S (7 / 4 : ℝ) g ≤ F

/-- Combine a physical order-zero mass with exactly the order-one terms. -/
theorem cfinalGD_nuclear_jet_of_first_energy (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (y : Phys) (r₀ C W : ℝ) (z : ColumnSpace S n) (hC : 0 ≤ C)
    (hmass : (∫⁻ x in closedBall y (2 * r₀),
      ‖nuclearRestCountMul S m y (2 * r₀)
        (singleSelection S hn z (Transport.cellPoint S x))‖ₑ ^ 2 ∂(volume : Measure Phys)) ≤
        ENNReal.ofReal C)
    {O : Set Phys} {J : List (Fin 3) → Phys → ColumnSpace' S m}
    (hO : IsOpen O) (hBO : closedBall y (2 * r₀) ⊆ O)
    (hJ : IsHilbertSobolevJetOn O 1 J)
    (hae : ∀ᵐ x ∂volume.restrict (closedBall y (2 * r₀)),
      J [] x = nuclearRestCountMul S m y (2 * r₀)
        (singleSelection S hn z (Transport.cellPoint S x)))
    (hder : (∑ w : Fin 1 → Fin 3, ∫ x in closedBall y (2 * r₀),
      ‖J (List.ofFn w) x‖ ^ 2) ≤ W) :
    OneHoleNuclearSliceJetBound S hn 1 y r₀ (C + W) z := by
  have hzero : (∫ x in closedBall y (2 * r₀), ‖J [] x‖ ^ 2) ≤ C := by
    have hi : Integrable (fun x => ‖J [] x‖ ^ 2)
        (volume.restrict (closedBall y (2 * r₀))) :=
      ((hJ.memLp [] (by simp)).mono_measure
        (Measure.restrict_mono hBO le_rfl)).integrable_norm_pow (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff hC).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    refine (lintegral_congr_ae ?_).trans_le hmass
    filter_upwards [hae] with x hx
    change ENNReal.ofReal (‖J [] x‖ ^ 2) = _
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hx]
  refine oneHoleNuclearSliceJetBound_of_ae S hn 1 y r₀ (C + W) z hO hBO hJ hae ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add ?_ hder
  simpa [Finset.sum_const, Fintype.card_fun] using hzero

/-- Retain one mask and one physical radius in the two off-centre calls. -/
theorem cfinalGD_nuclear_of_selected
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement)
    (hD : CFinalGDSelectedDerivative) (hF : CFinalGDSelectedFourier) :
    oneHole_nuclear_chart_regularity_statement := by
  apply oneHoleNuclear_regularity_of_offCentre
  intro Λ M c ρ_c Z δ r₀ hc hδ hr₀ hrρ hrδ k
  obtain ⟨C, Lm, hC, hmass⟩ :=
    cfinalGD_nuclear_mass_of_slim_jet hJet M c ρ_c Z δ r₀ hc hδ hr₀ k
  obtain ⟨W, Lw, hW, hkin⟩ :=
    cfinalGD_nuclear_weighted_sector_bound hJet hRes M c ρ_c Z δ r₀ hc hδ hr₀ hrδ k
  obtain ⟨F, Lf, hF₀, hFourier⟩ := hF M c ρ_c Z δ r₀ hc hδ hr₀ hrρ hrδ k
  refine ⟨max F (C + W), max Lf (max Lm Lw), hF₀.trans (le_max_left _ _), ?_⟩
  intro l hl hL E hn a p S y z f hne
  obtain ⟨hs, hnorm⟩ := hFourier l hl (le_of_max_le_left hL) E hn a p hne
  have hm := hmass l hl (le_of_max_le_left (le_of_max_le_right hL)) E hn a y
  obtain ⟨hfit, hdom, hT⟩ := hkin l hl (le_of_max_le_right (le_of_max_le_right hL)) E a y
  obtain ⟨O, J, hO, hBO, hJ, hae, hder⟩ :=
    hD E c ρ_c Z δ r₀ hc hδ hr₀ hrρ hrδ k hn a p hne hfit hdom
      (ne_of_lt (lt_of_le_of_lt hT ENNReal.ofReal_lt_top))
  have hW' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq (ENNReal.toReal_ofReal hW)
  have hjet := cfinalGD_nuclear_jet_of_first_energy S hn y r₀ C W z hC hm hO hBO hJ hae
    (hder.trans hW')
  exact ⟨(summable_columnSpectatorCoeff_iff_s3aCutoff S hn hr₀ (7 / 4) y z).mpr hs,
    (mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff S hn hr₀ (7 / 4) y z).le.trans
      (hnorm.trans (le_max_left _ _)), hjet.mono_K (le_max_right _ _)⟩

end ThermalCrystals.Ground
