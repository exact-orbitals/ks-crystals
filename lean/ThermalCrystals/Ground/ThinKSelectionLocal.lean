import ThermalCrystals.Ground.NuclearTraceLocal
import ThermalCrystals.Ground.SelectionBoundLocal

/-! A common receiver ball and the thin K limit from one-hole inputs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- The geometry is independent of the degree. An extra upper bound on the
auxiliary width allows the same choice for a retained cutoff. -/
theorem nuclearTrace_cap {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (c R : Phys) (hne : c ≠ R) {ρ δ pad : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hpad : 0 < pad) :
    ∃ σ > (0 : ℝ), 2 * σ ≤ pad ∧ 64 * σ ^ 2 ≤ 40 * δ ^ 2 ∧
      ∃ r > (0 : ℝ), 2 * r ≤ ρ ∧ 2 * r ≤ oneHolePhysRadius Λ σ ∧
        ∃ b > (0 : ℝ), b ≤ 3*r/2 ∧ ∀ᶠ j in atTop,
          let S := Λ.supercell (G.size j) (G.size_pos j)
          ‖toCoordCLM S‖ * b < 1 / 2 ∧ ‖toCoordCLM S‖ * b < δ / (G.size j : ℝ) ∧
            ∀ y : Phys, ‖y‖ < b → holeFactor (cellPoint S c)
              (σ / (G.size j : ℝ)) (cellPoint S (R + y)) = 1 := by
  obtain ⟨q, hq, L, late⟩ := eventually_holeFactor_cellPoint_eq_one Λ hne
  let σ := min (δ / 2) (min (pad / 2) (q / 8))
  have hσ : 0 < σ := lt_min (half_pos hδ) (lt_min (half_pos hpad) (by positivity))
  have hσδ : σ ≤ δ / 2 := min_le_left _ _
  have hσp : σ ≤ min (pad / 2) (q / 8) := min_le_right _ _
  have hσq : σ ≤ q / 8 := hσp.trans (min_le_right _ _)
  let r := min ρ (oneHolePhysRadius Λ σ) / 2
  have hr : 0 < r := half_pos (lt_min hρ (oneHolePhysRadius_pos Λ hσ))
  have hr' : 2 * r = min ρ (oneHolePhysRadius Λ σ) := by dsimp [r]; ring
  let t := min δ (min (q / 2) (1 / 2))
  have ht : 0 < t := lt_min hδ (lt_min (half_pos hq) (by norm_num))
  let b := min (3*r/2) (t / (‖toCoordCLM Λ‖ + 1))
  have hb : 0 < b := lt_min (by positivity) (div_pos ht (by positivity))
  have hb' : ‖toCoordCLM Λ‖ * b < t := by
    have h := (le_div_iff₀ (by positivity : 0 < ‖toCoordCLM Λ‖ + 1)).mp
      (show b ≤ t / (‖toCoordCLM Λ‖ + 1) from min_le_right _ _)
    nlinarith
  have hcell := hb'.trans_le (min_le_left δ (min (q/2) (1/2)))
  have hq' := hb'.trans_le (min_le_right δ (min (q/2) (1/2)))
  have hfit := hq'.trans_le (min_le_right (q/2) (1/2))
  refine ⟨σ, hσ, by linarith [hσp.trans (min_le_left _ _)],
    by nlinarith [pow_le_pow_left₀ hσ.le hσδ 2, sq_nonneg δ],
    r, hr, hr'.trans_le (min_le_left _ _), hr'.trans_le (min_le_right _ _),
    b, hb, min_le_left _ _, ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L] with j hj
  have hl : 1 ≤ (G.size j : ℝ) := by exact_mod_cast G.size_pos j
  exact ⟨(toCoordCLM_supercell_mul_lt Λ _ (G.size_pos j) hfit).trans_le
      (div_le_self (by norm_num) hl),
    toCoordCLM_supercell_mul_lt Λ _ (G.size_pos j) hcell,
    late _ (G.size_pos j) hj σ hσ b (by linarith [hq'.trans_le (min_le_left _ _)])⟩

/-- The unweighted trace is a selected column, so an additional physical
mask can only reduce its integrated squared norm. -/
theorem nuclearTrace_mass (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ Z σ ζ δ r : ℝ} (hc : OneHoleCentre M c ρ Z)
    (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2)
    (hr : 0 < r) (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ)
    (G : GroundSequence M) (two : ∀ j, 2 ≤ M.q * G.size j ^ 3) {b : ℝ} (hb : b ≤ 3*r/2)
    (hchart : ∀ᶠ j in atTop,
      let S := Λ.supercell (G.size j) (G.size_pos j)
      ‖toCoordCLM S‖ * b < 1 / 2 ∧ ‖toCoordCLM S‖ * b < δ / (G.size j : ℝ) ∧
        ∀ y : Phys, ‖y‖ < b → holeFactor (cellPoint S c)
          (σ / (G.size j : ℝ)) (cellPoint S (crystalNucleus M p + y)) = 1)
    (i : Fin (2*d+1)) (w : ℝ) :
    ∀ᶠ j in atTop, (∫⁻ y in ball (0 : Phys) b, ENNReal.ofReal
      (‖(G.ensemble j).twoHolePhysicalSmoothMask c (crystalNucleus M p) w
          ((G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p) Z ζ δ d i y)‖ ^ 2))
      ≤ ENNReal.ofReal (‖oneHoleMaskedTrace (G.ensemble j) c Z σ d i‖ ^ 2) := by
  obtain ⟨L, trace⟩ := secondTrace_of_nuclearJet jet h4 M c p hc hσ hζ hδ hσδ hr hρ hcut d
  filter_upwards [G.size_tendsto.eventually_ge_atTop L, hchart] with j late chart
  obtain ⟨fit, cell, gate⟩ := chart
  let E := G.ensemble j
  let S := Λ.supercell (G.size j) (G.size_pos j)
  let R := crystalNucleus M p
  let z := oneHoleMaskedTrace E c Z σ d i
  let A := E.twoHolePhysicalSmoothMask c R w
  have hA : ‖A‖ ≤ 1 :=
    norm_twoHoleSmoothMask_le S _ (cellPoint S c) (cellPoint S R) (w / (G.size j : ℝ))
  have he := (trace _ (G.size_pos j) late E (two j) i hb fit cell gate).2.2
  have mass := E.lintegral_selection_le (two j) c R hδ fit cell z
    (columnSpectatorSymm_oneHoleMaskedTrace E c Z σ d i).norm_spectatorPermIndex
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine le_trans (lintegral_mono_ae ?_) mass
  filter_upwards [he] with y hy
  rw [hy, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)) 2)

end ThermalCrystals.Ground
