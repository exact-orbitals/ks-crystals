module

public import ThermalCrystals.Ground.ShiftedFormCauchySchwarz
public import ThermalCrystals.Ground.AnnularMomentDefs

/-!
# The Cauchy–Schwarz inequality for the form with one electron held

For a point `y ≠ c` near `c` and `K` large, the quadratic form
`𝔴_y[v] = ⟨v, (H_y - E₀) v⟩ + Z ‖v‖² / |y - c| + K ⟨v, (1 + N)² v⟩` is nonnegative on the form
domain, where `N` counts the other electrons near `c`. So it obeys the Cauchy–Schwarz inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

variable {Λ : Lattice}

/-- For `K ≥ D/a²` the form `𝔴_y` is nonnegative on the form domain, and the Cauchy–Schwarz
inequality bounds the inner product of `v` with `(H_y - E₀) F(y) + Z F(y) / |y - c|`. -/
theorem held_form_pair_bound :
    ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      let S := Λ.supercell l hl
      let z := greenProjection S y
      ∀ K ≥ heldNucleusConst / a ^ 2, ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
        0 ≤ E.shiftedForm c a K y v ∧
        ‖⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ‖ ≤
          Real.sqrt (E.shiftedForm c a K y v) * Real.sqrt (E.shiftedStress c a K y) +
            K * Real.sqrt (countForm (torusBall S c (2 * a)) v) *
              Real.sqrt (E.chartCount c a y) := by
  obtain ⟨hD, hN⟩ := Classical.choose_spec nuclear_form_lower
  unfold heldNucleusConst
  generalize Classical.choose nuclear_form_lower = D at hD hN ⊢
  intro Λ a ha
  obtain ⟨L₀, hL⟩ := hN ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E,
    ae_greenProjection_of_ae_cellMeasure _ (spectatorPair_column E),
    ae_greenProjection_of_ae_cellMeasure _ E.spectatorForm_column] with y hy hcol hstress
  intro c hsep hyc S z K hK v hv
  obtain ⟨hFd, hR, hrep⟩ := hcol
  have hDK : 0 ≤ K - D / a ^ 2 := sub_nonneg.2 hK
  have hK0 : 0 ≤ K := le_trans (div_nonneg hD (sq_nonneg a)) hK
  -- nonnegativity of the shifted form on the form domain
  have hpos : ∀ x : ColumnSpace S (spectators M l), SpectatorFormDomain E z x →
      0 ≤ E.shiftedForm c a K y x := by
    intro x hx
    have h1 := (hy c hsep hyc).1 x hx
    have h2 := mul_nonneg hDK (countForm_nonneg (torusBall S c (2 * a)) x)
    simp only [GroundCell.shiftedForm]
    linarith
  refine ⟨hpos v hv, ?_⟩
  -- the shifted form of the column is the shifted stress
  have hFF : E.shiftedForm c a K y (E.column z) = E.shiftedStress c a K y := by
    rw [GroundCell.shiftedForm_column_count]
    simp only [GroundCell.shiftedStress]
    rw [hstress]
  have hCS := shiftedPair_le E c a K y hv hFd hR hpos
  rw [hFF] at hCS
  have hU : MeasurableSet (torusBall S c (2 * a)) := measurableSet_radialCoreBall _ _ _
  have hcount := countPair_le hU v (E.column z)
  -- the pairing is the shifted pair minus `K` times the count pair
  have hsplit : ⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ =
      shiftedPair E c a K y v (E.column z) (E.restKinColumn z) -
        (K : ℂ) * weightPair
          (fun p : ColumnIndex (spectators M l) =>
            (1 + electronCount (torusBall S c (2 * a)) p.2.2) ^ 2) v (E.column z) := by
    rw [shiftedPair, hrep v, inner_add_right, inner_smul_right]
    ring
  rw [hsplit]
  calc _ ≤ ‖shiftedPair E c a K y v (E.column z) (E.restKinColumn z)‖ +
        ‖(K : ℂ) * weightPair
          (fun p : ColumnIndex (spectators M l) =>
            (1 + electronCount (torusBall S c (2 * a)) p.2.2) ^ 2) v (E.column z)‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0, mul_assoc]
        exact add_le_add hCS (mul_le_mul_of_nonneg_left hcount hK0)

/-- The lower bound for the form with one electron held near a nucleus, with the constant
`heldNucleusConst`. -/
theorem held_near_nucleus_form_lower :
    ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(heldNucleusConst / a ^ 2) *
            countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
  obtain ⟨-, h⟩ := Classical.choose_spec nuclear_form_lower
  intro Λ a ha
  obtain ⟨L₀, hL⟩ := h ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E] with y hy c hc hd
  exact (hy c hc hd).1

end ThermalCrystals.Ground
