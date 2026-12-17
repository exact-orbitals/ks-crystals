import ThermalCrystals.Ground.SlotFormPair
import ThermalCrystals.Ground.CrossRadiusStatements

/-!
# The positive form Cauchy--Schwarz bound at the Proposition N constant of the cross-radius premises
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

/-- `form_pair_bound` with the constant `crossRadiusPropNConstant` of Proposition N. -/
theorem crossRadius_form_pair_bound :
    ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      let S := Λ.supercell l hl
      let z := greenProjection S y
      ∀ K ≥ crossRadiusPropNConstant / a ^ 2, ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
        0 ≤ E.shiftedForm c a K y v ∧
        ‖⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ‖ ≤
          Real.sqrt (E.shiftedForm c a K y v) * Real.sqrt (E.shiftedStress c a K y) +
            K * Real.sqrt (countForm (radialCoreBall S c (2 * a)) v) *
              Real.sqrt (E.chartCount c a y) := by
  obtain ⟨hD, hN⟩ := Classical.choose_spec nuclear_form_lower
  unfold crossRadiusPropNConstant
  generalize Classical.choose nuclear_form_lower = D at hD hN ⊢
  intro Λ a ha
  obtain ⟨L₀, hL⟩ := hN ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E,
    ae_greenProjection_of_ae_cellMeasure _ (slotPair_spectatorPair_column E),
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
    have h2 := mul_nonneg hDK (countForm_nonneg (radialCoreBall S c (2 * a)) x)
    simp only [GroundCell.shiftedForm]
    linarith
  refine ⟨hpos v hv, ?_⟩
  -- the shifted form of the column is the shifted stress
  have hFF : E.shiftedForm c a K y (E.column z) = E.shiftedStress c a K y := by
    rw [GroundCell.shiftedForm_column_count]
    simp only [GroundCell.shiftedStress]
    rw [hstress]
  have hCS := slotPair_shiftedPair_le E c a K y hv hFd hR hpos
  rw [hFF] at hCS
  have hU : MeasurableSet (radialCoreBall S c (2 * a)) := measurableSet_radialCoreBall _ _ _
  have hcount := slotPair_countPair_le hU v (E.column z)
  -- the pairing is the shifted pair minus `K` times the count pair
  have hsplit : ⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ =
      slotPair_shiftedPair E c a K y v (E.column z) (E.restKinColumn z) -
        (K : ℂ) * slotPair_weightPair
          (fun p : ColumnIndex (spectators M l) =>
            (1 + taggedCount (radialCoreBall S c (2 * a)) p.2.2) ^ 2) v (E.column z) := by
    rw [slotPair_shiftedPair, hrep v, inner_add_right, inner_smul_right]
    ring
  rw [hsplit]
  calc _ ≤ ‖slotPair_shiftedPair E c a K y v (E.column z) (E.restKinColumn z)‖ +
        ‖(K : ℂ) * slotPair_weightPair
          (fun p : ColumnIndex (spectators M l) =>
            (1 + taggedCount (radialCoreBall S c (2 * a)) p.2.2) ^ 2) v (E.column z)‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0, mul_assoc]
        exact add_le_add hCS (mul_le_mul_of_nonneg_left hcount hK0)

/-- Proposition N in vector form at the constant `crossRadiusPropNConstant`. -/
theorem crossRadius_propN_vector :
    ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
        -(crossRadiusPropNConstant / a ^ 2) *
            countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
  obtain ⟨-, h⟩ := Classical.choose_spec nuclear_form_lower
  intro Λ a ha
  obtain ⟨L₀, hL⟩ := h ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E] with y hy c hc hd
  exact (hy c hc hd).1

end ThermalCrystals.Ground
