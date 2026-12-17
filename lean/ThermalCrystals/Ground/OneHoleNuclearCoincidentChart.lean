import ThermalCrystals.Ground.OneHoleNuclearTraceInputs
import ThermalCrystals.Ground.OneHoleNuclearHoleJet
import ThermalCrystals.Ground.OneHoleGlueAdapter
import ThermalCrystals.Ground.OneHoleNuclearOffCentreGeometry

/-!
# The coincident nuclear chart of the one-hole trace

If the chart centre equals the hole centre, the cutoff Fourier coefficients and the weighted
slice jet both vanish. The strict mask margin gives a zero jet on a neighbourhood of the
closed chart, including at the equality case of the frozen radius constraint.
-/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary

private theorem oneHoleNuclear_cutoff_coeff_zero_of_hole {S : Lattice} {n m : ℕ}
    (hn : n = m + 1) {c : Phys} {r r₀ : ℝ} (hr₀ : 0 < r₀) {v : ColumnSpace S n}
    (hr : 2 * r₀ ≤ r) (hv : Transport.HasHole S c r v) (i : Fin 3 → ℤ) :
    Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ c) v i = 0 := by
  unfold Transport.columnSpectatorCoeff
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(ae_cellMeasure_iff S).mp (oneHoleNuclear_singleSelection_zero_on_hole hn hv)]
    with θ hθ
  by_cases hχ : Transport.nucleusCutoff S hr₀ c θ = 0
  · simp [hχ]
  obtain ⟨x, hx, rfl⟩ := Transport.support_nucleusCutoff_subset hr₀ S c hχ
  have hmem : Transport.cellPoint S x ∈ radialCoreBall S c r :=
    ⟨x, closedBall_subset_closedBall hr (ball_subset_closedBall hx), rfl⟩
  have hscale : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
    have hnpos : 0 < n := by omega
    have hnpos' : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact_mod_cast (Real.sqrt_pos.mpr hnpos').ne'
  have hF : Transport.columnFirstSpectator S hn v (Transport.cellPoint S x) = 0 := by
    have hscaled : ((Real.sqrt n : ℝ) : ℂ) •
        Transport.columnFirstSpectator S hn v (Transport.cellPoint S x) = 0 :=
      (singleSelection_eq_sqrt_smul_columnFirstSpectator S hn v (Transport.cellPoint S x)).symm.trans
        (hθ hmem)
    exact (smul_eq_zero.mp hscaled).resolve_left hscale
  simp [hF]

/-- The two analytic outputs of Statement (4) are zero whenever the chart and the hole
have the same projected centre, even for different physical representatives. -/
theorem oneHoleNuclear_projected_coincident_chart {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c y : Phys) (Z : ℝ) {δ r₀ : ℝ}
    (hy : greenProjection (Λ.supercell l hl) c = greenProjection (Λ.supercell l hl) y)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hr : 2 * r₀ ≤ oneHolePhysRadius Λ δ)
    (k : ℕ) (a : Fin (2 * k + 1)) (hn : spectators M l = (spectators M l - 1) + 1) :
    let S := Λ.supercell l hl
    let z := oneHoleMaskedTrace E c Z δ k a
    let f := Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ y) z
    (Summable fun i => physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖f i‖ ^ 2) ∧
      (spectators M l : ℝ) * physicalSpectatorSobolevNormSq S (7 / 4 : ℝ) f ≤ 0 ∧
      OneHoleNuclearSliceJetBound S hn 1 y r₀ 0 z := by
  obtain ⟨r, hr', hv⟩ := oneHoleNuclear_maskedTrace_hole_margin E c Z hδ hr k a
  have hv' : Transport.HasHole (Λ.supercell l hl) y r (oneHoleMaskedTrace E c Z δ k a) := by
    unfold Transport.HasHole at hv ⊢
    rw [← oneHoleNuclear_projected_ball_eq_of_projection_eq _ r hy]
    exact hv
  have hz := oneHoleNuclear_cutoff_coeff_zero_of_hole hn hr₀ hr'.le hv'
  dsimp only
  refine ⟨?_, ?_, oneHoleNuclear_zero_jet_of_open_hole hn hr' hv'⟩
  · simp [hz]
  · simp [physicalSpectatorSobolevNormSq, hz]

end ThermalCrystals.Ground
