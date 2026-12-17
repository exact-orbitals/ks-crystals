import ThermalCrystals.Ground.OneHoleFieldChart
import ThermalCrystals.Ground.OneHoleJetFieldStatements

/-! # From a weighted chart column to the masked trace

The transfer constant is chosen before the spectator observable. The application
uses the receiver-centred amplitude of the frozen one-tag chart statement.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic Transport
namespace OneHoleField

/-- A uniform chart moment of order `2*(k+3)` pays for the second trace moment.
The bound on the symbol itself is only needed at fixed cell size. -/
theorem chartTraceTransfer (hJet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ C : ℝ, 0 ≤ C → ∃ (D : ℝ) (L₀ : ℕ), 0 ≤ D ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
        let z := oneHoleMaskedTrace E c Z δ k a
        ∀ w : ColumnIndex n → ℝ, Measurable w → (∀ p, 1 ≤ w p) →
          (∃ W : ℝ, ∀ p, w p ≤ W) →
          (∫⁻ x in ball (0 : Phys) R, ∫⁻ p, ENNReal.ofReal (w p ^ (2 * (k + 3))) *
            ENNReal.ofReal (‖b (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤ ENNReal.ofReal C →
          (∫⁻ p, ENNReal.ofReal (w p ^ 2)
            ∂((columnMeasure S n).withDensity fun p => ‖z p‖ₑ ^ 2)) ≤ ENNReal.ofReal D := by
  obtain ⟨r_lift, C_K, _, _, L_jet, hr, _, _, _, _, hData⟩ := hJet M c ρ_c Z δ hc hδ k
  obtain ⟨A₀, hA₀, hReadout⟩ := oneHole_column_trace_of_radial_jet k
  let A := Real.sqrt (A₀ * C_K)
  let R := min (r_lift / 2) (oneHolePhysRadius Λ δ)
  have hR : 0 < R := lt_min (by linarith) (oneHolePhysRadius_pos Λ hδ)
  have hRlift : R < r_lift := (min_le_left _ _).trans_lt (by linarith)
  let d := 2 * k + 3
  refine ⟨R, hR, ?_⟩
  intro C hC
  obtain ⟨L_mass, hFit⟩ := chartFits_supercell Λ R
  let κ := oneHoleCuspRate Z k
  let bArea := (partialWaveArea k).toReal
  have hArea := partialWaveArea_ne_top k
  let B := bArea * Real.exp (κ * R) ^ 2 * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let V := (volume : Measure (PartialWaveSpace k)).real (ball 0 1)
  let K := 2 * B / (V * R ^ d) + 2 * A ^ 2 * R ^ 3
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hConstant : 0 ≤ 2 * (2 : ℝ) ^ 2 * K := by dsimp only [K]; positivity
  refine ⟨2 * 2 ^ 2 * K, max L_jet L_mass, hConstant, ?_⟩
  intro l hl hL E a S n b z w hw hOne hwBound hPaid
  obtain ⟨W, hW⟩ := hwBound
  obtain ⟨_, _, _, J, hJ, hRadial, hProfile, hZero, hNorm, _⟩ :=
    hData l hl ((le_max_left _ _).trans hL) E a
  let u := oneHoleMaskedLiftedProfile E c Z δ k a
  let μ := (volume : Measure (PartialWaveSpace k)).restrict (ball 0 R)
  have hProfileR : J [] =ᵐ[μ] u := by
    filter_upwards [ae_restrict_of_ae hProfile, ae_restrict_mem measurableSet_ball] with X hX hIn
    exact hX (ball_subset_ball hRlift.le hIn)
  have hLp : MemLp u 2 μ := MemLp.ae_eq hProfileR ((hJ.memLp [] (by simp)).mono_measure
    Measure.restrict_le_self)
  have hPoint := (hReadout E c hc.charge_nonneg hδ a J r_lift R C_K hRlift
    hJ hRadial hProfile hZero hNorm).1
  obtain ⟨hCont, hRep⟩ := sobolevEmbed_continuous_ae hJ (show 2 * k + 3 < 2 * (k + 4) by omega)
  have hLocal : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
      u X = hilbertRep (J []) X := by
    filter_upwards [hProfile, hRep] with X hX hY hIn
    exact (hX hIn).symm.trans hY.symm
  have hAgreement := hilbertRep_eqOn_of_continuousOn isOpen_ball hCont.continuousOn hLocal
  have hTrace : ∀ᵐ X ∂μ, ‖u X - z‖ ≤ A * ‖X‖ ^ (3 / 2 : ℝ) := by
    filter_upwards [hProfileR, ae_restrict_of_ae hRep, ae_restrict_mem measurableSet_ball]
      with X hX hY hIn
    rw [← hX, ← hY, ← hAgreement (ball_subset_ball hRlift.le hIn)]
    exact hPoint X (ball_subset_closedBall hIn)
  let q := k + 3
  refine traceMoment w hw hOne hW (a := 1) (p := 2) (q := q) (by dsimp only [q]; omega) (by omega)
    u z hR hA hB hLp hTrace ?_
  let T := spectatorMul S n (fun p => w p ^ q)
  have hSM : StronglyMeasurable (E.chartColumn c) :=
    E.chartColumn_stronglyMeasurable c
  have hChart := chartColumn_memLp_on_ball E c hR.le (hFit l hl ((le_max_right _ _).trans hL))
  have hMass := gauged_harmonic_lift_weighted_mass_le hSM (T.comp b)
    (oneHoleCuspRate_nonneg hc.charge_nonneg k) hChart k a
  change (∫⁻ X in ball (0 : PartialWaveSpace k) R,
      ‖T (oneHoleMaskedLiftedProfile E c Z δ k a X)‖ₑ ^ 2) ≤
    partialWaveArea k * ENNReal.ofReal (Real.exp (κ * R)) ^ 2 *
      ∫⁻ x in ball (0 : Phys) R, ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2 at hMass
  have hWeight (x : Phys) : ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2 =
      ∫⁻ p, ENNReal.ofReal (w p ^ (2 * (k + 3))) *
        ENNReal.ofReal (‖b (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n := by
    have hwB (p : ColumnIndex n) : |w p ^ q| ≤ W ^ q := by
      have hw0 : 0 ≤ w p := zero_le_one.trans (hOne p)
      rw [abs_of_nonneg (pow_nonneg hw0 _)]
      exact pow_le_pow_left₀ hw0 (hW p) _
    change ‖spectatorMul S n (fun p => w p ^ q) (b (E.chartColumn c x))‖ₑ ^ 2 = _
    rw [enorm_sq_spectatorMul _ (hw.pow_const q) hwB]
    apply lintegral_congr
    intro p
    change ENNReal.ofReal ((w p ^ q) ^ 2) * ‖b (E.chartColumn c x) p‖ₑ ^ 2 =
      ENNReal.ofReal (w p ^ (2 * (k + 3))) * ENNReal.ofReal (‖b (E.chartColumn c x) p‖ ^ 2)
    rw [← pow_mul, mul_comm q 2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hChartMass : (∫⁻ x in ball (0 : Phys) R, ‖(T.comp b) (E.chartColumn c x)‖ₑ ^ 2) ≤
      ENNReal.ofReal C := by
    simp_rw [hWeight]
    exact hPaid
  refine hMass.trans ((mul_le_mul' le_rfl hChartMass).trans_eq ?_)
  symm
  dsimp only [B, bArea]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hArea, ENNReal.ofReal_pow (Real.exp_pos _).le]

open SpectatorSymbol

end OneHoleField

end ThermalCrystals.Ground
