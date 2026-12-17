import ThermalCrystals.Ground.OneHoleP4OccupiedPayment
import ThermalCrystals.Ground.OneHoleSignedReceiverField

/-! # Integrating the signed receiver bound and applying occupied IMS

The remaining geometric input is the tag–spectator disintegration of the
actual localized state. This interface specifies its two form identities and
keeps the signed field and the enlarged count on that same section. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol

/-- The signed electron-only field expectation evaluated on a section
with fixed tag. The source list includes the removed tag exactly once. -/
def tagSectionElectronPairing {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear) (y z u : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  let S := Λ.supercell l hl
  ∫ p, ⟪neutralField S E.cell.green η
    ((List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1)) ++ [((-1 : ℝ), greenProjection S y)])
    (greenProjection S z), u⟫_ℝ * ‖v p‖ ^ 2 ∂columnMeasure S (spectators M l)

/-- Integrate the physical receiver estimate on the tag ball. The form
and pole terms in this inequality are deliberately on the original
section, not on the displaced packet receivers. -/
theorem signedReceiver_integrated_on_tagBall {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (t : ℝ) (ht : 0 ≤ t) :
    ∃ a > (0 : ℝ), ∃ Rₚ R' : ℝ, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ),
      0 ≤ Rₚ ∧ ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (z u : Phys), ‖u‖ ≤ 1 →
      let S := Λ.supercell l hl;
      let ν := (volume : Measure Phys).restrict (closedBall z t);
      ∀ v : Phys → ColumnSpace S (spectators M l),
      (∀ᵐ y ∂ν, SpectatorFormDomain E (greenProjection S y) (v y)) →
      Integrable (fun y => tagSectionElectronPairing E η y z u (v y)) ν →
      Integrable (fun y => E.spectatorForm (greenProjection S y) (v y)) ν →
      Integrable (fun y => nuclearTruncField M l hl Rₚ (greenProjection S y) * ‖v y‖ ^ 2) ν →
      Integrable (fun y => countForm (radialCoreBall S z R') (v y)) ν →
      a * (∫ y, tagSectionElectronPairing E η y z u (v y) ∂ν) ≤
        (∫ y, E.spectatorForm (greenProjection S y) (v y) ∂ν) +
        (∫ y, nuclearTruncField M l hl Rₚ (greenProjection S y) * ‖v y‖ ^ 2 ∂ν) +
        K * ∫ y, countForm (radialCoreBall S z R') (v y) ∂ν := by
  obtain ⟨a, ha, Rₚ, R', L₀, K, hK, hpoint⟩ := signedReceiver_fullElectronField_le M η hη t ht
  -- The field is zero for a nonpositive truncation radius, so one may use
  -- its positive part without changing the payment.
  let P := max Rₚ 0
  have hP : ∀ l hl θ, nuclearTruncField M l hl Rₚ θ = nuclearTruncField M l hl P θ := by
    intro l hl θ
    rcases le_total 0 Rₚ with h | h
    · rw [show P = Rₚ from max_eq_left h]
    · have hf {R : ℝ} (hR : R ≤ 0) : truncCoulomb R = fun _ => 0 := by
        funext y
        rw [truncCoulomb, ite_eq_right (not_lt_of_ge (hR.trans (norm_nonneg _)))]
      simp only [nuclearTruncField, show P = 0 from max_eq_right h, hf h, hf le_rfl]
  refine ⟨a, ha, P, R', L₀, K, hK, le_max_right _ _, ?_⟩
  intro l hl hL E z u hu S ν v hv hF hS hp hct
  have hsupp : ∀ᵐ y ∂ν, y ∈ closedBall z t :=
    ae_restrict_mem measurableSet_closedBall
  have hb := ae_restrict_of_ae (hpoint l hl hL E) (s := closedBall z t)
  have he : ∀ᵐ y ∂ν,
      a * tagSectionElectronPairing E η y z u (v y) ≤
        E.spectatorForm (greenProjection S y) (v y) +
        nuclearTruncField M l hl P (greenProjection S y) * ‖v y‖ ^ 2 +
        K * countForm (radialCoreBall S z R') (v y) := by
    filter_upwards [hsupp, hv, hb] with y hy hd hy'
    have hdist : ‖z-y‖ ≤ t := by
      rw [norm_sub_rev]
      exact by simpa only [mem_closedBall, dist_eq_norm] using hy
    have H := hy' z hdist (v y) hd u hu
    change a * tagSectionElectronPairing E η y z u (v y) ≤
      E.spectatorForm (greenProjection S y) (v y) +
        nuclearTruncField M l hl Rₚ (greenProjection S y) * ‖v y‖ ^ 2 +
        K * countForm (radialCoreBall S z R') (v y) at H
    rw [hP] at H
    exact H
  have hsum : Integrable (fun y => E.spectatorForm (greenProjection S y) (v y) +
      nuclearTruncField M l hl P (greenProjection S y) * ‖v y‖ ^ 2) ν := hS.add hp
  have H := integral_mono_ae (hF.const_mul a) (hsum.add (hct.const_mul K)) he
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hsum (hct.const_mul K),
    integral_add hS hp, integral_const_mul] at H
  exact H


end ThermalCrystals.Ground
