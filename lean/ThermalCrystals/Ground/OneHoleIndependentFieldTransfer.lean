import ThermalCrystals.Ground.OneHoleIndependentFieldStatements
import ThermalCrystals.Ground.OneHoleFieldChartTransfer

/-! # Independent chart moments on the masked trace

The chart transfer is uniform in the observation point. Translating the
integration variable then gives the patch in the coordinates used by GT.
The receiver and the configuration law stay fixed throughout.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport FieldWeightedJets

namespace OneHoleField

private theorem integral_patch_translate (v₀ : Phys) (b : ℝ) (F : Phys → ℝ) :
    (∫ v in closedBall v₀ b, F v) = ∫ v in closedBall (0 : Phys) b, F (v₀ + v) := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  refine (integral_add_left_eq_self ((closedBall v₀ b).indicator F) v₀).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hm : v₀ + v ∈ closedBall v₀ b ↔ v ∈ closedBall (0 : Phys) b := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hv : v ∈ closedBall (0 : Phys) b
  · exact (indicator_of_mem (hm.mpr hv) F).trans
      (indicator_of_mem hv (fun u => F (v₀ + u))).symm
  · exact (indicator_of_notMem (mt hm.mp hv) F).trans
      (indicator_of_notMem hv (fun u => F (v₀ + u))).symm

/-- A patch at offset `v₀` in the chart based at `c` observes the full field
at `c + v₀` on the zero-centred patch of the same radius. -/
theorem translated_field_energy {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (b : ℝ) (c v₀ : Phys)
    (X : Fin (M.q * l ^ 3) → Cell × Fin 2) :
    let S := Λ.supercell l hl
    WardShell.fieldEnergy (closedBall v₀ b) (fullSmearChart E.cell η X (toCoord S c)) =
      WardShell.fieldEnergy (closedBall 0 b) (fullSmearChart E.cell η X (toCoord S (c + v₀))) := by
  intro S
  have hAdd (x y : Phys) : toCoord S (x + y) = toCoord S x + toCoord S y :=
    (toCoordCLM S).map_add x y
  have hCoord (v : Phys) :
      toCoord S c + toCoord S (v₀ + v) = toCoord S (c + v₀) + toCoord S v := by
    rw [hAdd, hAdd, add_assoc]
  rw [fullSmearChart_energy, fullSmearChart_energy, integral_patch_translate]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact congrArg (fun p => ‖neutralField S E.cell.green η (chargeList M hl X) (toCell p)‖ ^ 2)
    (hCoord v)

/-- Read the squared amplitude under the trace density as a bound on the
translated patch under the law with the tag reinserted at the receiver. -/
theorem patch_le_trace_amplitude {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear) (b : ℝ)
    (c v₀ : Phys) (z : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    let S := Λ.supercell l hl
    let n := spectators M l
    (∫⁻ X, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ b)
        (smearChart S E.cell.green η (chargeList M hl X) (toCoord S c)))
      ∂jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) z) ≤
      ∫⁻ p, ENNReal.ofReal (amplitude E η b c (c + v₀) p ^ 2)
        ∂((columnMeasure S n).withDensity fun p => ‖z p‖ₑ ^ 2) := by
  intro S n
  let ν := (columnMeasure S n).withDensity fun p => ‖z p‖ₑ ^ 2
  have hLaw : (∫⁻ X, ENNReal.ofReal (oneHolePatchWeight E η b (c + v₀) X)
      ∂ν.map (joined M hl c)) =
      ∫⁻ p, ENNReal.ofReal (amplitude E η b c (c + v₀) p ^ 2) ∂ν := by
    rw [lintegral_map (continuous_patch E η b (c + v₀)).measurable.ennreal_ofReal
      (measurable_joined M hl c)]
    apply lintegral_congr
    intro p
    exact congrArg ENNReal.ofReal (amplitude_sq E η b c (c + v₀) p).symm
  change (∫⁻ X, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ b)
      (fullSmearChart E.cell η X (toCoord S c))) ∂ν.map (joined M hl c)) ≤ _
  refine le_trans (lintegral_mono ?_) (le_of_eq hLaw)
  intro X
  refine ENNReal.ofReal_le_ofReal ?_
  exact (translated_field_energy E η b c v₀ X).le.trans
    (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))

end OneHoleField

open OneHoleField

/-- The independent chart moment at order `k + 3` and the slim jet suffice
for the small-smear field estimate, with all the input geometry unchanged. -/
theorem oneHole_restored_field_small_smear_holds
    (hJet : oneHole_trace_jet_statement)
    (hChart : oneHole_independent_chart_weighted_mass_statement) :
    oneHole_restored_field_small_smear_statement := by
  intro Λ M c ρ_c Z δ hc hδ k r_cap hcap
  obtain ⟨R, hR, transfer⟩ := chartTraceTransfer hJet M c hc hδ k
  obtain ⟨η, δ_sm, r_η, b, hη, hsm, hsep, hρ, hb, hsmall, hfit, hr, mass⟩ :=
    hChart M c ρ_c Z δ hc hδ (k + 3) r_cap hcap
  obtain ⟨C, L₁, hC, paid⟩ := mass R hR
  obtain ⟨D, L₂, hD, bound⟩ := transfer C hC
  refine ⟨η, δ_sm, r_η, b, D, max L₁ L₂, hη, hsm, hsep, hρ, hb, hsmall, hfit, hr, hD, ?_⟩
  intro l hl hL E a S z v₀
  let y := c + v₀
  obtain ⟨hw, hOne, hB⟩ := amplitude_bounds E η b c y
  refine (patch_le_trace_amplitude E η b c v₀ z).trans
    (bound l hl ((le_max_right _ _).trans hL) E a (amplitude E η b c y) hw hOne hB ?_)
  have hPower (p : ColumnIndex (spectators M l)) :
      amplitude E η b c y p ^ (2 * (k + 3)) =
        oneHolePatchWeight E η b y (joined M hl c p) ^ (k + 3) := by
    rw [pow_mul, amplitude_sq]
  refine le_trans (le_of_eq ?_) (paid l hl ((le_max_left _ _).trans hL) E y)
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  let mask := oneHoleSmoothMask S (spectators M l) (cellPoint S c) (δ / (l : ℝ))
  exact congrArg (fun r => ENNReal.ofReal r *
    ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)) (hPower p)

end ThermalCrystals.Ground
