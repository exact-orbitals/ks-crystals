import ThermalCrystals.Ground.GDGTInputs
import ThermalCrystals.Ground.MaskedJetPatchWeightedKinetic
import ThermalCrystals.Ground.TransportChart

/-!
# A weighted sector-gradient bound at the prescribed nuclear radius

The all-order independent chart estimate accepts the desired radius directly.
The nuclear caller can therefore use the same ball for the rest count and
for the kinetic restriction. Identifying the selected weak derivatives with
the sector gradients is a separate statement.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport FieldWeightedJets OneHoleField

/-- Read the field on a prescribed patch of radius b, for the specified
smear. The observation point is free after the threshold. -/
theorem cfinalGD_field_on_prescribed_patch (hJet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ)
    (η : NeutralSmear) {δ_sm r : ℝ} (hη : GreenSmear r η.profile) (hsm : 0 < δ_sm)
    (hsep : ∀ m : Fin 3 → ℤ, m ≠ 0 → 8 * δ_sm < ‖fromCoord Λ (fun i => (m i : ℝ))‖)
    (hr : 2 * r ≤ δ_sm) (b : ℝ) :
    ∃ (F : ℝ) (L : ℕ), 0 ≤ F ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
        let S := Λ.supercell l hl
        let z := oneHoleMaskedTrace E c Z δ k a
        ∀ v₀ : Phys,
          (∫⁻ X, ENNReal.ofReal (WardShell.fieldEnergy (closedBall v₀ b)
              (smearChart S E.cell.green η (chargeList M hl X) (toCoord S c)))
            ∂jetTagConfigLaw S (particles_succ M hl) (cellPoint S c) z) ≤ ENNReal.ofReal F := by
  obtain ⟨R, _, transfer⟩ := chartTraceTransfer hJet M c hc hδ k
  obtain ⟨C, hC, L₁, paid⟩ :=
    oneHole_even_independent_chart (k + 3) M η hη hsm hsep hr b R
  obtain ⟨F, L₂, hF, bound⟩ := transfer C hC
  refine ⟨F, max L₁ L₂, hF, ?_⟩
  intro l hl hL E a S z v₀
  let y := c + v₀
  obtain ⟨hw, hOne, hB⟩ := amplitude_bounds E η b c y
  refine (patch_le_trace_amplitude E η b c v₀ z).trans
    (bound l hl (le_of_max_le_right hL) E a (amplitude E η b c y) hw hOne hB ?_)
  have hPower (p : ColumnIndex (spectators M l)) :
      amplitude E η b c y p ^ (2 * (k + 3)) =
        oneHolePatchWeight E η b y (joined M hl c p) ^ (k + 3) := by
    rw [pow_mul, amplitude_sq]
  refine le_trans (le_of_eq ?_) (paid l hl ((le_max_left _ _).trans hL) E c y (δ / (l : ℝ)))
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  let mask := oneHoleSmoothMask S (spectators M l) (cellPoint S c) (δ / (l : ℝ))
  exact congrArg (fun r => ENNReal.ofReal r *
    ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)) (hPower p)

/-- The second output, with its multiplicity and physical measure unchanged. -/
noncomputable def cfinalGD_sector_patch_energy (S : Lattice) {n : ℕ}
    (y : Phys) (b : ℝ) (z : ColumnSpace S n) : ℝ≥0∞ :=
  let U := radialCoreBall S y b
  (∑' j : ℕ, ∑ σ : Fin 2,
    ∫⁻ q, ENNReal.ofReal
        ((1 + taggedCount U q) *
          ∑ i : Fin n,
            U.indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S (columnSlice z j σ) i d q‖ ^ 2)
      ∂fermionConfigMeasure S n)

/-- The weighted kinetic conclusion at b = 2r₀ on the original masked
trace. No new sequence, nuclear centre, or angular component is selected. -/
theorem cfinalGD_nuclear_weighted_sector_bound
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hfitHole : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ) :
    ∃ (W : ℝ) (L : ℕ), 0 ≤ W ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1))
        (y : Phys),
        let S := Λ.supercell l hl
        let z := oneHoleMaskedTrace E c Z δ k a
        ChartFits S (2 * r₀) ∧ SpectatorOperatorDomain E (cellPoint S c) z ∧
        cfinalGD_sector_patch_energy S y (2 * r₀) z ≤ ENNReal.ofReal W := by
  let b := 2 * r₀
  have hb : 0 < b := mul_pos (by norm_num) hr₀
  obtain ⟨η, δ_sm, r, _, _, hη, hsm, hsep, h2r, _, _, _, hr, _, _, _⟩ :=
    oneHole_ground_patch_energy_first_moment M hδ (show 0 < b / 4 by positivity)
  have h4r : 4 * r ≤ b := by linarith
  obtain ⟨F, L₁, hF, hfield⟩ :=
    cfinalGD_field_on_prescribed_patch hJet M c hc hδ k η hη hsm hsep h2r b
  have hfld : oneHole_restored_field_small_smear_statement :=
    oneHole_restored_field_of_even_patch hJet
  have h2 : oneHole_lifted_regularity_and_residual_statement :=
    oneHole_lifted_regularity_and_residual_of_slim_jet_and_physical_estimates
      hJet hRes (cfinalGD_traceField_of_smallSmear hfld)
  obtain ⟨K, B, L₀, hB, hmain, hcnt⟩ := cfinalGD_patchData_of_oneHole h2 M c ρ_c Z δ hc hδ k
  obtain ⟨C_cnt, hCc, hcount⟩ := hcnt b hb
  obtain ⟨W, hW, hkin⟩ := column_patch_weighted_kinetic_le M η hη hsm hsep h2r hb h4r
    (Real.sqrt K) B F C_cnt (Real.sqrt_nonneg _) hB hF hCc
  obtain ⟨L₂, hfit⟩ := chartFits_supercell Λ (8 * b)
  refine ⟨W, max (max L₀ L₁) L₂, hW, fun l hl hL E a y => ?_⟩
  have hL₀ := le_of_max_le_left (le_of_max_le_left hL)
  have hL₁ := le_of_max_le_right (le_of_max_le_left hL)
  obtain ⟨⟨R_z, hR, hRle⟩, hz⟩ := hmain l hl hL₀ E a
  have hpatch : JetPatchMomentInputs M η r E c b (Real.sqrt K) B F C_cnt
      (oneHoleMaskedTrace E c Z δ k a) :=
    ⟨(isHoleSpectatorResidual_of_oneHole hR).opDomain,
      jetHasHole_mono hfitHole (hasHole_oneHoleMaskedTrace E c Z hδ k a),
      Real.le_sqrt_of_sq_le hz, ⟨R_z, isHoleSpectatorResidual_of_oneHole hR, hRle⟩,
      fun v₀ => hfield l hl hL₁ E a v₀, fun p y₀ => hcount l hl hL₀ E a p y₀⟩
  have hwide := hfit l hl (le_of_max_le_right hL)
  exact ⟨chartFits_mono hwide (show b ≤ 8 * b by linarith), hpatch.opDomain,
    (hkin l hl E c y _ hwide hpatch).2⟩

end ThermalCrystals.Ground
