module

public import ThermalCrystals.Ground.FieldCutoffDerivative
public import ThermalCrystals.Ground.AveragedRotationCutoffForm
public import ThermalCrystals.Ground.FieldCutoffKinetic
public import ThermalCrystals.Ground.OneHoleJetTailMeasurability

/-! # Form and local kinetic energy of the cut-off trial -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting SmoothMultiplier FieldWeightedJets Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

set_option maxHeartbeats 1000000 in
/-- If the cutoff keeps half of the mass, the residual of the trace and the gradient of the cutoff
bound the spectator form of the normalized trial and its local kinetic energy. -/
theorem cutoffTrial_form_and_local_kinetic (E : GroundCell M l hl) (c : Phys)
    (η : NeutralSmear) (a D : ℝ) {T : ℝ} (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hRange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) (hOne : ∀ t ≤ 1, χ t = 1)
    {z R : ColumnSpace S n} (hR : IsOneHoleSpectatorResidual E c z R)
    {κ A J B : ℝ} (hκ : 0 < κ) (hz : κ ≤ ‖z‖) (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hRes : ‖R‖ ≤ B)
    (hKin : jetColumnKinetic S (torusBall S c (2 * D)) z ≤ ENNReal.ofReal A)
    (hGrad : let db := first (fieldCutoff_symbol_contDiff E η a D c χ hχ T)
      (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) ≤ J)
    (hGood : ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ p in {p | restoredFieldEnergy E η a D c p.2.2 ≤ T}, ‖normalizeColumn z p‖ₑ ^ 2
        ∂columnMeasure S n) :
    let u := spectatorMul S n (fun p => χ (restoredFieldEnergy E η a D c p.2.2 / T))
      (normalizeColumn z)
    let v := normalizeColumn u
    SpectatorFormDomain E (reducePosition S c) v ∧
      holeForm E (reducePosition S c) v ≤ 2 * B / κ + J / κ ^ 2 ∧
      columnKinetic S (torusBall S c (2 * D)) v ≤ ENNReal.ofReal (4 / κ ^ 2 * (A + J)) := by
  intro u v
  let F : ColumnIndex n → ℝ := fun p => restoredFieldEnergy E η a D c p.2.2
  let b := rep S _ (fieldCutoff_symbol_contDiff E η a D c χ hχ T)
  let db : FirstDerivatives S b := first (fieldCutoff_symbol_contDiff E η a D c χ hχ T)
  let raw := columnMult S b z
  have hF : Measurable F :=
    (restoredFieldEnergy_measurable E η a D c).comp (measurable_snd.comp measurable_snd)
  have hmask (q : SectorConfig n) : b q = χ (restoredFieldEnergy E η a D c q / T) :=
    fieldCutoff_rep_eq E η a D c χ hχ T q
  have hb (q : SectorConfig n) : |b q| ≤ 1 := by
    rw [hmask, abs_of_nonneg (hRange _).1]
    exact (hRange _).2
  have hbSym (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : b (q ∘ π) = b q := by
    rw [hmask, hmask, restoredFieldEnergy_comp_perm]
  obtain ⟨hhalf, _, _⟩ := normalized_field_cutoff_trial (normalizeColumn z) F hF χ
    hχ.continuous.measurable hRange hOne hT hGood
  have hhalf' : 1 / 2 ≤ ‖u‖ ^ 2 := hhalf
  have he : u = columnMult S b (normalizeColumn z) := by
    apply Lp.ext
    have hm : Measurable (fun p : ColumnIndex n => χ (F p / T)) :=
      hχ.continuous.measurable.comp (hF.div_const T)
    have hr (p : ColumnIndex n) : |χ (F p / T)| ≤ 1 := by
      rw [abs_of_nonneg (hRange _).1]
      exact (hRange _).2
    filter_upwards [spectatorMul_coe hm hr (normalizeColumn z),
      columnMult_ae b (normalizeColumn z)] with p h1 h2
    change u p = _ at h1
    rw [h1, h2, hmask]
  have he' : u = (‖z‖⁻¹ : ℝ) • raw := by
    rw [he, normalizeColumn, columnMult_real_smul_col]
  have hz₀ : 0 < ‖z‖ := hκ.trans_le hz
  have hn : ‖u‖ = ‖raw‖ / ‖z‖ := by
    rw [he', norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hraw : ‖z‖ ^ 2 / 2 ≤ ‖raw‖ ^ 2 := by
    rw [hn, div_pow] at hhalf'
    have h := (le_div_iff₀ (pow_pos hz₀ 2)).mp hhalf'
    linarith only [h]
  have huv : v = normalizeColumn raw := by
    change normalizeColumn u = normalizeColumn raw
    unfold normalizeColumn
    rw [hn, he', smul_smul, inv_div, div_eq_mul_inv, mul_comm ‖z‖, mul_assoc,
      mul_inv_cancel₀ hz₀.ne', mul_one]
  have hDerivative : (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) ≤ J := hGrad
  obtain ⟨hForm, hUpper⟩ := cutoff_holeForm_normalized_le E c hR db hbSym hb hz₀ hraw
  rw [huv]
  refine ⟨hForm, hUpper.trans ?_, ?_⟩
  · have hi : ‖z‖⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hz
    have hsq : κ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hκ.le hz 2
    have hisq : (‖z‖ ^ 2)⁻¹ ≤ (κ ^ 2)⁻¹ := inv_anti₀ (pow_pos hκ 2) hsq
    simp only [div_eq_mul_inv]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hRes (by norm_num)) hi (by positivity) (by positivity))
      (mul_le_mul hDerivative hisq (by positivity) hJ)
  · have hmass : κ ^ 2 / 2 ≤ ‖raw‖ ^ 2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hκ.le hz 2) (by norm_num)).trans hraw
    exact cutoff_local_kinetic_normalized_le (measurableSet_radialCoreBall S c (2 * D))
      db hb z (fun k σ => (hR.opDomain.memH2 k σ).memH1) hA hJ hκ hmass hKin hDerivative

end ThermalCrystals.Ground.AveragedRotation
