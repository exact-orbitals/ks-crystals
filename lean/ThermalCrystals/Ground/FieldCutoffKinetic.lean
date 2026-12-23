module

public import ThermalCrystals.Ground.LocalKineticEnergy
public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.L2Norm

/-! # Local kinetic energy of a cut-off column -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting SmoothMultiplier LocalEnergy FieldWeightedJets Transport


private theorem sector_cutoff_local_kinetic {S : Lattice} {n : ℕ} {U : Set Cell}
    (hU : MeasurableSet U) {b : Rep n} (db : FirstDerivatives S b) (hb : ∀ q, |b q| ≤ 1)
    (w : SpaceSpinL2 S n) (hw : sectorMemH1 S w) :
    localKinetic S U (mult S b w) ≤
      2 * localKinetic S U w + 2 * ENNReal.ofReal (∑ i, ∑ j, ‖mult S (db.d i j) w‖ ^ 2) := by
  have row (i : Fin n) (j : Fin 3) :
      let μ := (fermionConfigMeasure S n).restrict {q : SectorConfig n | (q i).1 ∈ U}
      (∫⁻ q, ENNReal.ofReal (‖hardySectorGradient S (mult S b w) i j q‖ ^ 2) ∂μ) ≤
        2 * (∫⁻ q, ENNReal.ofReal (‖hardySectorGradient S w i j q‖ ^ 2) ∂μ) +
          2 * ENNReal.ofReal (‖mult S (db.d i j) w‖ ^ 2) := by
    intro μ
    let v := hardySectorGradient S w i j
    let A := mult S (db.d i j) w
    let B := mult S b v
    rw [(db.mult_H1 w hw).2 i j]
    change (∫⁻ q, ENNReal.ofReal (‖(A + B) q‖ ^ 2) ∂μ) ≤ _
    have hμ : μ ≤ fermionConfigMeasure S n := Measure.restrict_le_self
    have hAE : ∀ᵐ q ∂μ, ‖(A + B) q‖ ^ 2 ≤ 2 * ‖v q‖ ^ 2 + 2 * ‖A q‖ ^ 2 := by
      filter_upwards [(ae_mono hμ (Lp.coeFn_add A B)), (ae_mono hμ (mult_ae S b v))]
        with q hAdd hB
      have hcontract : ‖B q‖ ≤ ‖v q‖ := by
        rw [hB, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb q)
      have htriangle : ‖(A + B) q‖ ≤ ‖A q‖ + ‖v q‖ := by
        rw [hAdd]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hcontract)
      exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
        (by nlinarith [sq_nonneg (‖A q‖ - ‖v q‖)])
    have hv : Measurable (fun q => ENNReal.ofReal (‖v q‖ ^ 2)) :=
      ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal
    calc
      _ ≤ ∫⁻ q, 2 * ENNReal.ofReal (‖v q‖ ^ 2) + 2 * ENNReal.ofReal (‖A q‖ ^ 2) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hAE] with q hq
        have h := ENNReal.ofReal_le_ofReal hq
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖v q‖ ^ 2)
          (by positivity : 0 ≤ 2 * ‖A q‖ ^ 2)] at h
        simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
        exact h
      _ = 2 * (∫⁻ q, ENNReal.ofReal (‖v q‖ ^ 2) ∂μ) +
          2 * (∫⁻ q, ENNReal.ofReal (‖A q‖ ^ 2) ∂μ) := by
        have hmv : Measurable (fun q : SectorConfig n => (2 : ℝ≥0∞) * ENNReal.ofReal (‖v q‖ ^ 2)) :=
          measurable_const.mul hv
        rw [lintegral_add_left hmv, lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by
        rw [← lintegral_ofReal_norm_sq_Lp A]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono' hμ le_rfl))
  let J (i : Fin n) (j : Fin 3) := ‖mult S (db.d i j) w‖ ^ 2
  have hJ : ENNReal.ofReal (∑ i, ∑ j, J i j) = ∑ i, ∑ j, ENNReal.ofReal (J i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ =>
      ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)
  rw [localKinetic_eq_sum S hU, localKinetic_eq_sum S hU]
  change _ ≤ 2 * _ + 2 * ENNReal.ofReal (∑ i, ∑ j, J i j)
  rw [hJ]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => row i j

set_option maxHeartbeats 800000 in
/-- The kinetic energy of `b * z` in a window is at most twice the kinetic energy of `z` in the
window plus twice the squared gradient of `b` integrated against `z`. -/
theorem cutoff_local_kinetic_le {S : Lattice} {n : ℕ} {U : Set Cell}
    (hU : MeasurableSet U) {b : Rep n} (db : FirstDerivatives S b) (hb : ∀ q, |b q| ≤ 1)
    (z : ColumnSpace S n) (hz : ∀ k σ, sectorMemH1 S (columnSlice z k σ)) :
    jetColumnKinetic S U (columnMult S b z) ≤ 2 * jetColumnKinetic S U z +
      2 * ENNReal.ofReal (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) := by
  let J (k : ℕ) := ∑ σ : Fin 2, ∑ i, ∑ j, ‖mult S (db.d i j) (columnSlice z k σ)‖ ^ 2
  have hJ : HasSum J (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) := by
    have h := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
      hasSum_norm_sq_columnSlice (columnMult S (db.d i j) z)
    refine h.congr_fun fun k => ?_
    simp only [columnSlice_columnMult, J]
    symm
    calc
      _ = ∑ i, ∑ σ : Fin 2, ∑ j, ‖mult S (db.d i j) (columnSlice z k σ)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hJ₀ k : 0 ≤ J k := by dsimp only [J]; positivity
  have hsector k :
      (∑ σ : Fin 2, localKinetic S U (columnSlice (columnMult S b z) k σ)) ≤
        2 * (∑ σ : Fin 2, localKinetic S U (columnSlice z k σ)) + 2 * ENNReal.ofReal (J k) := by
    have hJsum : ENNReal.ofReal (J k) =
        ∑ σ : Fin 2, ENNReal.ofReal (∑ i, ∑ j, ‖mult S (db.d i j) (columnSlice z k σ)‖ ^ 2) :=
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)
    rw [hJsum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, columnSlice_columnMult]
    exact Finset.sum_le_sum fun σ _ => sector_cutoff_local_kinetic hU db hb _ (hz k σ)
  unfold jetColumnKinetic
  refine (tsum_le_tsum hsector).trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg hJ₀ hJ.summable, hJ.tsum_eq]

/-- The same bound for the normalized column when the cutoff keeps half of the mass. -/
theorem cutoff_local_kinetic_normalized_le {S : Lattice} {n : ℕ} {U : Set Cell}
    (hU : MeasurableSet U) {b : Rep n} (db : FirstDerivatives S b) (hb : ∀ q, |b q| ≤ 1)
    (z : ColumnSpace S n) (hz : ∀ k σ, sectorMemH1 S (columnSlice z k σ))
    {A B κ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hmass : κ ^ 2 / 2 ≤ ‖columnMult S b z‖ ^ 2)
    (hBudget : jetColumnKinetic S U z ≤ ENNReal.ofReal A)
    (hGrad : (∑ i, ∑ j, ‖columnMult S (db.d i j) z‖ ^ 2) ≤ B) :
    jetColumnKinetic S U (normalizeColumn (columnMult S b z)) ≤
      ENNReal.ofReal (4 / κ ^ 2 * (A + B)) := by
  let u := columnMult S b z
  have hu k σ : sectorMemH1 S (columnSlice u k σ) := by
    rw [show u = columnMult S b z from rfl, columnSlice_columnMult]
    exact (db.mult_H1 _ (hz k σ)).1
  have hBound := (cutoff_local_kinetic_le hU db hb z hz).trans
    (add_le_add (mul_le_mul' le_rfl hBudget)
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hGrad)))
  have hm : ‖u‖⁻¹ ^ 2 ≤ 2 / κ ^ 2 := by
    rw [inv_pow, inv_eq_one_div, show 2 / κ ^ 2 = 1 / (κ ^ 2 / 2) by ring]
    exact one_div_le_one_div_of_le (by positivity) hmass
  change jetColumnKinetic S U (normalizeColumn u) ≤ _
  rw [normalizeColumn, jetColumnKinetic_smul_real _ _ hu]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hm) hBound).trans_eq ?_
  rw [← mul_add, ← ENNReal.ofReal_add hA hB,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / κ ^ 2)]
  congr 1
  ring

end ThermalCrystals.Ground.AveragedRotation
