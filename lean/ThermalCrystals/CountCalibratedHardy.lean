module

public import ThermalCrystals.CountCalibratedSelf
public import ThermalCrystals.SectorGradientH1
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.CountNuclearLoss

/-! # Hardy's inequality for the loss of nuclear attraction

Spreading the inside electrons lowers their attraction to nearby nuclei. On the support of the
cutoff this loss is at most the Coulomb field of the nuclei truncated at the radius `W r`, summed
over the inside electrons. By Hardy's inequality the expectation of that field is at most half of
the inside kinetic energy plus a constant times `K p`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped ENNReal

namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding

variable {Λ : Lattice}

/-! ### The loss is nonnegative away from the nuclei -/

theorem toCell_neg_intCast (m : Fin 3 → ℤ) : toCell (-fun i => (m i : ℝ)) = 0 := by
  funext i
  change (((-(m i : ℝ)) : ℝ) : UnitAddCircle) = 0
  rw [← Int.cast_neg]
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨-(m i), by simp⟩

/-- Off the pole, the periodized point-minus-smear kernel is nonnegative. -/
theorem greenPeriodize_pointShort_nonneg (S : Lattice) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) {θ : Cell} (hθ : θ ≠ 0) :
    0 ≤ greenPeriodize S (pointShort ρ) θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  rw [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  refine tsum_nonneg fun m => ?_
  show 0 ≤ pointShort ρ (fromCoord S (x + fun i => (m i : ℝ)))
  refine (pointShort_bounds hρ ?_).1
  intro h0
  apply hθ
  have hx : x + (fun i => (m i : ℝ)) = 0 := by
    have := congrArg (toCoord S) h0
    rw [toCoord_fromCoord] at this
    rw [this]
    simp only [toCoord]
    exact Matrix.mulVec_zero S.A⁻¹
  have : x = -fun i => (m i : ℝ) := eq_neg_of_add_eq_zero_left hx
  rw [this]
  exact toCell_neg_intCast m

/-- Under the law of the Gibbs state, one electron avoids a given point of the cell almost
surely. -/
theorem GibbsCell.ae_coord_ne {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (i : Fin (M.q*l^3)) (c : Cell) :
    ∀ᵐ x ∂B.configurationLaw, (x i).1 ≠ c := by
  have hns : NullSingletonClass (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ))) :=
    Measure.IsAddHaarMeasure.nullSingletonClass _
  have h0 : ∀ᵐ θ ∂μcell, θ ≠ c := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    unfold μcell
    exact measure_singleton c
  let S := Λ.supercell l hl
  have q1 : QuasiMeasurePreserving (fun y : Cell × Fin 2 => y.1) (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable,
      (Measure.quasiMeasurePreserving_fst (μ := cellMeasure S) (ν := Measure.count)).absolutelyContinuous.trans
        Measure.smul_absolutelyContinuous⟩
  have q := q1.comp (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure S) i)
  exact B.configurationLaw_ac.ae_le (q.ae h0)

/-- The loss of nuclear attraction, times the square of the cutoff, is almost surely nonnegative.
-/
theorem ReplacementTrial.nuclear_nonneg_ae {M : NeutralMotif Λ} {β W : ℝ} {D : CountWindow M β W}
    (tr : ReplacementTrial D) : ∀ᵐ x ∂D.ν, 0 ≤ tr.nuclear x := by
  classical
  let _ := M.fintypeSite
  have hall : ∀ᵐ x ∂D.ν, ∀ i : Fin D.N, ∀ j : Fin 3 → Fin D.l, ∀ s : M.Site,
      (x i).1 ≠ nucleusCell M D.l D.hl j s := by
    simp only [ae_all_iff]
    intro i j s
    exact D.B.ae_coord_ne i _
  filter_upwards [hall] with x hx
  refine mul_nonneg (sq_nonneg _) ?_
  unfold nuclearShortLoss
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => ?_
  refine mul_nonneg (M.charge_pos s).le ?_
  exact greenPeriodize_pointShort_nonneg _ (tr.smear x i hi) (sub_ne_zero.mpr (hx i j s))

/-! ### The loss and the truncated nuclear field -/

section Parts
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- The truncated nuclear field of radius `W r`, summed over the inside electrons, times the
square of the cutoff. -/
def CalibratedWindow.insideNuclearField {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) : ℝ :=
  (w.D.cutoff x)^2 * ∑ i ∈ w.D.inside x, nuclearTruncField M w.D.l w.D.hl (W*w.D.r) (x i).1

/-- In every calibrated window the expectation of `insideNuclearField` is at most half of the inside
kinetic energy plus `CH(A, r) K p`, with `CH(A, r) ≥ 0`. -/
def CalibratedPoleHardy (CH : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, 0 ≤ CH w.D.A w.D.r ∧
    (∫⁻ x, ENNReal.ofReal (w.insideNuclearField x) ∂w.D.ν) ≤
      ENNReal.ofReal (w.D.insideKinetic/2 + CH w.D.A w.D.r * w.D.K * w.D.p)

end Parts

/-- The estimate of the loss of nuclear attraction, from Hardy's inequality for the truncated
nuclear field. -/
theorem calibratedHardyLoss_of_poleHardy {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    {CH : ℝ → ℝ → ℝ} (core : CalibratedPoleHardy d M β CH) : CalibratedHardyLoss d M β CH := by
  intro w
  obtain ⟨hCH, hle⟩ := core w
  have dom (x : SectorConfig w.D.N) : w.trial.nuclear x ≤ w.insideNuclearField x := by
    by_cases hg : w.D.cutoff x = 0
    · simp [ReplacementTrial.nuclear, CalibratedWindow.insideNuclearField, hg]
    · exact mul_le_mul_of_nonneg_left (calibrated_nuclearShortLoss_le_nuclearTruncField w x hg) (sq_nonneg _)
  have nn := w.trial.nuclear_nonneg_ae
  have meas : AEStronglyMeasurable w.trial.nuclear w.D.ν := w.measurable_nuclear.aestronglyMeasurable
  have hrhs : 0 ≤ w.D.insideKinetic/2 + CH w.D.A w.D.r * w.D.K * w.D.p := by
    have hK : 0 ≤ w.D.K := by linarith [w.D.hK]
    have hp : 0 ≤ w.D.p := integral_nonneg fun x => sq_nonneg _
    have : 0 ≤ w.D.insideKinetic :=
      tsum_nonneg fun n => mul_nonneg (canonicalGibbs_pos _ n).le (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
          mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)))
    positivity
  have hlin : (∫⁻ x, ENNReal.ofReal (w.trial.nuclear x) ∂w.D.ν) ≤
      ENNReal.ofReal (w.D.insideKinetic/2 + CH w.D.A w.D.r * w.D.K * w.D.p) :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (dom x)).trans hle
  have hint : Integrable w.trial.nuclear w.D.ν := by
    refine ⟨meas, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt ?_ (hlin.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_mono_ae ?_
    filter_upwards [nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn meas]
  calc (∫⁻ x, ENNReal.ofReal (w.trial.nuclear x) ∂w.D.ν).toReal
      ≤ (ENNReal.ofReal (w.D.insideKinetic/2 + CH w.D.A w.D.r * w.D.K * w.D.p)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = _ := ENNReal.toReal_ofReal hrhs

end ThermalCrystals.Interacting
