import ThermalCrystals.Ground.SelectionTools
import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar

/-! Selection on one receiver test set before taking any trace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- Testing on any fixed receiver ball, or any measurable subset of the chart,
uses only single selection. The weight cancels the second gauge exactly. -/
theorem ae_selection_integral (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ σ δ : ℝ)
    (hζ : 0 ≤ ζ) (hσ : 0 < σ) (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2)
    {b : ℝ} (hfit : ‖toCoordCLM S‖ * b < 1 / 2)
    (hh : ∀ y : Phys, ‖y‖ < b →
      holeFactor (cellPoint S c) (σ / (l : ℝ)) (cellPoint S (R + y)) = 1)
    (d : ℕ) (a : Fin (2 * d + 1)) {U : Set Phys} (hU : MeasurableSet U)
    (hsub : U ⊆ ball (0 : Phys) b) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), ‖X‖ < b →
      (∫ u in U, Real.exp (ζ * ‖u‖) •
        selA S (spectators_eq_succ hN) (E.twoHolePhysicalSmoothMask c R δ)
          (oneHoleMaskedLiftedProfile E c Z σ d a X) (cellPoint S (R + u))) =
      ∫ u in U, E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleLiftedMode hN c R Z ζ d a (X, u)) := by
  let A := E.twoHolePhysicalSmoothMask c R δ
  let hn := spectators_eq_succ (Λ := Λ) (M := M) (l := l) hN
  let cc := cellPoint S c
  let t := σ / (l : ℝ)
  have ht : 0 < t := div_pos hσ (by exact_mod_cast (show 0 < l by omega))
  have hscale : 64 * t ^ 2 ≤ 40 * (δ / (l : ℝ)) ^ 2 := by
    simp only [t, div_pow]
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hσδ (by positivity)
  have absorb (w) : A (oneHoleMask' S (M.q*l^3-2) cc t w) = A w :=
    (oneHoleMask'_twoHoleSmoothMask_comm S _ cc cc (cellPoint S R) t (δ / (l : ℝ)) w).symm.trans
      (oneHoleMask'_twoHoleSmoothMask_absorb S _ cc (cellPoint S R) ht hscale w)
  have hD := hsub.trans (ball_subset_chartDisp S R hfit)
  have hUfin : (volume : Measure Phys) U ≠ ∞ :=
    ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hfin : (volume : Measure Phys).restrict (chartDisp S R) U ≠ ∞ :=
    ne_top_of_le_ne_top hUfin
      (Measure.le_iff'.1 Measure.restrict_le_self U)
  let φ := fun y : Phys => (Real.exp (ζ * min ‖y‖ b) : ℂ)
  have hm : AEStronglyMeasurable φ volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.min continuous_const)))).aestronglyMeasurable
  have hφ (y) : ‖φ y‖ ≤ Real.exp (ζ * b) := by
    rw [show φ y = (Real.exp (ζ * min ‖y‖ b) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hζ)
  filter_upwards [E.ae_chartTest_selectionL2_liftedProfile hN c R hfit hU hsub hfin
    φ hm hφ A Z ζ d a] with X hX hXb
  let v := oneHoleLiftedProfile E c Z d a X
  let B := oneHoleSmoothMask S (spectators M l) cc t
  have tested := hX hXb
  rw [chartTest_apply S R hU hD hfin φ hm hφ] at tested
  refine Eq.trans ?_ (tested.trans ?_)
  · change (∫ u in U, Real.exp (ζ * ‖u‖) • selA S hn A (B v) (cellPoint S (R + u))) =
      ∫ u in U, φ u • selA S hn A v (cellPoint S (R + u))
    apply setIntegral_congr_ae hU
    have hp := (ae_restrict_iff' (measurableSet_chartDisp S R)).mp
      (ae_chartDisp_of_ae S (R := R) (((selA_coe S hn A (B v)).and
        (singleSelection_oneHoleSmoothMask S hn cc t v)).and (selA_coe S hn A v)))
    filter_upwards [hp] with u hu huU
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hu (hD huU)
    have hub := mem_ball_zero_iff.mp (hsub huU)
    have gate : holeFactor cc t (cellPoint S (R + u)) = 1 := hh u hub
    simp only [h₁,h₃,φ,min_eq_left hub.le,Complex.coe_smul]
    unfold B
    rw [h₂,gate,Complex.ofReal_one,one_smul,absorb]
    rfl
  · apply setIntegral_congr_ae hU
    filter_upwards with u hu
    have hub := mem_ball_zero_iff.mp (hsub hu)
    simp only [φ,min_eq_left hub.le,Complex.coe_smul,neg_mul]
    have cancel (x : ℝ) (w : ColumnSpace' S (M.q*l^3-2)) :
        Real.exp x • Real.exp (-x) • w = w := by
      rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    exact cancel (ζ * ‖u‖) (A (E.twoHoleLiftedMode hN c R Z ζ d a (X,u)))

/-- Local integrability for Fubini on the product of the two balls. -/
theorem integrableOn_selection_mode (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ : ℝ)
    {b : ℝ} (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (d : ℕ) (a : Fin (2 * d + 1)) :
    IntegrableOn (fun z => E.twoHolePhysicalSmoothMask c R δ
      (E.twoHoleLiftedMode hN c R Z ζ d a z)) (ball (0 : PartialWaveSpace d × Phys) b) := by
  have hcol : MemLp (E.twoHoleChartColumn hN c R) 2
      (volume.restrict (ball (0 : Phys × Phys) b)) := by
    apply (memLp_two_iff_lintegral
      (E.twoHoleChartColumn_stronglyMeasurable hN c R).aestronglyMeasurable.restrict).mpr
    rw [← ball_prod_same]
    exact E.lintegral_twoHoleChartColumn_lt_top hN c R hfit
  have : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball 0 b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hlift := AxisBootstrap.integrableOn_degreeLift (d := d)
    (V := E.twoHoleChartColumn hN c R) (ρ := b) (hcol.integrable (by norm_num)) a
  let w := fun z : PartialWaveSpace d × Phys =>
    Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖)
  have hw : Continuous w := Real.continuous_exp.comp
    ((continuous_const.mul continuous_fst.norm).add (continuous_const.mul continuous_snd.norm))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : PartialWaveSpace d × Phys) b).exists_bound_of_continuousOn
    hw.continuousOn
  have hbd : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b),
      ‖w z‖ ≤ C := (ae_restrict_mem measurableSet_ball).mono fun z hz =>
    hC z (ball_subset_closedBall hz)
  exact (E.twoHolePhysicalSmoothMask c R δ).integrable_comp
    (Integrable.bdd_smul (φ := w) hlift C hw.aestronglyMeasurable hbd)

end ThermalCrystals.Ground.GroundCell
