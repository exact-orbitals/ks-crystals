import ThermalCrystals.Ground.OneHoleNuclearSlotColumn
import ThermalCrystals.Ground.OneHoleNuclearSignedLabels
import ThermalCrystals.Ground.TransportColumnBase

/-! # Sum the signed relocation price against the masked column

The field stays under the original tag law at c. The second pole is
charged to a translated count moment without multiplying that count by
another shell cap. No higher moment of the field is used.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian Transport
open private lintegral_columnMeasure from ThermalCrystals.Ground.SpectatorForm
open private fieldEnergy_measurable from ThermalCrystals.Ground.TwoHoleFieldMoment

private theorem price_scalar {K t H B f : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (μ T X : ℝ≥0∞) :
    let D := ENNReal.ofReal (K^2) * 2 * μ
    (ENNReal.ofReal (K^2) * (2 * (μ * ENNReal.ofReal (H*f+B))) +
      ENNReal.ofReal (K*t) * (2 * (2*T))) * X ≤
    D * ENNReal.ofReal H * (X * ENNReal.ofReal f) +
      (D * ENNReal.ofReal B + ENNReal.ofReal K * (2 * (2*T))) *
        (ENNReal.ofReal ((1+t)^2) * X) := by
  intro D
  have hm : ENNReal.ofReal t ≤ ENNReal.ofReal ((1+t)^2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have ho : 1 ≤ ENNReal.ofReal ((1+t)^2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have ha : ENNReal.ofReal (H*f+B) ≤ ENNReal.ofReal H * ENNReal.ofReal f + ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_add_le
  rw [ENNReal.ofReal_mul hK]
  refine (mul_le_mul' (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl ha))) (mul_le_mul' (mul_le_mul' le_rfl hm) le_rfl)) le_rfl).trans ?_
  have hB := mul_le_mul' (le_refl (D * ENNReal.ofReal B)) (mul_le_mul' ho (le_refl X))
  rw [one_mul] at hB
  calc
    _ = D * ENNReal.ofReal H * (X * ENNReal.ofReal f) +
        (D * ENNReal.ofReal B * X + ENNReal.ofReal K * (2 * (2*T)) *
          (ENNReal.ofReal ((1+t)^2) * X)) := by
      unfold D
      simp only [mul_add,add_mul,add_assoc]
      ac_rfl
    _ ≤ _ := by
      rw [add_mul (D * ENNReal.ofReal B)]
      exact add_le_add le_rfl (add_le_add hB le_rfl)

/-- The exact observation centre is y−c in coordinates based at c.
The particle and spin multiplicities have already been accounted for. -/
theorem oneHoleNuclear_field_column {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c y : Phys) (a : ℝ) (η : NeutralSmear) (A : ℝ)
    (j : ℕ) (T : ℝ≥0∞) (z : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let U := countWindow S y (a/2)
    let μ := spaceSpinMeasure S (Prod.fst ⁻¹' U)
    let K := weightedShellCap j
    let H := 8*a^2*WardShell.smearMass η.profile
    let B := 32*A^2*a^4
    let F := fun X => WardShell.fieldEnergy (closedBall (y-c) (2*a))
      (smearChart S E.cell.green η (chargeList M hl X) (toCoord S c))
    let D := ENNReal.ofReal (K^2) * 2 * μ
    (∑' r : ℕ, ∑ σ : Fin 2,
      ∫⁻ q, (ENNReal.ofReal (K^2) * (2 * (μ * ENNReal.ofReal
        (H * F (tagJoin (particles_succ M hl) ((cellPoint S c,σ),q)) + B))) +
        ENNReal.ofReal (K * taggedCount U q) * (2 * (2*T))) *
        ‖columnSlice z r σ q‖ₑ^2 ∂fermionConfigMeasure S n) ≤
      D * ENNReal.ofReal H *
        (∫⁻ X, ENNReal.ofReal (F X) ∂tagConfigLaw S (particles_succ M hl) (cellPoint S c) z) +
      (D * ENNReal.ofReal B + ENNReal.ofReal K * (2 * (2*T))) * oneHoleNuclear_count_sum U z := by
  intro S n U μ K H B F D
  let Y (p : ColumnIndex n) := tagJoin (particles_succ M hl) ((cellPoint S c,p.2.1),p.2.2)
  have my : Measurable Y := (tagJoin (particles_succ M hl)).measurable.comp
    ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have mf : Measurable F := fieldEnergy_measurable E η (isCompact_closedBall (y-c) (2*a)) (toCoord S c)
  have mz := (Lp.stronglyMeasurable z).measurable.eNorm.pow_const 2
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hK : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  have hH : 0 ≤ H := by
    unfold H WardShell.smearMass
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  let L := D * ENNReal.ofReal H
  have mF : Measurable (fun p : ColumnIndex n => ENNReal.ofReal (F (Y p))) :=
    mf.ennreal_ofReal.comp my
  have field_eq :
      (∫⁻ X, ENNReal.ofReal (F X) ∂tagConfigLaw S (particles_succ M hl) (cellPoint S c) z) =
        ∑' r : ℕ, ∑ σ : Fin 2, ∫⁻ q,
          ‖z (r,σ,q)‖ₑ^2 * ENNReal.ofReal (F (Y (r,σ,q))) ∂fermionConfigMeasure S n := by
    let density : ColumnIndex n → ℝ≥0∞ := fun p => ‖z p‖ₑ^2
    let arg : ColumnIndex n → ℝ≥0∞ := fun p => ENNReal.ofReal (F (Y p))
    calc
      _ = ∫⁻ p, arg p ∂(columnMeasure S n).withDensity density :=
        lintegral_map (μ := (columnMeasure S n).withDensity density)
          (f := fun X : SectorConfig (M.q*l^3) => ENNReal.ofReal (F X))
          (g := Y) mf.ennreal_ofReal my
      _ = ∫⁻ p, density p * arg p ∂columnMeasure S n :=
        lintegral_withDensity_eq_lintegral_mul (columnMeasure S n)
          (f := density) (g := arg) mz mF
      _ = _ := lintegral_columnMeasure (S := S) (n := n)
        (f := fun p => density p * arg p) (mz.mul mF)
  rw [field_eq, oneHoleNuclear_count_sum_eq hU,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have mt : Measurable fun q : SectorConfig n =>
      ‖z (r,σ,q)‖ₑ^2 * ENNReal.ofReal (F (Y (r,σ,q))) :=
    (mz.mul mF).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have mc : Measurable fun q : SectorConfig n =>
      ENNReal.ofReal ((1 + taggedCount U q)^2 * ‖columnSlice z r σ q‖^2) :=
    ((((measurable_taggedCount hU).const_add 1).pow_const 2).mul
      ((Lp.stronglyMeasurable (columnSlice z r σ)).measurable.norm.pow_const 2)).ennreal_ofReal
  rw [← lintegral_const_mul _ mt, ← lintegral_const_mul _ mc,
    ← lintegral_add_left (mt.const_mul L)]
  refine lintegral_mono_ae ?_
  filter_upwards [columnSlice_ae z r σ] with q hq
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hq]
  exact price_scalar hK (LocalBudget.taggedCount_nonneg U q) hH μ T _

end ThermalCrystals.Ground
