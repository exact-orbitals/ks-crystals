import ThermalCrystals.Ground.NormingPhysicalTaylorKernel
import ThermalCrystals.Ground.TwoHoleRadialHarnack
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-!
# (C6-mult): Taylor coefficients of a one-tag increment at its centre

On the sharp hole, every positive-order Taylor coefficient of the one-tag increment at the centre
is an average of the restored field against a derivative of a smear `κ`
(`norming_pointTaylor_field_integral`). So it is bounded by the `L²` mass of the restored field on
a ball about the centre, which the field symbol controls.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol
open private exists_positive_radial_smear from ThermalCrystals.Ground.TwoHoleRadialHarnack

/-- A smear of every positive radius. -/
theorem exists_greenSmear {a : ℝ} (ha : 0 < a) : ∃ κ : Phys → ℝ, GreenSmear a κ := by
  obtain ⟨κ, h, -⟩ := exists_positive_radial_smear ha
  exact ⟨κ, h⟩

/-- The iterated derivatives of a smear are bounded. -/
theorem GreenSmear.exists_iteratedFDeriv_bound {r : ℝ} {κ : Phys → ℝ} (hκ : GreenSmear r κ)
    (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B := by
  have hc : HasCompactSupport κ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 r) (hκ.support_ball.trans ball_subset_closedBall)
  obtain ⟨B, hB, h⟩ := hc.exists_bound_iteratedFDeriv hκ.smooth d
  exact ⟨B, hB, h d le_rfl⟩

/-- A set integral over the closed ball about zero, translated to the closed ball about `c`. -/
theorem setIntegral_closedBall_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Phys → E) (c : Phys) (r : ℝ) :
    ∫ z in closedBall (0 : Phys) r, F (c + z) = ∫ t in closedBall c r, F t := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have h : (closedBall (0 : Phys) r).indicator (fun z => F (c + z)) =
      fun z => (closedBall c r).indicator F (c + z) := by
    funext z
    have hm : z ∈ closedBall (0 : Phys) r ↔ c + z ∈ closedBall c r := by
      simp only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left]
    by_cases hz : z ∈ closedBall (0 : Phys) r
    · rw [indicator_of_mem hz, indicator_of_mem (hm.mp hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hm.mpr h))]
  rw [h]
  exact integral_add_left_eq_self (fun t => (closedBall c r).indicator F t) c

/-- **The kernel average is bounded by the local `L²` mass of the field.** -/
theorem abs_kernelAverage_le {E : Phys → Phys} (hE : Continuous E) {r : ℝ} {κ : Phys → ℝ}
    (c : Phys) (d : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B) (v : Fin (d + 1) → Phys) :
    |∫ z in closedBall (0 : Phys) r,
        inner ℝ (E (c + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v)| ≤
      B * ((volume (closedBall (0 : Phys) r)).toReal + ∫ t in closedBall c r, ‖E t‖ ^ 2) / 2 *
        ∏ i, ‖v i‖ := by
  let P := ∏ i, ‖v i‖
  have hP : P = (∏ i : Fin d, ‖Fin.init v i‖) * ‖v (Fin.last d)‖ := by
    simp only [P, Fin.prod_univ_castSucc, Fin.init]
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => norm_nonneg _
  let g : Phys → ℝ := fun z => B * P * ((1 + ‖E (c + z)‖ ^ 2) / 2)
  have hg : Continuous g := by fun_prop
  have hpt (z : Phys) : ‖inner ℝ (E (c + z)) (v (Fin.last d)) *
      iteratedFDeriv ℝ d κ (-z) (Fin.init v)‖ ≤ g z := by
    rw [norm_mul]
    have h1 : ‖inner ℝ (E (c + z)) (v (Fin.last d))‖ ≤ ‖E (c + z)‖ * ‖v (Fin.last d)‖ :=
      norm_inner_le_norm _ _
    have h2 : ‖iteratedFDeriv ℝ d κ (-z) (Fin.init v)‖ ≤ B * ∏ i : Fin d, ‖Fin.init v i‖ :=
      ((iteratedFDeriv ℝ d κ (-z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB _) (Finset.prod_nonneg fun i _ => norm_nonneg _))
    have h3 : ‖E (c + z)‖ ≤ (1 + ‖E (c + z)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖E (c + z)‖ - 1)]
    calc _ ≤ (‖E (c + z)‖ * ‖v (Fin.last d)‖) * (B * ∏ i : Fin d, ‖Fin.init v i‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = B * P * ‖E (c + z)‖ := by rw [hP]; ring
      _ ≤ g z := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hgi : IntegrableOn g (closedBall (0 : Phys) r) := hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hEi : IntegrableOn (fun z => ‖E (c + z)‖ ^ 2) (closedBall (0 : Phys) r) :=
    (by fun_prop : Continuous fun z => ‖E (c + z)‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Phys) r)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hint := norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)
  rw [Real.norm_eq_abs] at hint
  refine hint.trans (le_of_eq ?_)
  have e1 : ∫ z in closedBall (0 : Phys) r, g z =
      B * P * ((∫ z in closedBall (0 : Phys) r, (1 : ℝ)) +
        ∫ z in closedBall (0 : Phys) r, ‖E (c + z)‖ ^ 2) / 2 := by
    simp only [g]
    rw [integral_const_mul, integral_div, integral_add (integrable_const _) hEi]
    ring
  rw [e1, setIntegral_const, smul_eq_mul, mul_one,
    setIntegral_closedBall_add (fun t => ‖E t‖ ^ 2) c r]
  simp only [measureReal_def]
  ring

/-- **Centre coefficients of a one-tag increment.** On the sharp hole at scale `a/l`, the
`(d+1)`-st derivative at the centre of the one-tag increment is bounded by the `L²` mass of the
restored field on any closed ball about the centre that contains the support of the averaging
smear `κ`. -/
theorem oneTag_centreCoeff_le {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ r : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ}
    (hκ : GreenSmear r κ) (rρ : r ≤ ρ) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) {a t D : ℝ} (rt : r < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n p = 1)
    (d : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B) {r_obs A : ℝ}
    (hr : r ≤ r_obs)
    (hA : ∫ s in closedBall c r_obs,
        ‖twoHoleRestoredIonic M l hl G η c
            (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
          neutralField (Λ.supercell l hl) G η (List.ofFn fun i => (-1, (p.2.2.2 i).1))
            (greenProjection (Λ.supercell l hl) s)‖ ^ 2 ≤ A) :
    ‖iteratedFDeriv ℝ (d + 1) (fun x => twoHoleOneTagIncrement M l hl g
        (greenProjection (Λ.supercell l hl) c) x p.2.2.2) 0‖ ≤
      B * ((volume (closedBall (0 : Phys) r)).toReal + A) / 2 := by
  let S := Λ.supercell l hl
  let F : Phys → Phys := fun s =>
    twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl (greenProjection S c)) s +
      neutralField S G η (List.ofFn fun i => (-1, (p.2.2.2 i).1)) (greenProjection S s)
  have hF : Continuous F :=
    (twoHoleRestoredIonic_smooth M hl hG η hη c _).continuous.add
      (twoHole_smearField_smooth S hG η _).continuous
  have hmono : ∫ s in closedBall c r, ‖F s‖ ^ 2 ≤ A := by
    refine le_trans (setIntegral_mono_set ?_ ?_ ?_) hA
    · exact (by fun_prop : Continuous fun s => ‖F s‖ ^ 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    · exact ae_of_all _ fun s => sq_nonneg _
    · exact Eventually.of_forall fun s hs => closedBall_subset_closedBall hr hs
  have hvol : 0 ≤ (volume (closedBall (0 : Phys) r)).toReal := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ A := le_trans (setIntegral_nonneg measurableSet_closedBall
    fun s _ => sq_nonneg ‖F s‖) hmono
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have eq := norming_pointTaylor_field_integral M l hl hG g η hη hκ rρ hN c R rt fit sep clear
    inj p one d v
  dsimp only at eq
  rw [eq, Real.norm_eq_abs]
  refine (abs_kernelAverage_le hF c d hB0 hB v).trans ?_
  gcongr

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **The field symbol bounds the `L²` mass of the restored field on both observation balls.** -/
theorem fieldSymbol_patch_le (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (idx : ColumnIndex' (M.q * l ^ 3 - 2)) {K₁ : ℝ}
    (h : E.twoHoleFieldSymbol η c R Z ζ r_obs idx ≤ K₁) :
    (∫ s in closedBall c r_obs,
        ‖twoHoleRestoredIonic M l hl E.cell.green η c Z s +
          neutralField (Λ.supercell l hl) E.cell.green η
            (List.ofFn fun i => (-1, (idx.2.2.2 i).1)) (greenProjection (Λ.supercell l hl) s)‖ ^ 2)
        ≤ K₁ ^ 2 ∧
      (∫ s in closedBall R r_obs,
        ‖twoHoleRestoredIonic M l hl E.cell.green η R ζ s +
          neutralField (Λ.supercell l hl) E.cell.green η
            (List.ofFn fun i => (-1, (idx.2.2.2 i).1)) (greenProjection (Λ.supercell l hl) s)‖ ^ 2)
        ≤ K₁ ^ 2 := by
  set A := ∫ s in closedBall c r_obs,
    ‖twoHoleRestoredIonic M l hl E.cell.green η c Z s +
      neutralField (Λ.supercell l hl) E.cell.green η
        (List.ofFn fun i => (-1, (idx.2.2.2 i).1)) (greenProjection (Λ.supercell l hl) s)‖ ^ 2
  set B := ∫ s in closedBall R r_obs,
    ‖twoHoleRestoredIonic M l hl E.cell.green η R ζ s +
      neutralField (Λ.supercell l hl) E.cell.green η
        (List.ofFn fun i => (-1, (idx.2.2.2 i).1)) (greenProjection (Λ.supercell l hl) s)‖ ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_closedBall fun s _ => sq_nonneg _
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_closedBall fun s _ => sq_nonneg _
  have hsym : E.twoHoleFieldSymbol η c R Z ζ r_obs idx = Real.sqrt (1 + (A + B)) := rfl
  rw [hsym] at h
  have hs := Real.sq_sqrt (show 0 ≤ 1 + (A + B) by positivity)
  have h0 := Real.sqrt_nonneg (1 + (A + B))
  constructor <;> nlinarith

end GroundCell

end ThermalCrystals.Ground
