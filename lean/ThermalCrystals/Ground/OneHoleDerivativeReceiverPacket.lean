import ThermalCrystals.Ground.OneHoleSignedReceiverPacket
import ThermalCrystals.Ground.OneHoleReceiverFieldPairing
import ThermalCrystals.Ground.TwoHoleRadialHarnack

/-! # Positive packets for both signs of the physical field

A radial probability density that is positive on the whole displaced
derivative support makes both signs admissible with one fixed coefficient.
The directional derivative has zero mass and uses the same selected tag. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private exists_positive_radial_smear from ThermalCrystals.Ground.TwoHoleRadialHarnack

private theorem derivativeReceiverProfile {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ∃ A ≥ (0 : ℝ), ∀ u : Phys, ‖u‖ ≤ 1 →
      let d (t : Phys) := fderiv ℝ η t u;
      Measurable d ∧ (∀ t, |d t| ≤ A) ∧ (∀ t, b < ‖t‖ → d t = 0) ∧
        (∫ t, d t) = 0 := by
  have hc := hη.hasCompactSupport'
  have hd := hη.smooth.continuous_fderiv (by simp)
  obtain ⟨A, hA⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro u hu d
  have hcont : Continuous d := (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hd
  have hwhy : tsupport η ⊆ closedBall 0 b :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨hcont.measurable, ?_, ?_, ?_⟩
  · intro t
    rw [← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)).trans
      ((hA t).trans (le_max_left _ _))
  · intro t ht
    have hnot : t ∉ tsupport η := fun h => not_le_of_gt ht (mem_closedBall_zero_iff.mp (hwhy h))
    simp only [d, fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
  · have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := η)
      (g := fun _ => (1:ℝ)) (v := u)
      (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ u))
      (by simp) (by simpa using hη.integrable)
      (fun x _ => hη.smooth.differentiable (by simp) x) (fun x _ => differentiableAt_const _)
    simpa [d] using h

/-- The signed physical spectator-and-nuclear field, integrated on a fixed
section. Both signs use one coefficient and the same count radius. The
selected electron is not part of this field. -/
theorem derivativeReceiverPacket_field_le {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (a : ℝ), 0 < a ∧ ∃ Rₚ R' : ℝ, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl), ∀ᵐ y : Phys, ∀ z : Phys, ‖z - y‖ ≤ r →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∀ u : Phys, ‖u‖ ≤ 1 →
      let S := Λ.supercell l hl;
      a * (∫ p, ⟪neutralField S E.cell.green η
          (clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1))
          (greenProjection S z), u⟫_ℝ * ‖v p‖ ^ 2 ∂columnMeasure S (spectators M l)) ≤
        E.spectatorForm (greenProjection S y) v +
          nuclearTruncField M l hl Rₚ (greenProjection S y) * ‖v‖ ^ 2 +
          K * countForm (radialCoreBall S z R') v := by
  obtain ⟨A, hA, hD⟩ := derivativeReceiverProfile hη
  let Rₚ := b + r + 1
  have hb := hη.radius_pos
  obtain ⟨ρ, hρ, hρpos⟩ := exists_positive_radial_smear (show 0 < Rₚ by dsimp [Rₚ]; linarith)
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : Phys) (b+r)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith)⟩ hρ.smooth.continuous.continuousOn
  have hminpos : 0 < ρ x := hρpos x (by
    have := mem_closedBall_zero_iff.mp hx
    dsimp [Rₚ]
    linarith)
  obtain ⟨_, ⟨B, hB⟩, _⟩ := nuclearForm_smear_weight hρ
  let a := ρ x / (A + 1)
  have ha : 0 < a := div_pos hminpos (by linarith)
  have haA : a * A ≤ ρ x := by
    calc
      a * A ≤ a * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = ρ x := div_mul_cancel₀ _ (by linarith)
  let R := Rₚ + r
  obtain ⟨R', _, L₀, K, hK, hmain⟩ :=
    signedReceiverPacket_tagPairing_le M hρ R (B+a*A) (by
      have hB0 := (abs_nonneg (ρ 0)).trans (hB 0)
      positivity)
  refine ⟨a, ha, Rₚ, R', L₀, K, hK, fun l hl hL E => ?_⟩
  filter_upwards [hmain l hl hL E] with y hy
  intro z hz v hv u hu S
  obtain ⟨hdm, hdB, hdR, hd0⟩ := hD u hu
  let d (t : Phys) := a * fderiv ℝ η.profile t u
  have hdp (t : Phys) : |d t| ≤ a * A := by
    rw [show d t = a * fderiv ℝ η.profile t u from rfl, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hdB t) ha.le
  have hgm (t : Phys) : ‖z+t-y‖ ≤ r + ‖t‖ := by
    rw [show z+t-y = z-y+t by abel]
    exact (norm_add_le _ _).trans (add_le_add hz le_rfl)
  have hgr (t : Phys) : ‖t‖ ≤ ‖z+t-y‖ + r := by
    have h := norm_sub_le (z+t-y) (z-y)
    rw [show z+t-y-(z-y) = t by abel] at h
    exact h.trans (add_le_add le_rfl hz)
  have hpos (t : Phys) : 0 ≤ ρ (z+t-y) + d t := by
    by_cases ht : b < ‖t‖
    · simp only [d, hdR t ht, mul_zero, add_zero]
      exact hρ.nonneg _
    have hball : z+t-y ∈ closedBall (0 : Phys) (b+r) :=
      mem_closedBall_zero_iff.mpr ((hgm t).trans (by linarith))
    have hm : ρ x ≤ ρ (z+t-y) := hmin hball
    linarith only [hm, (neg_abs_le (d t)), hdp t, haA]
  have hvan (t : Phys) (ht : R ≤ ‖t‖) : ρ (z+t-y) + d t = 0 := by
    have hrw : Rₚ ≤ ‖z+t-y‖ := by
      have := hgr t
      dsimp [R] at ht
      linarith
    have hρ0 : ρ (z+t-y) = 0 := by
      by_contra hne
      exact (not_lt_of_ge hrw) (mem_ball_zero_iff.mp (hρ.support_ball hne))
    have hbt : b < ‖t‖ := by dsimp [R, Rₚ] at ht; linarith
    simp only [d, hρ0, hdR t hbt, mul_zero, add_zero]
  have H := hy z v hv d (measurable_const.mul hdm) ⟨a*A, hdp⟩
    ⟨b+1, fun t ht => by
      have hbt : b < ‖t‖ := by linarith
      simp only [d, hdR t hbt, mul_zero]⟩
    (by
      have hzero : (∫ t, fderiv ℝ η.profile t u) = 0 := hd0
      change (∫ t, a * fderiv ℝ η.profile t u) = 0
      rw [integral_const_mul, hzero, mul_zero])
    hpos (fun t => (abs_add_le _ _).trans (add_le_add (hB _) (hdp t))) hvan
  dsimp only at H
  have hpair (p : ColumnIndex (spectators M l)) :
      -(∫ t, d t * tagPotential M l hl E.cell.green (greenProjection S (z+t)) p.2.2) =
        a * ⟪neutralField S E.cell.green η
          (clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1))
          (greenProjection S z), u⟫_ℝ := by
    change -(∫ t, (a * fderiv ℝ η.profile t u) * _) = _
    simp_rw [mul_assoc, integral_const_mul, neg_mul_eq_mul_neg]
    congr 1
    exact receiver_derivative_tagPairing_eq_field M hl E.cell.green_eq η hη z u p.2.2
  let μ := columnMeasure S (spectators M l)
  let F (p : ColumnIndex (spectators M l)) := ⟪neutralField S E.cell.green η
    (clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1))
    (greenProjection S z), u⟫_ℝ
  have hleft : -(∫ p, (∫ t, d t * tagPotential M l hl E.cell.green
        (greenProjection S (z+t)) p.2.2) * ‖v p‖ ^ 2 ∂μ) =
      a * (∫ p, F p * ‖v p‖ ^ 2 ∂μ) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change -((∫ t, d t * tagPotential M l hl E.cell.green
      (greenProjection S (z+t)) p.2.2) * ‖v p‖ ^ 2) = a * (F p * ‖v p‖ ^ 2)
    rw [← neg_mul, hpair, mul_assoc]
  change -(∫ p, (∫ t, d t * tagPotential M l hl E.cell.green
    (greenProjection S (z+t)) p.2.2) * ‖v p‖ ^ 2 ∂μ) ≤ _ at H
  rw [hleft] at H
  exact H

end ThermalCrystals.Ground
