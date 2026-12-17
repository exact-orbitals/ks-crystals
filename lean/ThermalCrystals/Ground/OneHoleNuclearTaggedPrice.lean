import ThermalCrystals.Ground.OneHoleNuclearTaggedSplit
import ThermalCrystals.SharedTaggedHessianShortAnchorCost
import ThermalCrystals.GibbsFarFieldWeightedMoment
import ThermalCrystals.WeightedShellAnchorKinetic
import ThermalCrystals.SharedTaggedHessianShellResidual

/-! # Original tagged chart and pointwise prices of the signed bank

A single physical gate controls both local counts. The smooth price uses
the actual signed charge list in the chart of the old tag. The short price
at the proposed location is integrated out. The pole at the original
selected position is left visible for a spectator Hardy estimate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport

private theorem translate_energy {φ : Phys → ℝ} (hφ : Differentiable ℝ φ) (v : Phys) (b : ℝ) :
    WardShell.fieldEnergy (closedBall 0 b) (fun t => φ (t + v)) =
      WardShell.fieldEnergy (closedBall v b) φ := by
  unfold WardShell.fieldEnergy
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  refine Eq.trans ?_ (integral_add_right_eq_self (μ := volume)
    ((closedBall v b).indicator (fun x => ‖gradient φ x‖^2)) v)
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Set.indicator, mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero,
      TwoCentre.OneElectron.gradient_add_right hφ]

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- After reordering, the field is exactly the observable on the
original tagged configuration, translated by the physical offset. -/
theorem oneHoleNuclear_promoted_field (E : GroundCell M l hl) (c y : Phys) (σ : Fin 2)
    (hN : 1 ≤ n) (η : NeutralSmear) (q : SectorConfig n) (b : ℝ) :
    WardShell.fieldEnergy (closedBall 0 b) (fullSmearChart E.cell η
      (oneHoleNuclear_promote M hl hN (cellPoint S c,σ) q) (toCoord S y)) =
    WardShell.fieldEnergy (closedBall (y-c) b) (smearChart S E.cell.green η
      (chargeList M hl (tagJoin (particles_succ M hl) ((cellPoint S c,σ),q))) (toCoord S c)) := by
  rw [oneHoleNuclear_promote, fullSmearChart_perm, fullSmearChart_eq_smearChart]
  let X := chargeList M hl (tagJoin (particles_succ M hl) ((cellPoint S c,σ),q))
  let φ := smearChart S E.cell.green η X (toCoord S c)
  have eq : smearChart S E.cell.green η X (toCoord S y) = fun t => φ (t + (y-c)) := by
    funext t
    have e : toCoord S y + toCoord S t = toCoord S c + toCoord S (t + (y-c)) := by
      rw [show toCoord S (t + (y-c)) = toCoord S t + toCoord S (y-c) from Matrix.mulVec_add _ _ _,
        show toCoord S (y-c) = toCoord S y - toCoord S c from Matrix.mulVec_sub _ _ _]
      abel
    exact congrArg (fun p => smearedPotential S E.cell.green η X (toCell p)) e
  rw [eq]
  exact translate_energy ((smearChart_contDiff S E.cell.green_eq η X (toCoord S c)).differentiable
    (by decide)) (y-c) b

private theorem count_tag {N m : ℕ} (h : N = m + 1) (U : Set Cell)
    (p : Cell × Fin 2) (q : SectorConfig m) :
    taggedCount U (tagJoin h (p,q)) ≤ 1 + taggedCount U q := by
  classical
  subst N
  rw [taggedCount_eq_sum, taggedCount_eq_sum, Fin.sum_univ_succ]
  simp only [tagJoin_apply, Fin.cast_refl, id_eq, Fin.cons_zero, Fin.cons_succ]
  exact add_le_add (Set.indicator_le_self' (fun _ _ => zero_le_one) _) le_rfl

/-- A nonzero original shell bounds the number of charges in the
wider pole window, even if the original tag belongs to it. -/
theorem oneHoleNuclear_promoted_cap (hN : 1 ≤ n) (p : Cell × Fin 2) (q : SectorConfig n)
    (y : Phys) {a : ℝ} (ha : 0 < a) (fit : 2*(2*a) < greenInjectivityRadius S)
    (j : ℕ) (onShell : shellGate j
      (∑ i, (physicalCountProfile S y (mul_pos two_pos ha)).val (q i).1) ≠ 0) :
    1 + taggedCount (countWindow S y (a/2)) q ≤ weightedShellCap j ∧
    taggedCount (countWindow S y a) (oneHoleNuclear_promote M hl hN p q) ≤ weightedShellCap j := by
  let f := (physicalCountProfile S y (mul_pos two_pos ha)).val
  have pad : padded j (∑ i, f (q i).1) := by
    by_contra h
    exact onShell (shellGate_off h)
  have bound : taggedCount (countWindow S y a) q ≤ ∑ i, f (q i).1 := by
    rw [taggedCount_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (q i).1 ∈ countWindow S y a
    · rw [indicator_of_mem hi]
      exact (wideProfile_plateau S y ha fit _ hi).symm.le
    · rw [indicator_of_notMem hi]
      exact (countProfile_le_window S y (mul_pos two_pos ha) fit _).1.1
  have upper : 1 + taggedCount (countWindow S y a) q ≤ weightedShellCap j :=
    (add_le_add le_rfl bound).trans pad.2
  refine ⟨(add_le_add le_rfl (taggedCount_mono (countWindow_mono S y
    (show a/2 ≤ a by linarith)) q)).trans upper, ?_⟩
  rw [oneHoleNuclear_promote, PhysicalBoundary.taggedCount_perm]
  exact (count_tag _ _ p q).trans upper

/-- All constants precede the site, cell and sector. For the original
nuclear probe use 2 r₀ ≤ a/2. The bank may be supported anywhere inside
that probe window. No assumption on the field or a shell integral. -/
theorem oneHoleNuclear_tagged_price (M : NeutralMotif Λ) {a : ℝ} (ha : 0 < a)
    {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hρ : 8 * ρ ≤ a) :
    ∃ A Z : ℝ, 0 ≤ A ∧ 0 ≤ Z ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l)
      (E : GroundCell M l hl) (c y : Phys) (σ : Fin 2) (hN : 1 ≤ spectators M l),
      let L := Λ.supercell l hl
      let U := countWindow L y (a/2)
      let μ := spaceSpinMeasure L (Prod.fst ⁻¹' U)
      ∀ᵐ q ∂fermionConfigMeasure L (spectators M l), ∀ j : ℕ,
        (q ⟨0,hN⟩).1 ∈ countWindow L y (a/4) →
        shellGate j (∑ i, (physicalCountProfile L y (mul_pos two_pos ha)).val (q i).1) ≠ 0 →
        let X := tagJoin (particles_succ M hl) ((cellPoint L c,σ),q)
        let Y := oneHoleNuclear_promote M hl hN (cellPoint L c,σ) q
        let F := WardShell.fieldEnergy (closedBall (y-c) (2*a))
          (smearChart L E.cell.green η (chargeList M hl X) (toCoord L c))
        let P := shortPole M l hl (positiveShort L η) Y (q ⟨0,hN⟩).1
        let K := weightedShellCap j
        1 + taggedCount U q ≤ K ∧
        relocProfile L hN (oneHoleNuclear_fibrePotential E c) U q ≤
          2 * (μ * ENNReal.ofReal (8*a^2*WardShell.smearMass η.profile * F + 32*A^2*a^4)) +
          2 * (2 * (ENNReal.ofReal (2 * (K + Z)^2) * (2 * poleMass a)) +
            2 * μ * ENNReal.ofReal (P^2)) := by
  obtain ⟨A, hA, drop⟩ := doubleSmear_pair_drop Λ η
  obtain ⟨Z, hZ, charge⟩ := windowNuclearCharge_bound M (mul_pos two_pos ha)
  refine ⟨A, Z, hA, hZ, ?_⟩
  filter_upwards [eventually_windowFit Λ ha] with l fit hl E c y σ hN
  intro L U μ
  have hw := fit hl
  have hu : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  filter_upwards [oneHoleNuclear_tagged_split E c σ hN hη hu] with q hq
  intro j inside gate X Y F P K
  obtain ⟨cap, wide⟩ := oneHoleNuclear_promoted_cap (M := M) (hl := hl) hN
    (cellPoint L c,σ) q y ha (by linarith [hw.fit]) j gate
  refine ⟨cap, hq.trans (add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_))⟩
  · have hy : (Y ⟨0,particles_pos M hl⟩).1 ∈ countWindow L y (a/4) := by
      rwa [show Y = oneHoleNuclear_promote M hl hN (cellPoint L c,σ) q from rfl,
        oneHoleNuclear_promote_head]
    have hs := relocProfile_smearedCoulomb_le E.cell hη ha hρ hA (drop l hl _ E.cell.green_eq) y Y hy
    rw [show Y = oneHoleNuclear_promote M hl hN (cellPoint L c,σ) q from rfl,
      oneHoleNuclear_promoted_field] at hs
    exact hs
  · refine (shortPoleProfile_le η hu Y).trans (add_le_add (mul_le_mul' le_rfl ?_) ?_)
    · refine (hw.shortAnchorPole_le ha η hη newtonEnclosedMassLaw (by linarith [hη.radius_pos])
        y Y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (taggedCount_le _ Y).1 (windowNuclearCharge_nonneg M l hl _))
        (add_le_add wide (charge l hl y)) 2) (by norm_num)
    · have head : Y ⟨0, particles_pos M hl⟩ = q ⟨0,hN⟩ :=
        oneHoleNuclear_promote_head hN _ q
      rw [head]

end ThermalCrystals.Ground
