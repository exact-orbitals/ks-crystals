module

public import ThermalCrystals.Ground.OneHoleEvenMomentNeutralPatch
public import ThermalCrystals.Ground.OneHoleChartObservable
public import ThermalCrystals.GibbsFarFieldWeightedMoment

/-! Uniform moments of the neutral field on independently centred charts follow from the pure field
and local occupation-count moments. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier Transport FieldWeightedJets

/-- One plus the energy of the full smeared neutral field on a physical patch. -/
private def neutralFieldDensity {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (b : ℝ) (y : Phys)
    (X : SectorConfig (M.q*l^3)) : ℝ :=
  1 + CubePartition.fieldEnergy (closedBall 0 b)
    (fullSmearChart E.cell η X (toCoord (Λ.supercell l hl) y))

private theorem evenMoment_patch_continuous {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (b : ℝ) (y : Phys) :
    Continuous (neutralFieldDensity E η b y) := by
  let S := Λ.supercell l hl
  let Z (v : Phys) := toCell (toCoord S y + toCoord S v)
  have hz : Continuous Z :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add (toCoordCLM S).continuous)
  let u (X : SectorConfig (M.q*l^3)) (v : Phys) :=
    ‖neutralField S E.cell.green η (chargeList M hl X) (Z v)‖^2
  have h : Continuous (Function.uncurry u) :=
    ((E.cell.continuous_configurationField η).comp ((hz.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have heq : neutralFieldDensity E η b y = fun X => 1 + ∫ v in closedBall (0:Phys) b, u X v := by
    funext X
    unfold neutralFieldDensity
    rw [fullSmearChart_energy]
  rw [heq]
  exact continuous_const.add
    (continuous_parametric_integral_of_continuous h (isCompact_closedBall (0:Phys) b))

private theorem evenMoment_patch_retag {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (b : ℝ) (y : Phys) {U : ℝ} (hU : 0 ≤ U)
    (hself : ∀ θ : Cell, CubePartition.fieldEnergy (closedBall 0 b)
      (smearChart (Λ.supercell l hl) E.cell.green η [((-1 : ℝ), θ)]
        (toCoord (Λ.supercell l hl) y)) ≤ U)
    (z₁ z₂ : Cell) (p : ColumnIndex (spectators M l)) :
    neutralFieldDensity E η b y (tagJoin (particles_succ M hl) ((z₁, p.2.1), p.2.2)) ≤
      (3+6*U) * neutralFieldDensity E η b y (tagJoin (particles_succ M hl) ((z₂, p.2.1), p.2.2)) := by
  let X := tagJoin (particles_succ M hl) ((z₂, p.2.1), p.2.2)
  have h := fieldEnergy_move_tag_le M η hl E.cell.green_eq
    (toCoord (Λ.supercell l hl) y) (isCompact_closedBall 0 b) z₁ z₂ p.2.1 p.2.1 p.2.2
  have hle : neutralFieldDensity E η b y (tagJoin (particles_succ M hl) ((z₁, p.2.1), p.2.2)) ≤
      3 * neutralFieldDensity E η b y X + 6*U := by
    let S := Λ.supercell l hl
    let A (Z : SectorConfig (M.q*l^3)) :=
      CubePartition.fieldEnergy (closedBall 0 b)
        (smearChart S E.cell.green η (chargeList M hl Z) (toCoord S y))
    change 1 + A (tagJoin (particles_succ M hl) ((z₁, p.2.1), p.2.2)) ≤ 3 * (1 + A X) + 6*U
    change A (tagJoin (particles_succ M hl) ((z₁, p.2.1), p.2.2)) ≤
      3 * A X + 3 * CubePartition.fieldEnergy (closedBall 0 b)
        (smearChart S E.cell.green η [((-1 : ℝ), z₁)] (toCoord S y)) +
      3 * CubePartition.fieldEnergy (closedBall 0 b)
        (smearChart S E.cell.green η [((-1 : ℝ), z₂)] (toCoord S y)) at h
    linarith only [h, hself z₁, hself z₂]
  have hOne : 1 ≤ neutralFieldDensity E η b y X := by
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hpos := mul_le_mul_of_nonneg_left hOne (show 0 ≤ 6*U by positivity)
  exact hle.trans (by nlinarith only [hpos])

/-- The local count-weighted chart moment is controlled by the pure patch moment of twice the chart
order, or order two at chart order zero, uniformly over independent centres. -/
theorem oneHole_even_independent_chart (order : ℕ) {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ rη : ℝ} (hη : GreenSmear rη η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2*rη ≤ δ) (b R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (c y : Phys) (width : ℝ),
        let S := Λ.supercell l hl;
        let n := spectators M l;
        let m := oneHoleSmoothMask S n (reducePosition S c) width;
        (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
          ENNReal.ofReal ((1 + CubePartition.fieldEnergy (closedBall 0 b)
            (fullSmearChart E.cell η (tagJoin (particles_succ M hl) ((reducePosition S c, p.2.1), p.2.2))
              (toCoord S y))) ^ order) *
          ENNReal.ofReal (‖m (E.chartColumn c x) p‖^2) ∂columnMeasure S n) ≤
            ENNReal.ofReal C := by
  obtain ⟨C, hC, L, hpatch⟩ := oneHole_even_ground_neutral_patch (2*order-2) M η hη hsep hrδ b
  obtain ⟨U, hU, hself⟩ := singleCharge_fieldEnergy_le η hη hδ hsep hrδ b
  obtain ⟨T, hT, htransfer⟩ := oneHole_chart_observable_le_groundLaw Λ R
  obtain ⟨A, hA, hpayout⟩ := oneHole_ground_tag_count_weighted_moment_le M R
  let D := 3+6*U
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D^order*(T*(A+C)), by positivity, L, ?_⟩
  intro l hl hL E c y width S n m
  let W := neutralFieldDensity E η b y
  let Φ := fun X => ENNReal.ofReal (W X ^ order)
  have hmeas : Measurable Φ := ((evenMoment_patch_continuous E η b y).measurable.pow_const order).ennreal_ofReal
  have hperm (σ : Equiv.Perm (Fin (M.q*l^3))) (X : SectorConfig (M.q*l^3)) :
      Φ (X ∘ σ) = Φ X := by
    change ENNReal.ofReal ((1 + CubePartition.fieldEnergy (closedBall 0 b)
      (fullSmearChart E.cell η (X ∘ σ) (toCoord S y))) ^ order) = _
    rw [fullSmearChart_perm E.cell η X σ (toCoord S y)]
    rfl
  have hmov (z : Cell) := hself l hl E.cell.green_eq z (toCoord S y) 0
  have hCompare (x : Phys) (p : ColumnIndex n) :
      ENNReal.ofReal (W (tagJoin (particles_succ M hl) ((reducePosition S c, p.2.1), p.2.2)) ^ order) ≤
        ENNReal.ofReal (D^order) * Φ (tagJoin (particles_succ M hl)
          ((reducePosition S (c+x), p.2.1), p.2.2)) := by
    dsimp only [Φ]
    rw [← ENNReal.ofReal_mul (pow_nonneg hD _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (by dsimp only [W, neutralFieldDensity]; exact add_nonneg zero_le_one (integral_nonneg fun _ => sq_nonneg _))
      (evenMoment_patch_retag E η b y hU hmov (reducePosition S c) (reducePosition S (c+x)) p) order)
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal (D^order) * (Φ (tagJoin (particles_succ M hl)
          ((reducePosition S (c+x), p.2.1), p.2.2)) *
        ENNReal.ofReal (‖m (E.chartColumn c x) p‖^2)) ∂columnMeasure S n := by
      refine lintegral_mono fun x => lintegral_mono fun p => ?_
      rw [← mul_assoc]
      exact mul_le_mul' (hCompare x p) le_rfl
    _ ≤ _ := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ENNReal.ofReal_mul (pow_nonneg hD order), ENNReal.ofReal_mul hT, ENNReal.ofReal_add hA hC]
      refine mul_le_mul' le_rfl ((htransfer E c width Φ hmeas hperm).trans (mul_le_mul' le_rfl ?_))
      refine (hpayout E c (fun X => W X ^ order)).trans (add_le_add le_rfl ?_)
      refine le_trans (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_) (hpatch l hl hL E y)
      rw [← pow_mul]
      exact pow_le_pow_right₀
        (show 1 ≤ W X from le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
        (by omega)

end ThermalCrystals.Ground
