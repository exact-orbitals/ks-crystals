import ThermalCrystals.GibbsFarFieldWeightedMoment
import ThermalCrystals.Ground.OneHoleFieldMomentStatements
import ThermalCrystals.SharedWardFrozenChart
import ThermalCrystals.Ground.OneHoleTraceMoments
import ThermalCrystals.Ground.OneHoleTraceCount
import ThermalCrystals.Ground.FieldWeightedJetUniqueTag

/-! # From the full ground field to the frozen masked chart

The observation centre is independent of the tag. Only the two self terms
in the moving-to-frozen comparison depend on the change of tag position.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.OneHoleField
open PhysicalBoundary GateKinetic Transport FieldWeightedJets
open private oneHoleSmoothRep_outerTube from ThermalCrystals.Ground.OneHoleTraceCount

private theorem continuous_energy {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl)
    (η : NeutralSmear) (p : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O) :
    Continuous fun X : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      WardShell.fieldEnergy O (fullSmearChart B η X p) := by
  let S := Λ.supercell l hl
  have hred : Continuous (toCoord S) :=
    (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have hγ : Continuous fun v : Phys => toCell (p + toCoord S v) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add hred)
  have hjoint : Continuous fun z : (Fin (M.q * l ^ 3) → Cell × Fin 2) × Phys =>
      ‖neutralField S B.green η (chargeList M hl z.1) (toCell (p + toCoord S z.2))‖ ^ 2 :=
    (((B.continuous_configurationField η).comp
      ((hγ.comp continuous_snd).prodMk continuous_fst)).norm).pow 2
  have hcont : Continuous fun X : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ∫ v in O, ‖neutralField S B.green η (chargeList M hl X) (toCell (p + toCoord S v))‖ ^ 2 :=
    continuous_parametric_integral_of_continuous hjoint hO
  have heq : (fun X => WardShell.fieldEnergy O (fullSmearChart B η X p)) =
      fun X => ∫ v in O,
        ‖neutralField S B.green η (chargeList M hl X) (toCell (p + toCoord S v))‖ ^ 2 :=
    funext fun X => fullSmearChart_energy B η X p O
  rw [heq]
  exact hcont

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

def joined (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) (c : Phys)
    (p : ColumnIndex (spectators M l)) :=
  tagJoin (particles_succ M hl) ((cellPoint (Λ.supercell l hl) c, p.2.1), p.2.2)

theorem measurable_joined (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) (c : Phys) :
    Measurable (joined M hl c) :=
  (tagJoin (particles_succ M hl)).measurable.comp
    ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

theorem continuous_patch (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (y : Phys) :
    Continuous (oneHolePatchWeight E η r y) :=
  continuous_const.add (continuous_energy E.cell η (toCoord (Λ.supercell l hl) y)
    (isCompact_closedBall 0 r))

theorem patch_one (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (y : Phys)
    (X : Fin (M.q * l ^ 3) → Cell × Fin 2) : 1 ≤ oneHolePatchWeight E η r y X :=
  le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def amplitude (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (c y : Phys)
    (p : ColumnIndex (spectators M l)) : ℝ :=
  Real.sqrt (oneHolePatchWeight E η r y (joined M hl c p))

theorem amplitude_bounds (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (c y : Phys) :
    Measurable (amplitude E η r c y) ∧ (∀ p, 1 ≤ amplitude E η r c y p) ∧
      ∃ W : ℝ, ∀ p, amplitude E η r c y p ≤ W := by
  have hc := (continuous_patch E η r y).sqrt
  refine ⟨hc.measurable.comp (measurable_joined M hl c), ?_, ?_⟩
  · intro p
    change 1 ≤ Real.sqrt (oneHolePatchWeight E η r y (joined M hl c p))
    exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (patch_one E η r y (joined M hl c p)))
  · obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨W, fun p => ?_⟩
    have h : ‖amplitude E η r c y p‖ ≤ W := hW (joined M hl c p) (mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h

theorem amplitude_sq (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (c y : Phys)
    (p : ColumnIndex (spectators M l)) :
    amplitude E η r c y p ^ 2 = oneHolePatchWeight E η r y (joined M hl c p) :=
  Real.sq_sqrt (zero_le_one.trans (patch_one E η r y _))

end ThermalCrystals.Ground.OneHoleField
