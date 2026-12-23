module

public import ThermalCrystals.StateMixture
public import ThermalCrystals.ClampedChargePeriodicity

/-! The electron density of a mixture of eigenstates per primitive cell. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The density of the one-electron measure on the primitive cell with respect to volume. -/
def StateMixture.primitiveDensity (B : StateMixture M β l hl) (x : Cell) : ℝ :=
  (B.primitiveMeasure.rnDeriv (cellMeasure Λ) x).toReal

theorem StateMixture.primitiveMeasure_ac (B : StateMixture M β l hl) : B.primitiveMeasure ≪ cellMeasure Λ := by
  let S := Λ.supercell l hl
  have base : B.configurationLaw ≪ fermionConfigMeasure S (M.q*l^3) :=
    Measure.absolutelyContinuous_sum_left fun j => (withDensity_absolutelyContinuous _ _).smul_left _
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have fold := cellFold_preserving l hl
  have tag (i : Fin (M.q*l^3)) : QuasiMeasurePreserving (fun x => l • (x i).1)
      B.configurationLaw μcell := by
    exact ((fold.quasiMeasurePreserving.comp (one.mono_right Measure.smul_absolutelyContinuous)).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure S) i)).mono_left base
  unfold StateMixture.primitiveMeasure
  rw [← Measure.sum_fintype]
  exact ((Measure.absolutelyContinuous_sum_left fun i => (tag i).absolutelyContinuous).smul_left _).trans
    (Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ))

theorem StateMixture.primitiveDensity_represents (B : StateMixture M β l hl) :
    B.primitiveMeasure = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (B.primitiveDensity x)) := by
  let : IsFiniteMeasure B.primitiveMeasure := ⟨by simp [B.mass]⟩
  calc
    B.primitiveMeasure = (cellMeasure Λ).withDensity (B.primitiveMeasure.rnDeriv (cellMeasure Λ)) :=
      (Measure.withDensity_rnDeriv_eq _ _ B.primitiveMeasure_ac).symm
    _ = _ := withDensity_congr_ae ((Measure.rnDeriv_lt_top _ _).mono fun x hx =>
      (ENNReal.ofReal_toReal hx.ne).symm)

theorem StateMixture.primitiveDensity_nonneg (B : StateMixture M β l hl) (x : Cell) :
    0 ≤ B.primitiveDensity x := ENNReal.toReal_nonneg

theorem StateMixture.measurable_primitiveDensity (B : StateMixture M β l hl) :
    Measurable B.primitiveDensity := (Measure.measurable_rnDeriv _ _).ennreal_toReal

end ThermalCrystals.Interacting
