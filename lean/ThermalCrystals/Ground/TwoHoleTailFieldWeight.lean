module

public import ThermalCrystals.Ground.TwoHoleTailWeights
public import ThermalCrystals.Ground.MultiplierGroundMoments
public import ThermalCrystals.Ground.RadialHardy

/-!
# The field amplitude and the components of the restored field

The amplitude is `𝔐 = (1 + ∫_{B(c,r)} |F_t|² + ∫_{B(R,r)} |F_t|²)^{1/2}` (`twoHoleFieldFn`). The
Cartesian components of the restored field are continuous in the observation point and in the
configuration, and measurable in the observation point.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting ColumnRegularity SpectatorSymbol

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The squared field amplitude is one plus the two patch integrals of the summed squared
field components. -/
theorem twoHoleFieldFn_sq (E : GroundCell M l hl) (η : NeutralSmear) (c R : Phys)
    (Z ζ r_obs : ℝ) (y : Fin (M.q * l ^ 3 - 2) → Cell) :
    (E.twoHoleFieldFn η c R Z ζ r_obs y) ^ 2 =
      1 + ((∫ t in closedBall c r_obs, ∑ k : Fin 3,
              (fieldComponent (Λ.supercell l hl) E.cell.green η
                (twoHoleRestoredIonic M l hl E.cell.green η c Z) t k y) ^ 2) +
        ∫ t in closedBall R r_obs, ∑ k : Fin 3,
              (fieldComponent (Λ.supercell l hl) E.cell.green η
                (twoHoleRestoredIonic M l hl E.cell.green η R ζ) t k y) ^ 2) := by
  have hn (v : Phys) : ‖v‖ ^ 2 = ∑ k : Fin 3, (v k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  unfold twoHoleFieldFn patchAmplitude
  rw [Real.sq_sqrt (by positivity)]
  simp only [fieldComponent]
  congr 2 <;> exact integral_congr_ae (.of_forall fun t => hn _)

theorem fieldComponent_continuous_obs {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {I : Phys → Phys} (hI : Continuous I)
    (k : Fin 3) (q : SectorConfig n) :
    Continuous fun t => fieldComponent S G η I t k (fun i => (q i).1) := by
  have hp : Continuous (greenProjection S) := (greenProjection_openQuotient S).continuous
  have e := (continuous_electron_field S hG η (List.ofFn id : List (Fin n))).comp
    (hp.prodMk (continuous_const (y := q)))
  simp only [List.map_ofFn, Function.comp_def, id_eq] at e
  exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Phys →L[ℝ] ℝ).continuous).comp (hI.add e)

theorem fieldComponent_continuous_cfg {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (I : Phys → Phys) (k : Fin 3) (t : Phys) :
    Continuous fun q : SectorConfig n => fieldComponent S G η I t k (fun i => (q i).1) := by
  have e := (continuous_electron_field S hG η (List.ofFn id : List (Fin n))).comp
    ((continuous_const (y := greenProjection S t)).prodMk (continuous_id (X := SectorConfig n)))
  simp only [List.map_ofFn, Function.comp_def, id_eq] at e
  exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Phys →L[ℝ] ℝ).continuous).comp (continuous_const.add e)

theorem fieldComponent_measurable_obs {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {I : Phys → Phys} (hI : Continuous I)
    (k : Fin 3) {Ω : Type*} [MeasurableSpace Ω] {cfg : Ω → SectorConfig n} (hc : Measurable cfg) :
    Measurable (Function.uncurry fun (t : Phys) (w : Ω) =>
      fieldComponent S G η I t k (fun i => (cfg w i).1)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun w => fieldComponent_continuous_obs hG η hI k (cfg w))
    (fun t => (fieldComponent_continuous_cfg hG η I k t).measurable.comp hc)

theorem fieldComponent_const_ionic (S : Lattice) {n : ℕ} (G : Cell → ℝ) (η : NeutralSmear)
    (I : Phys → Phys) (t : Phys) (k : Fin 3) (y : Fin n → Cell) :
    fieldComponent S G η (fun _ => I t) t k y = fieldComponent S G η I t k y := by
  unfold fieldComponent; rfl

/-- The restored field symbol at displacement `t - site` is the field component at `t`. -/
theorem restoredFieldSymbol_sub_apply (Γ : GroundCell M l hl) (η : NeutralSmear)
    (site t : Phys) (k : Fin 3) (q : SectorConfig (M.q * l ^ 3 - 2)) :
    Γ.restoredFieldSymbol η site (t - site) k q =
      fieldComponent (Λ.supercell l hl) Γ.cell.green η
        (twoHoleRestoredIonic M l hl Γ.cell.green η site
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) site))) t k
        (fun i => (q i).1) := by
  rw [← fieldComponent_const_ionic]
  unfold restoredFieldSymbol
  rw [SpectatorSymbol.rep, ContinuousMap.coe_mk, add_sub_cancel]

end GroundCell

end ThermalCrystals.Ground
