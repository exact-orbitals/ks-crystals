module

public import ThermalCrystals.SpectatorLocalOrbitalFourier

/-! # The norm of a translated orbital -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

theorem orbitalSpinLift_ae (S : Lattice) (s : Fin 2) (u : OrbitalProfile) :
    (orbitalSpinLift S s u : Cell × Fin 2 → ℂ) =ᵐ[spaceSpinMeasure S]
      fun x => (if x.2=s then 1 else 0)*u x.1 := by
  exact ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (spaceSpinMeasure S) _

theorem orbitalSpinLift_norm (S : Lattice) (s : Fin 2) (u : OrbitalProfile) :
    ‖orbitalSpinLift S s u‖^2 = ∫ θ, ‖u θ‖^2 ∂cellMeasure S := by
  let z := orbitalSpinLift S s u
  let I (k : Fin 2) : ℝ := if k=s then 1 else 0
  have eqn : (fun x => ‖z x‖^2) =ᵐ[spaceSpinMeasure S] fun x => ‖u x.1‖^2 * I x.2 := by
    filter_upwards [orbitalSpinLift_ae S s u] with x hx
    change ‖orbitalSpinLift S s u x‖^2 = _
    rw [hx]
    by_cases h : x.2=s <;> simp [h,I]
  change ‖z‖^2 = _
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) z z)]
  simp_rw [inner_self_eq_norm_sq (𝕜:=ℂ)]
  rw [integral_congr_ae eqn,spaceSpinMeasure,integral_prod_mul (fun θ : Cell => ‖u θ‖^2) I]
  simp [I,integral_fintype]

theorem orbitalTranslate_unit (S : Lattice) (u : OrbitalProfile) (unit : (∫ θ, ‖u θ‖^2 ∂cellMeasure S)=1)
    (s : Fin 2) (y : Cell) : ‖orbitalSpinLift S s (orbitalTranslate u y)‖ = 1 := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let _ : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have h := orbitalSpinLift_norm S s (orbitalTranslate u y)
  have move := integral_sub_left_eq_self (fun θ => ‖u θ‖^2) μcell y
  rw [cellMeasure,integral_smul_measure] at unit h
  change ‖orbitalSpinLift S s (orbitalTranslate u y)‖^2 = _ • ∫ θ, ‖u (y-θ)‖^2 ∂μcell at h
  rw [move,unit] at h
  nlinarith only [h,norm_nonneg (orbitalSpinLift S s (orbitalTranslate u y))]

end ThermalCrystals.Spectator
