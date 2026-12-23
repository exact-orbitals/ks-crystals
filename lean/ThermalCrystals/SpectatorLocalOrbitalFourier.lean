module

public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SmearedSelfEnergy

/-!
# Plane waves as averages of translates of an orbital

The integral of the translates of an orbital against a character is a multiple of a plane wave,
and the factor is a Fourier coefficient of the orbital. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
/-- Continuous complex functions on the torus. -/
abbrev OrbitalProfile := C(Cell,ℂ)

/-- The indicator of the spin `s`. -/
def spinIndicator (s : Fin 2) : C(SpaceSpin,ℂ) :=
  ⟨fun x => if x.2=s then 1 else 0,
    (continuous_of_discreteTopology (f:=fun t : Fin 2 => if t=s then (1:ℂ) else 0)).comp continuous_snd⟩

/-- The position of an electron. -/
def tagProjection : C(SpaceSpin,Cell) := ⟨Prod.fst,continuous_fst⟩

/-- The function `u` as a one-electron state of spin `s`. -/
def orbitalSpinLift (S : Lattice) (s : Fin 2) : OrbitalProfile →L[ℂ] SpinOrbital S :=
  (ContinuousMap.toLp 2 (spaceSpinMeasure S) ℂ).comp
    (((ContinuousLinearMap.mul ℂ C(SpaceSpin,ℂ)) (spinIndicator s)).comp (ContinuousMap.compCLM ℂ ℂ tagProjection))

/-- The function `u`, reflected and translated by `y`. -/
def orbitalTranslate (u : OrbitalProfile) (y : Cell) : OrbitalProfile :=
  ⟨fun x => u (y-x),u.continuous.comp (continuous_const.sub continuous_id)⟩

theorem continuous_orbitalTranslate (u : OrbitalProfile) : Continuous (orbitalTranslate u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (u.continuous.comp (continuous_fst.sub continuous_snd))

/-- The integral of the translates against a character is a Fourier coefficient of `u` times this
character. -/
theorem orbitalTranslate_projection (u : OrbitalProfile) (k : Fin 3 → ℤ) :
    ∫ y, UnitAddTorus.mFourier k y • orbitalTranslate u y ∂μcell =
      coeff u (-k) • UnitAddTorus.mFourier k := by
  have hi : Integrable (fun y => UnitAddTorus.mFourier k y • orbitalTranslate u y) μcell := ((UnitAddTorus.mFourier k).continuous.smul (continuous_orbitalTranslate u)).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
  ext x
  let ev : OrbitalProfile →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  change ev (∫ y, UnitAddTorus.mFourier k y • orbitalTranslate u y ∂μcell) = _
  rw [←ev.integral_comp_comm hi]
  have hh := coeff_translate u x (-k)
  change (∫ y, UnitAddTorus.mFourier k y * u (y-x) ∂μcell) =
    coeff u (-k)*UnitAddTorus.mFourier k x
  simpa only [coeff,neg_neg,mul_comm] using hh

/-- The integral of the translated orbitals against a character is a multiple of the normalized
plane wave. -/
theorem orbitalSpinLift_projection (S : Lattice) (s : Fin 2) (u : OrbitalProfile) (k : Fin 3 → ℤ) :
    (∫ y, UnitAddTorus.mFourier k y • orbitalSpinLift S s (orbitalTranslate u y) ∂μcell) =
      (coeff u (-k)/constantOrbitalValue S) • planeWaveMode S s k := by
  let T := orbitalSpinLift S s
  have hi : Integrable (fun y => UnitAddTorus.mFourier k y • orbitalTranslate u y) μcell := ((UnitAddTorus.mFourier k).continuous.smul (continuous_orbitalTranslate u)).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
  have push : (∫ y, UnitAddTorus.mFourier k y • T (orbitalTranslate u y) ∂μcell) =
      T (∫ y, UnitAddTorus.mFourier k y • orbitalTranslate u y ∂μcell) := by
    rw [←T.integral_comp_comm hi]
    simp only [map_smul]
  rw [push,orbitalTranslate_projection,map_smul]
  have h : (constantOrbitalValue S) • T (UnitAddTorus.mFourier k) = planeWaveMode S s k := by
    apply Lp.ext
    let F := spinIndicator s * (UnitAddTorus.mFourier k).comp tagProjection
    filter_upwards [Lp.coeFn_smul (constantOrbitalValue S) (T (UnitAddTorus.mFourier k)),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (spaceSpinMeasure S) F,planeWaveMode_ae S s k] with x hx hF hP
    rw [hx,hP]
    change constantOrbitalValue S * ((ContinuousMap.toLp 2 (spaceSpinMeasure S) ℂ) F x) = _
    rw [hF]
    simp only [F,spinIndicator,ContinuousMap.mul_apply,ContinuousMap.comp_apply,tagProjection,
      ContinuousMap.coe_mk,sectorModeValue,Fin.prod_univ_one]
    change constantOrbitalValue S * ((if x.2=s then 1 else 0) * UnitAddTorus.mFourier k x.1) =
      (constantOrbitalValue S * UnitAddTorus.mFourier k x.1) * (if x.2=s then 1 else 0)
    ring
  rw [←h,smul_smul,div_mul_cancel₀]
  simp [constantOrbitalValue,(Real.sqrt_pos.mpr (vol_pos S)).ne']

end ThermalCrystals.Spectator
