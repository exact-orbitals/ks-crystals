import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorSwapContraction
import ThermalCrystals.UniformSelfSource

/-! Translation of a single compact spatial packet resolves every Fourier
orbital in its spin row. The Fourier coefficient and the physical volume
normalization are explicit. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
abbrev DonorProfile := C(Cell,ℂ)

private def row (s : Fin 2) : C(Tag,ℂ) :=
  ⟨fun x => if x.2=s then 1 else 0,
    (continuous_of_discreteTopology (f:=fun t : Fin 2 => if t=s then (1:ℂ) else 0)).comp continuous_snd⟩

private def tagProjection : C(Tag,Cell) := ⟨Prod.fst,continuous_fst⟩

/-- Insert a spatial amplitude into a single physical spin row. -/
def donorSpinLift (S : Lattice) (s : Fin 2) : DonorProfile →L[ℂ] Mode S :=
  (ContinuousMap.toLp 2 (spaceSpinMeasure S) ℂ).comp
    (((ContinuousLinearMap.mul ℂ C(Tag,ℂ)) (row s)).comp (ContinuousMap.compCLM ℂ ℂ tagProjection))

/-- Reflect and translate a single fixed physical profile over the supertorus. -/
def donorTranslate (u : DonorProfile) (y : Cell) : DonorProfile :=
  ⟨fun x => u (y-x),u.continuous.comp (continuous_const.sub continuous_id)⟩

theorem continuous_donorTranslate (u : DonorProfile) : Continuous (donorTranslate u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (u.continuous.comp (continuous_fst.sub continuous_snd))

/-- The Fourier coefficient in the packet centre is the original profile
coefficient times the exact character in the physical tag. -/
theorem donorTranslate_projection (u : DonorProfile) (k : Fin 3 → ℤ) :
    ∫ y, UnitAddTorus.mFourier k y • donorTranslate u y ∂μcell =
      coeff u (-k) • UnitAddTorus.mFourier k := by
  have hi : Integrable (fun y => UnitAddTorus.mFourier k y • donorTranslate u y) μcell := ((UnitAddTorus.mFourier k).continuous.smul (continuous_donorTranslate u)).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
  ext x
  let ev : DonorProfile →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  change ev (∫ y, UnitAddTorus.mFourier k y • donorTranslate u y ∂μcell) = _
  rw [←ev.integral_comp_comm hi]
  have hh := PhysicalBoundary.translated_cell_coeff u x (-k)
  change (∫ y, UnitAddTorus.mFourier k y * u (y-x) ∂μcell) =
    coeff u (-k)*UnitAddTorus.mFourier k x
  simpa only [coeff,neg_neg,mul_comm] using hh

/-- The exact normalized physical Fourier vector is recovered by a linear
average of compact donor translates. -/
theorem donorSpinLift_projection (S : Lattice) (s : Fin 2) (u : DonorProfile) (k : Fin 3 → ℤ) :
    (∫ y, UnitAddTorus.mFourier k y • donorSpinLift S s (donorTranslate u y) ∂μcell) =
      (coeff u (-k)/constantOrbitalValue S) • planeWaveMode S s k := by
  let T := donorSpinLift S s
  have hi : Integrable (fun y => UnitAddTorus.mFourier k y • donorTranslate u y) μcell := ((UnitAddTorus.mFourier k).continuous.smul (continuous_donorTranslate u)).integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)
  have push : (∫ y, UnitAddTorus.mFourier k y • T (donorTranslate u y) ∂μcell) =
      T (∫ y, UnitAddTorus.mFourier k y • donorTranslate u y ∂μcell) := by
    rw [←T.integral_comp_comm hi]
    simp only [map_smul]
  rw [push,donorTranslate_projection,map_smul]
  have h : (constantOrbitalValue S) • T (UnitAddTorus.mFourier k) = planeWaveMode S s k := by
    apply Lp.ext
    let F := row s * (UnitAddTorus.mFourier k).comp tagProjection
    filter_upwards [Lp.coeFn_smul (constantOrbitalValue S) (T (UnitAddTorus.mFourier k)),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (spaceSpinMeasure S) F,planeWaveMode_ae S s k] with x hx hF hP
    rw [hx,hP]
    change constantOrbitalValue S * ((ContinuousMap.toLp 2 (spaceSpinMeasure S) ℂ) F x) = _
    rw [hF]
    simp only [F,row,ContinuousMap.mul_apply,ContinuousMap.comp_apply,tagProjection,
      ContinuousMap.coe_mk,sectorModeValue,Fin.prod_univ_one]
    change constantOrbitalValue S * ((if x.2=s then 1 else 0) * UnitAddTorus.mFourier k x.1) =
      (constantOrbitalValue S * UnitAddTorus.mFourier k x.1) * (if x.2=s then 1 else 0)
    ring
  rw [←h,smul_smul,div_mul_cancel₀]
  simp [constantOrbitalValue,(Real.sqrt_pos.mpr (vol_pos S)).ne']

end ThermalCrystals.PhysicalSpectator
