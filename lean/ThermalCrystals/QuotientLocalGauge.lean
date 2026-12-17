import ThermalCrystals.Uniqueness.FourierPhysical
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Filter Set Topology Complex Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
local instance quotientGaugeCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
namespace ThermalCrystals.Quotient

/-- Physical plane wave. In a fibre its argument is k = 2π A⁻ᵀ κ. -/
def gaugePhase (k : Fin 3 → ℝ) (x : Phys) : ℂ :=
  Complex.exp (∑ i, Complex.I * (k i : ℂ) * (x i : ℂ))

theorem gaugePhase_smooth (k : Fin 3 → ℝ) : ContDiff ℝ ∞ (gaugePhase k) := by
  apply ContDiff.cexp
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff)

theorem conj_gaugePhase_neg (k : Fin 3 → ℝ) (x : Phys) :
    conj (gaugePhase (-k) x) = gaugePhase k x := by
  simp [gaugePhase, ← Complex.exp_conj]

theorem partial_gaugePhase (k : Fin 3 → ℝ) (x : Phys) (j : Fin 3) :
    fderiv ℝ (gaugePhase k) x (EuclideanSpace.single j 1) =
      Complex.I * (k j : ℂ) * gaugePhase k x := by
  let ℓ : Phys →L[ℝ] ℂ := ∑ i : Fin 3,
    (Complex.I * (k i : ℂ)) • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i))
  have hell (y : Phys) : ℓ y = ∑ i : Fin 3, Complex.I * (k i : ℂ) * (y i : ℂ) := by simp [ℓ]
  have he (y : Phys) : gaugePhase k y = Complex.exp (ℓ y) := by rw [hell]; rfl
  rw [show gaugePhase k = fun y => Complex.exp (ℓ y) from funext he, (ℓ.hasFDerivAt.cexp).fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hℓ : ℓ (EuclideanSpace.single j 1) = Complex.I * (k j : ℂ) := by
    fin_cases j <;> simp [hell, Fin.sum_univ_three]
  rw [hℓ]
  ring

def physicalPartial (f : Phys → ℂ) (j : Fin 3) (x : Phys) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

def covariantPartial (k : Fin 3 → ℝ) (f : Phys → ℂ) (j : Fin 3) (x : Phys) : ℂ :=
  physicalPartial f j x + Complex.I * (k j : ℂ) * f x

theorem covariantPartial_inverseGauge (k : Fin 3 → ℝ) {φ : Phys → ℂ}
    (hφ : Differentiable ℝ φ) (j : Fin 3) (x : Phys) :
    covariantPartial k (fun y => gaugePhase (-k) y * φ y) j x =
      gaugePhase (-k) x * physicalPartial φ j x := by
  have hp := (gaugePhase_smooth (-k)).differentiable (by simp)
  simp only [covariantPartial, physicalPartial, fderiv_fun_mul (hp x) (hφ x),
    add_apply, smul_apply, smul_eq_mul, partial_gaugePhase, Pi.neg_apply,
    Complex.ofReal_neg]
  ring

/-- Physical fundamental window with an arbitrary reduced origin. -/
def chartWindow (L : Lattice) (a : Fin 3 → ℝ) : Set Phys :=
  {x | ∀ i, toCoord L x i ∈ Ioc (a i) (a i + 1)}

def chartPoint (L : Lattice) (a : Fin 3 → ℝ) (θ : Cell) : Phys :=
  fromCoord L (UnitAddTorus.measurableEquivPiIoc a θ).1

theorem measurable_chartPoint (L : Lattice) (a : Fin 3 → ℝ) :
    Measurable (chartPoint L a) :=
  (continuous_fromCoord L).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc a).measurable)

theorem chartPoint_lift (L : Lattice) (a : Fin 3 → ℝ) {x : Phys} (hx : x ∈ chartWindow L a) :
    chartPoint L a (L.lift id x) = x := by
  unfold chartPoint
  convert fromCoord_toCoord L x using 2
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hx i)

/-- Exact physical Jacobian, valid for complex integrals and arbitrary real chart origins. -/
theorem integral_lift_window (L : Lattice) (a : Fin 3 → ℝ) (F : Cell → ℂ) :
    (∫ x in chartWindow L a, L.lift F x) = (L.vol : ℂ) * ∫ θ, F θ ∂μcell := by
  have hvol : (volume : Measure Phys) = ENNReal.ofReal L.vol •
      Measure.map (coordMeasurableEquiv L) (volume : Measure (Fin 3 → ℝ)) := by
    change _ = ENNReal.ofReal |L.A.det| • Measure.map (fromCoord L) _
    rw [map_fromCoord_volume, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr L.det_ne_zero), ENNReal.ofReal_one, one_smul]
  rw [hvol, Measure.restrict_smul, integral_smul_measure, setIntegral_map_equiv,
    ENNReal.toReal_ofReal (show 0 ≤ L.vol from abs_nonneg L.A.det), Complex.real_smul, show μcell = (volume : Measure Cell) from rfl,
    UnitAddTorus.integral_preimage F a]
  congr 1
  have hpre : coordMeasurableEquiv L ⁻¹' chartWindow L a =
      {y : Fin 3 → ℝ | ∀ i, y i ∈ Ioc (a i) (a i + 1)} := by
    ext y
    change (∀ i, toCoord L (fromCoord L y) i ∈ _) ↔ _
    rw [toCoord_fromCoord]
    rfl
  rw [hpre]
  congr 1
  funext y
  change F (fun i => ((toCoord L (fromCoord L y) i : ℝ) : UnitAddCircle)) = _
  rw [toCoord_fromCoord]

/-- Transfer of kernels with localized dependence on the physical test point. -/
theorem integral_window_kernel (L : Lattice) (a : Fin 3 → ℝ) (H : Cell → Phys → ℂ)
    (hz : ∀ θ x, x ∉ chartWindow L a → H θ x = 0) :
    (L.vol : ℂ) * (∫ θ, H θ (chartPoint L a θ) ∂μcell) =
      ∫ x, H (L.lift id x) x := by
  rw [← integral_lift_window]
  calc
    _ = ∫ x in chartWindow L a, H (L.lift id x) x := by
      apply setIntegral_congr_fun
      · exact (MeasurableSet.univ_pi' fun i => measurableSet_Ioc).preimage (measurable_toCoord L)
      · intro x hx
        change H (L.lift id x) (chartPoint L a (L.lift id x)) = _
        rw [chartPoint_lift L a hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz _ x hx

/-- Paired local test transfer. Only the test must vanish outside the window. -/
theorem integral_chart_test (L : Lattice) (a : Fin 3 → ℝ) (F : Cell → ℂ) (φ : Phys → ℂ)
    (hφ : tsupport φ ⊆ chartWindow L a) :
    (L.vol : ℂ) * (∫ θ, F θ * φ (chartPoint L a θ) ∂μcell) =
      ∫ x, L.lift F x * φ x := by
  rw [← integral_lift_window]
  calc
    _ = ∫ x in chartWindow L a, L.lift F x * φ x := by
      apply setIntegral_congr_fun
      · exact (MeasurableSet.univ_pi' fun i => measurableSet_Ioc).preimage (measurable_toCoord L)
      · intro x hx
        change F (L.lift id x) * φ (chartPoint L a (L.lift id x)) = _
        rw [chartPoint_lift L a hx]
        rfl
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), mul_zero]

end ThermalCrystals.Quotient
