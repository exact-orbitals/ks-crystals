module

public import ThermalCrystals.Ground.MixedSobolevBessel

/-! # Point evaluation in two steps: first in `X`, then in `y` -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

def planeWave {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (x ξ : V) :
    ℂ :=
  Complex.exp ((2*Real.pi*inner ℝ ξ x : ℝ) * Complex.I)

private theorem norm_planeWave {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x ξ : V) :
    ‖planeWave x ξ‖=1 := by rw
        [planeWave,Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero]

def besselWeight (η : Phys) : ℝ := (1+‖η‖^2)⁻¹

private theorem yWeight_memLp : MemLp besselWeight 2 volume := by
  apply (memLp_two_iff_integrable_sq (show Continuous besselWeight by
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x =>
      (show 1+‖x‖^2 ≠ 0 by positivity)).aestronglyMeasurable).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := Phys) (μ := (volume : Measure Phys))
    (r := (4:ℝ)) (by norm_num [Phys])
  convert h using 1
  funext η
  unfold besselWeight
  rw [show (-(4:ℝ)/2) = -(2:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]

def evaluationKernelFun (y η : Phys) : ℂ := conj (planeWave y η) * besselWeight η

theorem evaluationKernel_memLp (y : Phys) : MemLp (evaluationKernelFun y) 2 volume := by
  have hm : Measurable (evaluationKernelFun y) :=
      by unfold evaluationKernelFun besselWeight planeWave; fun_prop
  apply yWeight_memLp.mono hm.aestronglyMeasurable
  exact .of_forall fun η => by
    simp only [evaluationKernelFun, norm_mul, RCLike.norm_conj, norm_planeWave, one_mul,
      Complex.norm_real, le_refl]

def evaluationKernel (y : Phys) : SecondVariableL2 := (evaluationKernel_memLp y).toLp _

/-- The value at `y` of the function in `H²` with weighted Fourier transform `v`. -/
def besselValue (v : SecondVariableL2) (y : Phys) : ℂ := inner ℂ (evaluationKernel y) v

/-- The value at `y` as an inverse Fourier integral. -/
theorem besselValue_eq_inverse (v : SecondVariableL2) (y : Phys) :
    besselValue v y = 𝓕⁻ (fun η : Phys => ((1+‖η‖^2)⁻¹ : ℝ) • v η) y := by
  rw [besselValue,L2.inner_def,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [(evaluationKernel_memLp y).coeFn_toLp] with η he
  change evaluationKernel y η = _ at he
  rw [he,RCLike.inner_apply]
  simp only [evaluationKernelFun,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,besselWeight,
    Complex.real_smul,smul_eq_mul,planeWave]
  ring

/-- The values `besselValue v y` are a continuous function of `y`, and it represents the
distribution with weighted Fourier transform `v`. -/
theorem besselValue_represents (v : SecondVariableL2) :
    Continuous (besselValue v) ∧
      ∀ φ : 𝓢(Phys,ℂ), ofBesselPotential 2 v φ = ∫ y, φ y • besselValue v y := by
  let F (η : Phys) := besselWeight η • v η
  have hi : Integrable F := memLp_one_iff_integrable.mp (yWeight_memLp.smul (Lp.memLp v))
  have he : (besselValue v) = 𝓕⁻ F := funext (besselValue_eq_inverse v)
  have hw : MemLp (fun η : Phys => (besselWeight η : ℂ)) 2 volume := yWeight_memLp.ofReal
  let spec : Lp ℂ 1 (volume : Measure Phys) := hw.toLp _ • v
  have hspec : 𝓕 (ofBesselPotential 2 v) = (spec : 𝓢'(Phys,ℂ)) := by
    rw [ofBesselPotential,fourier_besselPotential_eq_smulLeftCLM_fourier_apply,←Lp.fourierInv_toTemperedDistribution_eq,
      fourier_fourierInv_eq]
    dsimp only [spec]
    have eweight : (fun ξ : Phys => (((1+‖ξ‖^2)^(-(2:ℝ)/2) : ℝ) : ℂ)) =
        fun η => (besselWeight η : ℂ) := by
      funext η
      simp only [show -(2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,besselWeight]
    have htemp : (fun η : Phys => (besselWeight η : ℂ)).HasTemperateGrowth := by
      rw [←eweight]
      fun_prop
    rw [Lp.toTemperedDistribution_smul_eq htemp,eweight]
  have ha : ⇑spec =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (hw.toLp _) v, hw.coeFn_toLp] with η heq hh
    change (hw.toLp _ • v : Lp ℂ 1 volume) η = _
    rw [heq]
    change (hw.toLp _ η) • v η = _
    rw [hh]
    exact Complex.coe_smul _ _
  refine ⟨?_,fun φ => ?_⟩
  · rw [he,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hi)]
    exact BoundedContinuousFunction.continuous _
  · have swap : (∫ η, (𝓕⁻ φ) η • F η) = (∫ x, φ x • 𝓕⁻ F x) := by
      have hc : Continuous (fun p : Phys × Phys => (-innerₗ Phys) p.1 p.2) := continuous_inner.neg
      simpa [SchwartzMap.fourierInv_coe,Real.fourierInv_eq,VectorFourier.fourierIntegral,real_inner_comm] using!
        VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ Phys))
          Real.continuous_fourierChar hc φ.integrable hi
    calc ofBesselPotential 2 v φ = (𝓕⁻ (𝓕 (ofBesselPotential 2 v))) φ := by rw [fourierInv_fourier_eq]
         _ = ∫ η, (𝓕⁻ φ) η • spec η := by rw [TemperedDistribution.fourierInv_apply, hspec, Lp.toTemperedDistribution_apply]
         _ = ∫ η, (𝓕⁻ φ) η • F η := integral_congr_ae (ha.mono fun η h => congrArg (fun a : ℂ => (𝓕⁻ φ) η • a) h)
         _ = _ := by rw [he];exact swap

private theorem kernel_split {d : ℕ} (X ξ : PartialWaveSpace d) (y η : Phys) :
    conj (pointKernelFun (X,y) (ξ,η)) =
      (planeWave X ξ * EvenFourier.weight (2*d+2) ξ) * conj (evaluationKernelFun y η) := by
  simp only
      [pointKernelFun,mixedWeight,evaluationKernelFun,besselWeight,planeWave,map_mul,Complex.conj_ofReal,
    map_neg,neg_neg, ←Complex.exp_conj,Complex.conj_I]
  push_cast
  rw [show -2*(Real.pi:ℂ)*((inner ℝ ξ X:ℂ)+(inner ℝ η y:ℂ))*(-Complex.I) =
    2*(Real.pi:ℂ)*(inner ℝ ξ X:ℂ)*Complex.I+2*(Real.pi:ℂ)*(inner ℝ η y:ℂ)*Complex.I by ring,
    Complex.exp_add]
  ring

/-- The value at `(X, y)` is the value at `y` of the trace at `X`, a function in `H²` of the
second variable. -/
theorem representative_eq_besselValue {d : ℕ} (g : WeightedFourier d) (X : PartialWaveSpace d) (y : Phys) :
    representative g (X,y) = besselValue (tagProfile g X) y := by
  let h : PartialWaveSpace d → SecondVariableL2 := EvenFourier.spectrum (n := 2*d+2) (tagRow g)
  have h1 : Integrable h := EvenFourier.integrable_spectrum (Lp.memLp (tagRow g))
  have hI : Integrable (fun ξ => planeWave X ξ • h ξ) := by
    have hw : Measurable (planeWave X) := by unfold planeWave; fun_prop
    apply h1.norm.mono' (hw.aestronglyMeasurable.smul h1.aestronglyMeasurable)
    exact .of_forall fun ξ => by
      change ‖planeWave X ξ • h ξ‖ ≤ _
      rw [norm_smul,norm_planeWave,one_mul]
  have joint : Integrable (fun p : PairSpace d => conj (pointKernelFun (X,y) p) * g p) (volume.prod volume) :=
    (kernelFun_memLp (X,y)).star.integrable_mul (Lp.memLp g)
  rw [representative_eq_integral,besselValue,tagProfile,Real.fourierInv_eq']
  change (∫ p : PairSpace d, conj (pointKernelFun (X,y) p) * g p ∂volume.prod volume) =
    ((innerSL ℂ (evaluationKernel y)).restrictScalars ℝ) (∫ ξ, planeWave X ξ • h ξ)
  rw [integral_prod _ joint,←ContinuousLinearMap.integral_comp_comm _ hI]
  apply integral_congr_ae
  filter_upwards [tagRow_slice g] with ξ hξ
  change _ = inner ℂ (evaluationKernel y) (planeWave X ξ • ((EvenFourier.weight (2*d+2) ξ :
      ℂ) • tagRow g ξ))
  rw [inner_smul_right,inner_smul_right,L2.inner_def,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hξ,(evaluationKernel_memLp y).coeFn_toLp] with η hg hy
  change evaluationKernel y η = _ at hy
  rw [kernel_split,RCLike.inner_apply,hy,hg]
  ring

/-- The function `besselValue v` determines `v`. -/
theorem besselValue_injective : Function.Injective besselValue := by
  intro u v h
  have he : ofBesselPotential 2 u = ofBesselPotential 2 v := by
    ext φ
    rw [(besselValue_represents u).2,(besselValue_represents v).2,h]
  have hb := congrArg (besselPotential Phys ℂ 2) he
  rw [besselPotential_ofBesselPotential,besselPotential_ofBesselPotential] at hb
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Phys) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure Phys)) (p := 2))
  have eq : 𝓕⁻ u = 𝓕⁻ v := hinj hb
  simpa only [fourier_fourierInv_eq] using congrArg (fun w : SecondVariableL2 => 𝓕 w) eq

end ThermalCrystals.Ground.MixedSobolev
