import ThermalCrystals.Ground.MixedSobolevBessel

/-! # Physical mixed-chart evaluation equals successive native Bessel inversions -/

noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

private def wave {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (x ξ : V) : ℂ :=
  Complex.exp ((2*Real.pi*inner ℝ ξ x : ℝ) * Complex.I)

private theorem wave_norm {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (x ξ : V) :
    ‖wave x ξ‖=1 := by rw [wave,Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero]

private def yWeight (η : Receiver) : ℝ := (1+‖η‖^2)⁻¹

private theorem yWeight_memLp : MemLp yWeight 2 volume := by
  apply (memLp_two_iff_integrable_sq (show Continuous yWeight by
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x =>
      (show 1+‖x‖^2 ≠ 0 by positivity)).aestronglyMeasurable).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := Receiver) (μ := (volume : Measure Receiver))
    (r := (4:ℝ)) (by norm_num [Receiver])
  convert h using 1
  funext η
  unfold yWeight
  rw [show (-(4:ℝ)/2) = -(2:ℕ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]

private def yKernelFun (y η : Receiver) : ℂ := conj (wave y η) * yWeight η

private theorem yKernel_memLp (y : Receiver) : MemLp (yKernelFun y) 2 volume := by
  have hm : Measurable (yKernelFun y) := by unfold yKernelFun yWeight wave; fun_prop
  apply yWeight_memLp.mono hm.aestronglyMeasurable
  exact .of_forall fun η => by simp only [yKernelFun,norm_mul,RCLike.norm_conj,wave_norm,one_mul,Complex.norm_real,le_refl]

private def yKernel (y : Receiver) : ReceiverRow := (yKernel_memLp y).toLp _

/-- Point evaluation of an H² receiver row with its physical Bessel weight. -/
def receiverValue (v : ReceiverRow) (y : Receiver) : ℂ := inner ℂ (yKernel y) v

theorem receiverValue_eq_inverse (v : ReceiverRow) (y : Receiver) :
    receiverValue v y = 𝓕⁻ (fun η : Receiver => ((1+‖η‖^2)⁻¹ : ℝ) • v η) y := by
  rw [receiverValue,L2.inner_def,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [(yKernel_memLp y).coeFn_toLp] with η he
  change yKernel y η = _ at he
  rw [he,RCLike.inner_apply]
  simp only [yKernelFun,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,yWeight,
    Complex.real_smul,smul_eq_mul,wave]
  ring

/-- The physical receiver value represents the native H² Bessel distribution at every
Schwartz test, fixing the precise meaning of the iterated Hilbert norm. -/
theorem receiverValue_represents (v : ReceiverRow) :
    Continuous (receiverValue v) ∧
      ∀ φ : 𝓢(Receiver,ℂ), ofBesselRow 2 v φ = ∫ y, φ y • receiverValue v y := by
  let F (η : Receiver) := yWeight η • v η
  have hi : Integrable F := memLp_one_iff_integrable.mp (yWeight_memLp.smul (Lp.memLp v))
  have he : (receiverValue v) = 𝓕⁻ F := funext (receiverValue_eq_inverse v)
  have hw : MemLp (fun η : Receiver => (yWeight η : ℂ)) 2 volume := yWeight_memLp.ofReal
  let spec : Lp ℂ 1 (volume : Measure Receiver) := hw.toLp _ • v
  have hspec : 𝓕 (ofBesselRow 2 v) = (spec : 𝓢'(Receiver,ℂ)) := by
    rw [ofBesselRow,fourier_besselPotential_eq_smulLeftCLM_fourier_apply,←Lp.fourierInv_toTemperedDistribution_eq,
      fourier_fourierInv_eq]
    dsimp only [spec]
    have eweight : (fun ξ : Receiver => (((1+‖ξ‖^2)^(-(2:ℝ)/2) : ℝ) : ℂ)) =
        fun η => (yWeight η : ℂ) := by
      funext η
      simp only [show -(2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,yWeight]
    have htemp : (fun η : Receiver => (yWeight η : ℂ)).HasTemperateGrowth := by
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
      have hc : Continuous (fun p : Receiver × Receiver => (-innerₗ Receiver) p.1 p.2) := continuous_inner.neg
      simpa [SchwartzMap.fourierInv_coe,Real.fourierInv_eq,VectorFourier.fourierIntegral,real_inner_comm] using!
        VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ Receiver))
          Real.continuous_fourierChar hc φ.integrable hi
    calc ofBesselRow 2 v φ = (𝓕⁻ (𝓕 (ofBesselRow 2 v))) φ := by rw [fourierInv_fourier_eq]
         _ = ∫ η, (𝓕⁻ φ) η • spec η := by rw [TemperedDistribution.fourierInv_apply, hspec, Lp.toTemperedDistribution_apply]
         _ = ∫ η, (𝓕⁻ φ) η • F η := integral_congr_ae (ha.mono fun η h => congrArg (fun a : ℂ => (𝓕⁻ φ) η • a) h)
         _ = _ := by rw [he];exact swap

private theorem kernel_split {d : ℕ} (X ξ : Tag d) (y η : Receiver) :
    conj (kernelFun (X,y) (ξ,η)) =
      (wave X ξ * CriticalFourier.weight (2*d+2) ξ) * conj (yKernelFun y η) := by
  simp only [kernelFun,mixedWeight,yKernelFun,yWeight,wave,map_mul,Complex.conj_ofReal,
    map_neg,neg_neg, ←Complex.exp_conj,Complex.conj_I]
  push_cast
  rw [show -2*(Real.pi:ℂ)*((inner ℝ ξ X:ℂ)+(inner ℝ η y:ℂ))*(-Complex.I) =
    2*(Real.pi:ℂ)*(inner ℝ ξ X:ℂ)*Complex.I+2*(Real.pi:ℂ)*(inner ℝ η y:ℂ)*Complex.I by ring,
    Complex.exp_add]
  ring

/-- Evaluation at the actual pair (X,y) factors through the same H²-valued trace that
enters the critical radial remainder. -/
theorem representative_eq_receiverValue {d : ℕ} (g : Row d) (X : Tag d) (y : Receiver) :
    representative g (X,y) = receiverValue (tagProfile g X) y := by
  let h : Tag d → ReceiverRow := CriticalFourier.spectrum (n := 2*d+2) (tagRow g)
  have h1 : Integrable h := CriticalFourier.integrable_spectrum (Lp.memLp (tagRow g))
  have hI : Integrable (fun ξ => wave X ξ • h ξ) := by
    apply h1.norm.mono' ((show Measurable (wave X) by unfold wave;fun_prop).aestronglyMeasurable.smul h1.aestronglyMeasurable)
    exact .of_forall fun ξ => by
      change ‖wave X ξ • h ξ‖ ≤ _
      rw [norm_smul,wave_norm,one_mul]
  have joint : Integrable (fun p : Chart d => conj (kernelFun (X,y) p) * g p) (volume.prod volume) :=
    (kernelFun_memLp (X,y)).star.integrable_mul (Lp.memLp g)
  rw [representative_eq_integral,receiverValue,tagProfile,Real.fourierInv_eq']
  change (∫ p : Chart d, conj (kernelFun (X,y) p) * g p ∂volume.prod volume) =
    ((innerSL ℂ (yKernel y)).restrictScalars ℝ) (∫ ξ, wave X ξ • h ξ)
  rw [integral_prod _ joint,←ContinuousLinearMap.integral_comp_comm _ hI]
  apply integral_congr_ae
  filter_upwards [tagRow_slice g] with ξ hξ
  change _ = inner ℂ (yKernel y) (wave X ξ • ((CriticalFourier.weight (2*d+2) ξ : ℂ) • tagRow g ξ))
  rw [inner_smul_right,inner_smul_right,L2.inner_def,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hξ,(yKernel_memLp y).coeFn_toLp] with η hg hy
  change yKernel y η = _ at hy
  rw [kernel_split,RCLike.inner_apply,hy,hg]
  ring

/-- The continuous physical H² receiver representative determines its weighted row. -/
theorem receiverValue_injective : Function.Injective receiverValue := by
  intro u v h
  have he : ofBesselRow 2 u = ofBesselRow 2 v := by
    ext φ
    rw [(receiverValue_represents u).2,(receiverValue_represents v).2,h]
  have hb := congrArg (besselPotential Receiver ℂ 2) he
  rw [besselPotential_ofBesselRow,besselPotential_ofBesselRow] at hb
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Receiver) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure Receiver)) (p := 2))
  have eq : 𝓕⁻ u = 𝓕⁻ v := hinj hb
  simpa only [fourier_fourierInv_eq] using congrArg (fun w : ReceiverRow => 𝓕 w) eq

end ThermalCrystals.Ground.MixedSobolev
