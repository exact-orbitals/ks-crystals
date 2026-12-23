module

public import ThermalCrystals.TagFibreChart
public import ThermalCrystals.ForceBalanceSliceLimit
public import ThermalCrystals.L2Norm

/-! # Convergence in one electron for fixed other electrons

Convergence in `L²` of many-electron functions gives convergence in mean square of their localized
restrictions to one electron in Euclidean space. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ThermalCrystals.ForceBalance
open Interacting

/-- The squared `L²` norm of a localized real part in one electron is bounded by the squared norm
of the many-electron function. -/
theorem chart_square_bound {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1))
    (c : Phys → ℝ) (mc : Measurable c) {C : ℝ} (bc : ∀ y, |c y| ≤ C)
    (support : ∀ y ∉ hardyChartRegion S b, c y = 0) (L : ℂ →L[ℝ] ℝ)
    (v : SpaceSpinL2 S (n+1)) (f : SectorConfig (n+1) → ℂ) (mf : Measurable f)
    (rep : f =ᵐ[fermionConfigMeasure S (n+1)] v) :
    let F := fun z : TagFibre n × Phys => c z.2 * L (f (chartTag S i z))
    let μ := (tagFibreMeasure S n).prod volume
    MemLp F 2 μ ∧ ∫ z, ‖F z‖^2 ∂μ ≤ (C*‖L‖)^2 * ‖v‖^2 := by
  intro F μ
  let m := tagFibreMeasure S n
  let : IsFiniteMeasure m := by dsimp only [m,tagFibreMeasure]; infer_instance
  let D := hardyChartRegion S b
  let U : Set (TagFibre n × Phys) := univ ×ˢ D
  let ν := m.prod (volume.restrict D)
  let P := chartTag_preserving S b i
  have measD : MeasurableSet D := (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have measU : MeasurableSet U := MeasurableSet.univ.prod measD
  have restr : μ.restrict U = ν := by
    simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=m) (ν:=volume) (univ : Set (TagFibre n)) D).symm
  have measF : Measurable F := (mc.comp measurable_snd).mul (L.continuous.measurable.comp (mf.comp P.measurable))
  let H z := ‖F z‖^2
  let J q := ‖v q‖^2
  have zero : U.indicator H = H := by
    funext z
    by_cases h : z ∈ U
    · exact indicator_of_mem h H
    · rw [indicator_of_notMem h]
      simp only [H,F,support _ (fun hy => h ⟨mem_univ _,hy⟩),zero_mul,norm_zero,zero_pow (by decide : 2≠0)]
  have ji : Integrable J (fermionConfigMeasure S (n+1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have ei := (P.integrable_comp_of_integrable ji).const_mul ((C*‖L‖)^2)
  have dom : H ≤ᵐ[ν] fun z => (C*‖L‖)^2*J (chartTag S i z) := by
    filter_upwards [P.quasiMeasurePreserving.ae rep] with z hz
    have h : ‖F z‖ ≤ C*‖L‖*‖v (chartTag S i z)‖ := by
      simp only [F,norm_mul,Real.norm_eq_abs,hz,mul_assoc]
      exact mul_le_mul (bc _) (L.le_opNorm _) (abs_nonneg _) ((abs_nonneg (c z.2)).trans (bc z.2))
    simpa only [H,J,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hi : Integrable H ν := ei.mono' (measF.norm.pow_const 2).aestronglyMeasurable
    (dom.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg _)).le.trans hz)
  have hi' : Integrable H μ := by
    rw [← zero,integrable_indicator_iff measU,IntegrableOn,restr]
    exact hi
  refine ⟨(memLp_two_iff_integrable_sq_norm measF.aestronglyMeasurable).mpr hi',?_⟩
  change ∫ z, H z ∂μ ≤ _
  rw [← zero,integral_indicator measU,restr]
  apply (integral_mono_ae hi ei dom).trans_eq
  rw [integral_const_mul]
  congr 1
  have h := integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact ji.aestronglyMeasurable)
  rw [P.map_eq] at h
  exact h.symm.trans (integral_norm_sq_Lp v)

/-- If continuous functions converge in `L²`, then so do their localized real parts in one
electron, integrated over the other electrons. -/
theorem chart_component_convergence {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1))
    (c : Phys → ℝ) (mc : Measurable c) {C : ℝ} (bc : ∀ y, |c y| ≤ C)
    (support : ∀ y ∉ hardyChartRegion S b, c y = 0) (L : ℂ →L[ℝ] ℝ)
    (p : ℕ → C(SectorConfig (n+1),ℂ)) (v : SpaceSpinL2 S (n+1))
    (conv : Tendsto (fun m => continuousSectorLp S (p m)) atTop (𝓝 v)) :
    Tendsto (fun m => ∫ z : TagFibre n × Phys,
      ‖c z.2 * L (p m (chartTag S i z)) - c z.2 * L (v (chartTag S i z))‖^2
      ∂(tagFibreMeasure S n).prod volume) atTop (𝓝 0) := by
  let w m := continuousSectorLp S (p m)-v
  have limit : Tendsto (fun m => (C*‖L‖)^2*‖w m‖^2) atTop (𝓝 0) := by
    simpa only [w,sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero] using
      (((conv.sub (tendsto_const_nhds (x:=v))).norm.pow 2).const_mul ((C*‖L‖)^2))
  apply squeeze_zero (fun m => integral_nonneg fun _ => sq_nonneg _) _ limit
  intro m
  have ae : (fun q => p m q-v q) =ᵐ[fermionConfigMeasure S (n+1)] (w m) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (fermionConfigMeasure S (n+1)) (p m),
      Lp.coeFn_sub (continuousSectorLp S (p m)) v] with q hp hw
    exact (congrArg (fun z => z-v q) hp.symm).trans hw.symm
  simpa only [Pi.sub_apply,map_sub,mul_sub] using (chart_square_bound S b i c mc bc support L (w m) _
    ((p m).continuous.measurable.sub (Lp.stronglyMeasurable v).measurable) ae).2

end ThermalCrystals.ForceBalance
