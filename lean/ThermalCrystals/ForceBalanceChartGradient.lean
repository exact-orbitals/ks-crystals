module

public import ThermalCrystals.ForceBalanceChartError
public import ThermalCrystals.GibbsPairsHardySmooth
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # The weak gradient in one electron with a cutoff -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.ForceBalance

private theorem square_add_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : ℕ → X → ℝ) (ma : ∀ m, MemLp (a m) 2 μ) (mb : ∀ m, MemLp (b m) 2 μ)
    (ha : Tendsto (fun m => ∫ x, ‖a m x‖^2 ∂μ) atTop (𝓝 0))
    (hb : Tendsto (fun m => ∫ x, ‖b m x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, ‖a m x+b m x‖^2 ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun m => 2*((∫ x, ‖a m x‖^2 ∂μ) + ∫ x, ‖b m x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero] using (ha.add hb).const_mul 2
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_) h
  have ia := (memLp_two_iff_integrable_sq_norm (ma m).aestronglyMeasurable).mp (ma m)
  have ib := (memLp_two_iff_integrable_sq_norm (mb m).aestronglyMeasurable).mp (mb m)
  have it := (memLp_two_iff_integrable_sq_norm ((ma m).add (mb m)).aestronglyMeasurable).mp ((ma m).add (mb m))
  rw [← integral_add ia ib,← integral_const_mul]
  exact integral_mono it ((ia.add ib).const_mul _) fun x => by
    simp only [Real.norm_eq_abs,sq_abs]
    exact add_sq_le

private theorem square_vec_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : ℕ → X → Phys) (m : ∀ k j, MemLp (fun x => g k x j) 2 μ)
    (h : ∀ j, Tendsto (fun k => ∫ x, ‖g k x j‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖g k x‖^2 ∂μ) atTop (𝓝 0) := by
  have eqn (k) : (∫ x, ‖g k x‖^2 ∂μ) = ∑ j, ∫ x, ‖g k x j‖^2 ∂μ := by
    simp only [EuclideanSpace.real_norm_sq_eq,Real.norm_eq_abs,sq_abs]
    apply integral_finsetSum
    intro j _
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm (m k j).aestronglyMeasurable).mp (m k j)
  simp_rw [eqn]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => h j

/-- For almost every position of the other electrons, a cutoff times a real part of an `H¹`
function is in `H¹` of the electron's position, and its gradient is given by the product rule. -/
theorem chart_column_H1 {n : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin (n+1))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (L : ℂ →L[ℝ] ℝ)
    (v : SpaceSpinL2 S (n+1)) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂tagFibreMeasure S n, RealAnalysis.H1.IsH1Gradient
      (fun y => χ y * L (v (chartTag S i (z,y))))
      (fun y => WithLp.toLp 2 (fun j => gradient χ y j * L (v (chartTag S i (z,y))) +
        χ y * L (hardySectorGradient S v i j (chartTag S i (z,y))))) := by
  obtain ⟨p,d,der,sm,conv,dconv⟩ := sector_smooth_approximation S v hv
  let μ := (tagFibreMeasure S n).prod (volume : Measure Phys)
  let : IsFiniteMeasure (tagFibreMeasure S n) := by unfold tagFibreMeasure; infer_instance
  let p' m (j : Fin 3) := d m i j
  let v' j := hardySectorGradient S v i j
  let A (c : Phys → ℝ) (f : SectorConfig (n+1) → ℂ) (z : TagFibre n × Phys) := c z.2*L (f (chartTag S i z))
  let E (f : SectorConfig (n+1) → ℂ) (df : Fin 3 → SectorConfig (n+1) → ℂ) (z : TagFibre n × Phys) : Phys :=
    WithLp.toLp 2 (fun j => A (fun y => gradient χ y j) f z+A χ (df j) z)
  have gcont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (smooth.continuous_fderiv (by simp))
  have gcomp : HasCompactSupport (gradient χ) :=
    (compact.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Phys).symm)
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨B,hB⟩ := gcomp.exists_bound_of_continuous gcont
  have out (y) (hy : y ∉ hardyChartRegion S b) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy' => hy (inside hy'))
  have gdout (j : Fin 3) (y) (hy : y ∉ hardyChartRegion S b) : gradient χ y j = 0 := by
    rw [gradient,fderiv_of_notMem_tsupport (𝕜:=ℝ) (fun hy' => hy (inside hy')),map_zero]
    rfl
  have bd (j : Fin 3) (y) : |gradient χ y j| ≤ B :=
    (PiLp.norm_apply_le (gradient χ y) j).trans (hB y)
  have gm (j : Fin 3) : Measurable fun y => gradient χ y j := (by fun_prop : Continuous (fun x : Phys => x j)).measurable.comp gcont.measurable
  have mm := (chartTag_preserving S b i).measurable
  let F := SectorConfig (n+1) → ℂ
  have mA {c : Phys → ℝ} {f : F} (mc : Measurable c) (mf : Measurable f) : Measurable (A c f) :=
    (mc.comp measurable_snd).mul (L.continuous.measurable.comp (mf.comp mm))
  have mE {f : F} {df : Fin 3 → F} (mf : Measurable f) (md : ∀ j, Measurable (df j)) : Measurable (E f df) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => (mA (gm j) mf).add (mA smooth.continuous.measurable (md j)))
  have data {c : Phys → ℝ} (mc : Measurable c) {C : ℝ} (bd : ∀ y, |c y| ≤ C)
      (zero : ∀ y ∉ hardyChartRegion S b, c y=0) (u : ℕ → C(SectorConfig (n+1),ℂ))
      (w : SpaceSpinL2 S (n+1)) (lim : Tendsto (fun m => continuousSectorLp S (u m)) atTop (𝓝 w)) :
      (∀ m, MemLp (A c (u m)) 2 μ) ∧ MemLp (A c w) 2 μ ∧
      Tendsto (fun m => ∫ z, ‖A c (u m) z-A c w z‖^2 ∂μ) atTop (𝓝 0) :=
    ⟨fun m => (chart_square_bound S b i c mc bd zero L (continuousSectorLp S (u m)) _ (u m).continuous.measurable
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) _ (u m)).symm).1,
     (chart_square_bound S b i c mc bd zero L w _ (Lp.stronglyMeasurable w).measurable .rfl).1,
     chart_component_convergence S b i c mc bd zero L u w lim⟩
  have a := data smooth.continuous.measurable hC out p v conv
  have b' j := data (gm j) (bd j) (gdout j) p v conv
  have d' j := data smooth.continuous.measurable hC out (fun m => p' m j) (v' j) (dconv i j)
  let Eg m := E (p m) (fun j => p' m j)
  let Ev := E v (fun j => v' j)
  have mw m : MemLp (Eg m) 2 μ := MemLp.of_eval_piLp fun j => ((b' j).1 m).add ((d' j).1 m)
  have mv : MemLp Ev 2 μ := MemLp.of_eval_piLp fun j => (b' j).2.1.add (d' j).2.1
  refine closed_H1_slices (tagFibreMeasure S n) (fun m => A χ (p m)) Eg (A χ v) Ev
    (fun m => (mA smooth.continuous.measurable (p m).continuous.measurable).stronglyMeasurable)
    (fun m => (mE (p m).continuous.measurable (fun j => (p' m j).continuous.measurable)).stronglyMeasurable)
    (mA smooth.continuous.measurable (Lp.stronglyMeasurable v).measurable).stronglyMeasurable
    (mE (Lp.stronglyMeasurable v).measurable (fun j => (Lp.stronglyMeasurable (v' j)).measurable)).stronglyMeasurable
    a.1 mw a.2.1 mv ?_ a.2.2 ?_
  · intro m
    apply ae_of_all
    intro z
    let f := fun y => L (p m (chartTag S i (z,y)))
    have hs : ContDiff ℝ ∞ f := L.contDiff.comp (sm m i z.2 z.1)
    have test := RealAnalysis.WeakGradient.classical_hasWeakGradient (smooth.mul hs)
    have derG : gradient (fun y => χ y*f y) = (fun y => Eg m (z,y)) := by
      funext y
      ext j
      rw [RealAnalysis.FormBoundExtension.gradient_mul (smooth.differentiable (by simp)) (hs.differentiable (by simp))]
      have h := slice_gradient_component S (der m) i z.2 z.1 y (sm m i z.2 z.1) L j
      change _*gradient f y j + _*gradient χ y j = _
      change gradient f y j = L (p' m j (chartTag S i (z,y))) at h
      rw [h]
      dsimp [Eg,E,A,p',f,chartTag]
      ring
    rw [← derG]
    refine ⟨(smooth.mul hs).continuous.memLp_of_hasCompactSupport compact.mul_right,
      AdjointCoulomb.gradient_test_memLp (smooth.mul hs) compact.mul_right,test⟩
  · apply square_vec_limit μ _ (fun m j => ((mw m).sub mv).eval_piLp j)
    intro j
    have h := square_add_limit μ (fun m => A (fun y => gradient χ y j) (p m) - A (fun y => gradient χ y j) v)
      (fun m => A χ (p' m j) - A χ (v' j)) (fun m => ((b' j).1 m).sub (b' j).2.1)
      (fun m => ((d' j).1 m).sub (d' j).2.1) (b' j).2.2 (d' j).2.2
    convert h using 3 with m _
    funext z
    let c := fun y => gradient χ y j
    change ‖(A c (p m) z+A χ (p' m j) z)-(A c v z+A χ (v' j) z)‖^2 =
      ‖(A c (p m) z-A c v z)+(A χ (p' m j) z-A χ (v' j) z)‖^2
    rw [show (A c (p m) z+A χ (p' m j) z)-(A c v z+A χ (v' j) z) =
      (A c (p m) z-A c v z)+(A χ (p' m j) z-A χ (v' j) z) from by ring]

end ThermalCrystals.ForceBalance
