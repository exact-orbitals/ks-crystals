import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Common.Analysis.L2Closedness
import ThermalCrystals.LocalElliptic
import ThermalCrystals.LocalSobolevOperations
import ThermalCrystals.InteriorLocalEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Compact-test gradient comparison on a three-dimensional physical ball. -/
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.InteriorOscillation
open CoulombSystems CoulombSystems.ProbeFree

/-- Smooth real tests supported compactly inside a physical open set. -/
def tests (B : Set Phys) : Submodule ℝ (Phys → ℝ) where
  carrier := testFns B
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,
    (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' a f hf := ⟨contDiff_const.smul hf.1,hf.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩

abbrev ScalarL2 := Lp ℝ 2 (volume : Measure Phys)
abbrev VectorL2 := Lp Phys 2 (volume : Measure Phys)

private theorem test_univ {B : Set Phys} (φ : tests B) : (φ : Phys → ℝ) ∈ testFns univ :=
  ⟨φ.property.1,φ.property.2.1,subset_univ _⟩

def value {B : Set Phys} (φ : tests B) : ScalarL2 := (test_memLp (test_univ φ)).toLp φ

/-- The physical gradients of tests are a linear space in vector-valued L². -/
def testGrad (B : Set Phys) : tests B →ₗ[ℝ] VectorL2 where
  toFun φ := (test_gradient_memLp (test_univ φ)).toLp (gradient (φ : Phys → ℝ))
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [((test_gradient_memLp (test_univ (φ+ψ))).coeFn_toLp),
      Lp.coeFn_add ((test_gradient_memLp (test_univ φ)).toLp _) ((test_gradient_memLp (test_univ ψ)).toLp _),
      (test_gradient_memLp (test_univ φ)).coeFn_toLp,(test_gradient_memLp (test_univ ψ)).coeFn_toLp]
      with x hx hsum hφ hψ
    rw [hx,hsum]
    simp only [Pi.add_apply,hφ,hψ,Submodule.coe_add]
    unfold gradient
    rw [fderiv_add (φ.property.1.differentiable (by simp) x) (ψ.property.1.differentiable (by simp) x),map_add]
  map_smul' a φ := by
    apply Lp.ext
    filter_upwards [(test_gradient_memLp (test_univ (a • φ))).coeFn_toLp,
      Lp.coeFn_smul a ((test_gradient_memLp (test_univ φ)).toLp _),
      (test_gradient_memLp (test_univ φ)).coeFn_toLp] with x hx hs hφ
    rw [RingHom.id_apply,hx,hs]
    simp only [Pi.smul_apply,hφ,Submodule.coe_smul]
    unfold gradient
    rw [fderiv_const_smul (φ.property.1.differentiable (by simp) x),map_smul]

/-- The Dirichlet Poincaré factor supplied by the Euclidean Sobolev inequality. -/
def poincareFactor (c : Phys) (r : ℝ) : ℝ≥0 :=
  eLpNormLESNormFDerivOfLeConst ℝ volume (Metric.ball c r) 2 2

theorem test_dirichlet_poincare (c : Phys) (r : ℝ) (φ : tests (Metric.ball c r)) :
    ‖value φ‖ ≤ (poincareFactor c r : ℝ)*‖testGrad _ φ‖ := by
  have hd : MemLp (fderiv ℝ (φ : Phys → ℝ)) 2 volume :=
    (φ.property.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (φ.property.2.1.fderiv ℝ)
  have he := eLpNorm_le_eLpNorm_fderiv (volume : Measure Phys) (φ.property.1.of_le (by simp))
    ((subset_tsupport _).trans φ.property.2.2) (p := (2:ℝ≥0)) (by norm_num) (by simp; norm_num) Metric.isBounded_ball
  have hg : eLpNorm (gradient (φ : Phys → ℝ)) 2 volume = eLpNorm (fderiv ℝ (φ : Phys → ℝ)) 2 volume := by
    apply eLpNorm_congr_norm_ae (test_gradient_memLp (test_univ φ)).aestronglyMeasurable hd.aestronglyMeasurable
    exact ae_of_all _ fun x => by simp [gradient]
  change ‖(test_memLp (test_univ φ)).toLp _‖ ≤ _*‖(test_gradient_memLp (test_univ φ)).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp,hg]
  simpa only [ENNReal.coe_ofNat,ENNReal.toReal_mul,ENNReal.coe_toReal,poincareFactor] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hd.eLpNorm_ne_top) he

/-- Closed space of gradients of Dirichlet variations. Membership in its orthogonal
complement is the distributional zero-divergence condition on the physical ball. -/
def variations (B : Set Phys) : Submodule ℝ VectorL2 := (testGrad B).range.topologicalClosure

/-- Harmonic flux comparison with scalar forcing. The weak identity involves only
smooth compact tests. The coefficient-freezing error is the L² norm of the actual
difference between the flux and the frozen-coefficient gradient. -/
theorem harmonic_comparison (c : Phys) (r : ℝ) (D flux : VectorL2) (F : ScalarL2) {a : ℝ}
    (ha : 0 < a) (hweak : ∀ φ : tests (Metric.ball c r),
      inner ℝ flux (testGrad _ φ) = inner ℝ F (value φ)) :
    ∃ H : VectorL2, D-H ∈ variations (Metric.ball c r) ∧
      (∀ φ : tests (Metric.ball c r), inner ℝ H (testGrad _ φ) = 0) ∧
      a*‖D-H‖ ≤ ‖a • D - flux‖ + (poincareFactor c r : ℝ)*‖F‖ := by
  let B := Metric.ball c r
  let V := variations B
  let : CompleteSpace V := (testGrad B).range.isClosed_topologicalClosure.completeSpace_coe
  let P := V.starProjection D
  let H := D-P
  have hP : P ∈ V := V.orthogonalProjectionOnto D |>.property
  have hH := V.starProjection_inner_eq_zero D
  let C := ‖a • D-flux‖+(poincareFactor c r : ℝ)*‖F‖
  have htest (φ : tests B) : |inner ℝ (a • D) (testGrad B φ)| ≤ C*‖testGrad B φ‖ := by
    have h := abs_real_inner_le_norm (a • D-flux) (testGrad B φ)
    have he : inner ℝ (a • D) (testGrad B φ) = inner ℝ (a • D-flux) (testGrad B φ) +
        inner ℝ F (value φ) := by rw [inner_sub_left,hweak]; ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ ‖a • D-flux‖*‖testGrad B φ‖ + ‖F‖*‖value φ‖ := add_le_add h (abs_real_inner_le_norm _ _)
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left (test_dirichlet_poincare c r φ) (norm_nonneg F)
        dsimp only [C]; nlinarith only [hp]
  have hext (p : VectorL2) (hp : p ∈ V) : |inner ℝ (a • D) p| ≤ C*‖p‖ := by
    have hclosed : IsClosed {p : VectorL2 | |inner ℝ (a • D) p| ≤ C*‖p‖} :=
      isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
    apply closure_minimal _ hclosed hp
    rintro _ ⟨φ,rfl⟩
    exact htest φ
  refine ⟨H,by simpa only [H,sub_sub_cancel] using hP,fun φ =>
    hH _ ((testGrad B).range.le_topologicalClosure ⟨φ,rfl⟩),?_⟩
  have h0 := hH P hP
  change inner ℝ (D-P) P = 0 at h0
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at h0
  have h := hext P hP
  rw [real_inner_smul_left,h0,abs_of_nonneg (mul_nonneg ha.le (sq_nonneg _))] at h
  change a * ‖D - (D-P)‖ ≤ C
  rw [sub_sub_cancel]
  by_cases hp : ‖P‖ = 0
  · rw [hp,mul_zero]; dsimp only [C]; positivity
  · apply (le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)))
    nlinarith only [h]

/-- A ball of radius r has a Dirichlet Poincaré factor exactly r times the
unit-ball factor in this estimate. -/
theorem poincareFactor_scale (c : Phys) {r : ℝ} (hr : 0 < r) :
    (poincareFactor c r : ℝ) = r * (poincareFactor 0 1 : ℝ) := by
  unfold poincareFactor eLpNormLESNormFDerivOfLeConst
  simp only [NNReal.coe_mul,NNReal.coe_rpow,ENNReal.coe_toNNReal_eq_toReal]
  have hdim : Module.finrank ℝ Phys = 3 := by simp
  have hex : (1/((2:ℝ≥0):ℝ) - 1/(((((2:ℝ≥0)⁻¹ - (↑(Module.finrank ℝ Phys):ℝ≥0)⁻¹)⁻¹ : ℝ≥0):ℝ))) =
      1/3 := by
    rw [hdim]
    norm_num
    rw [NNReal.coe_sub (by apply (NNReal.coe_le_coe).mp; norm_num)]
    norm_num
  rw [hex,volume.addHaar_ball_of_pos c hr,hdim,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _),Real.mul_rpow (pow_nonneg hr.le _) ENNReal.toReal_nonneg]
  rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
  norm_num
  ring

/-- Small oscillation of the scalar coefficient gives a comparison error
δ‖D‖ plus the radius times the L² norm of the forcing. The weak identity here
is the identity used for the real physical quotient components. Data are
extended by zero outside the ball. -/
theorem frozen_coefficient_comparison (c : Phys) {r a δ : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 ≤ δ)
    (A : Phys → ℝ) (D P : Phys → Phys) (F : Phys → ℝ)
    (hD : MemLp D 2 volume) (hP : MemLp P 2 volume) (hF : MemLp F 2 volume)
    (hout : ∀ᵐ x ∂volume, x ∉ Metric.ball c r → D x = 0)
    (hflux : ∀ᵐ x ∂volume, P x = A x • D x)
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball c r), |a-A x| ≤ δ)
    (hw : ∀ η ∈ testFns (Metric.ball c r), (∫ x, ⟪gradient η x,P x⟫_ℝ) = ∫ x, F x*η x) :
    ∃ H : VectorL2, hD.toLp D-H ∈ variations (Metric.ball c r) ∧
      (∀ η ∈ testFns (Metric.ball c r), (∫ x, ⟪gradient η x,H x⟫_ℝ) = 0) ∧
      a*‖hD.toLp D-H‖ ≤ δ*‖hD.toLp D‖ + r*(poincareFactor 0 1 : ℝ)*‖hF.toLp F‖ := by
  have htest (φ : tests (Metric.ball c r)) :
      inner ℝ (hP.toLp P) (testGrad _ φ) = inner ℝ (hF.toLp F) (value φ) := by
    rw [L2.inner_def,L2.inner_def]
    calc
      _ = ∫ x, ⟪gradient (φ : Phys → ℝ) x,P x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hP.coeFn_toLp,(test_gradient_memLp (test_univ φ)).coeFn_toLp] with x hx hy
        change ⟪(hP.toLp P) x, ((test_gradient_memLp (test_univ φ)).toLp _) x⟫_ℝ = _
        rw [hx,hy,real_inner_comm]
      _ = ∫ x, F x*(φ : Phys → ℝ) x := hw φ φ.property
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp,(test_memLp (test_univ φ)).coeFn_toLp] with x hx hy
        change _ = ⟪(hF.toLp F) x,((test_memLp (test_univ φ)).toLp _) x⟫_ℝ
        rw [hx,hy,Real.inner_apply,mul_comm]
  obtain ⟨H,hdir,hzero,he⟩ := harmonic_comparison c r _ _ _ ha htest
  have hdiff : ‖a • hD.toLp D - hP.toLp P‖ ≤ δ*‖hD.toLp D‖ := by
    have h0 : ‖a • hD.toLp D - hP.toLp P‖ ≤ ‖δ • hD.toLp D‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (a • hD.toLp D) (hP.toLp P),
        Lp.coeFn_smul a (hD.toLp D),Lp.coeFn_smul δ (hD.toLp D),hD.coeFn_toLp,hP.coeFn_toLp,
        hout,hflux,(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hosc] with x hs ha' hδ' hx hy ho hp hc
      simp only [hs,Pi.sub_apply,ha',Pi.smul_apply,hδ',hx,hy,hp,←sub_smul,norm_smul,Real.norm_eq_abs]
      by_cases hb : x ∈ Metric.ball c r
      · exact mul_le_mul_of_nonneg_right ((hc hb).trans (le_abs_self δ)) (norm_nonneg _)
      · simp [ho hb]
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ] using h0
  refine ⟨H,hdir,?_,?_⟩
  · intro η hη
    let φ : tests (Metric.ball c r) := ⟨η,hη⟩
    have hh := hzero φ
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [(test_gradient_memLp (test_univ φ)).coeFn_toLp] with x hx
    change ⟪gradient η x,H x⟫_ℝ = ⟪H x,((test_gradient_memLp (test_univ φ)).toLp _) x⟫_ℝ
    rw [hx,real_inner_comm]
  · rw [poincareFactor_scale c hr] at he
    exact he.trans (add_le_add hdiff le_rfl)

/-- Every element of the closed test-gradient space is an actual weak gradient.
Its primitive is an L² limit of smooth tests in the ball and has zero extension
outside it. This is the gradient realization required for harmonic replacement. -/
theorem variation_has_potential (c : Phys) (r : ℝ) {p : VectorL2}
    (hp : p ∈ variations (Metric.ball c r)) :
    ∃ w : ScalarL2, RealAnalysis.C2WeakGradient.HasWeakGradient w p ∧
      (∀ᵐ x ∂volume, x ∉ Metric.ball c r → w x = 0) ∧
      ‖w‖ ≤ (poincareFactor c r : ℝ)*‖p‖ := by
  let B := Metric.ball c r
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure ((testGrad B).range : Set VectorL2) from hp)
  choose φ hφ using hs
  have hG : Tendsto (fun n => testGrad B (φ n)) atTop (𝓝 p) := by simpa only [hφ] using hlim
  have hvsub (η ξ : tests B) : value (η-ξ) = value η-value ξ := by
    apply Lp.ext
    filter_upwards [(test_memLp (test_univ (η-ξ))).coeFn_toLp,
      Lp.coeFn_sub (value η) (value ξ),(test_memLp (test_univ η)).coeFn_toLp,
      (test_memLp (test_univ ξ)).coeFn_toLp] with x hd hdiff hη hξ
    change ((test_memLp (test_univ (η-ξ))).toLp _) x = _
    rw [hd,hdiff]
    exact (congrArg₂ (fun u v : ℝ => u-v) hη.symm hξ.symm)
  obtain ⟨b,_,hb,hbt⟩ := cauchySeq_iff_le_tendsto_0.mp hG.cauchySeq
  let C := (poincareFactor c r : ℝ)
  have hC : 0 ≤ C := (poincareFactor c r).coe_nonneg
  have hcy : CauchySeq (fun n => value (φ n)) := by
    apply cauchySeq_of_le_tendsto_0 (fun N => C*b N)
    · intro n m N hn hm
      have h := test_dirichlet_poincare c r (φ n - φ m)
      rw [hvsub,map_sub] at h
      rw [dist_eq_norm]
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hb n m N hn hm) hC)
    · simpa only [mul_zero] using hbt.const_mul C
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hcy
  have hwg : RealAnalysis.C2WeakGradient.HasWeakGradient w p := by
    apply CoulombSystems.L2Closedness.weakGradient_closed _ _ _ _ hw hG
    intro n
    exact (RealAnalysis.C2WeakGradient.classical_hasWeakGradient (φ n).property.1).congr_ae
      (test_memLp (test_univ (φ n))).coeFn_toLp.symm
      (test_gradient_memLp (test_univ (φ n))).coeFn_toLp.symm
  refine ⟨w,hwg,?_,?_⟩
  · obtain ⟨σ,_,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
    have hrep : ∀ᵐ x ∂volume, ∀ n, value (φ n) x = (φ n : Phys → ℝ) x :=
      ae_all_iff.mpr fun n => (test_memLp (test_univ (φ n))).coeFn_toLp
    filter_upwards [hae,hrep] with x hx hφx hout
    have hn (n : ℕ) : value (φ n) x = 0 := by
      rw [hφx]; exact image_eq_zero_of_notMem_tsupport (fun h => hout ((φ n).property.2.2 h))
    exact tendsto_nhds_unique hx (by simpa only [hn] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
  · exact le_of_tendsto_of_tendsto' hw.norm (hG.norm.const_mul C) fun n => test_dirichlet_poincare c r (φ n)

/-- The comparison field has a genuine local harmonic potential. Its difference
from U has zero Dirichlet trace in the test-gradient closure, and its gradient
error is controlled by coefficient oscillation and the physical L² forcing. -/
theorem harmonic_replacement (c : Phys) {r a δ : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 ≤ δ)
    (A U : Phys → ℝ) (D P : Phys → Phys) (F : Phys → ℝ)
    (hD : MemLp D 2 volume) (hP : MemLp P 2 volume) (hF : MemLp F 2 volume)
    (hpartial : ∀ i, HasWeakPartialOn U (fun x => D x i) (Metric.ball c r) i)
    (hout : ∀ᵐ x ∂volume, x ∉ Metric.ball c r → D x = 0)
    (hflux : ∀ᵐ x ∂volume, P x = A x • D x)
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball c r), |a-A x| ≤ δ)
    (hw : ∀ η ∈ testFns (Metric.ball c r), (∫ x, ⟪gradient η x,P x⟫_ℝ) = ∫ x, F x*η x) :
    ∃ (w : ScalarL2) (H : VectorL2),
      (∀ᵐ x ∂volume, x ∉ Metric.ball c r → w x = 0) ∧
      (hD.toLp D-H ∈ variations (Metric.ball c r)) ∧
      (∀ i, HasWeakPartialOn (fun x => U x-w x) (fun x => H x i) (Metric.ball c r) i) ∧
      (∀ η ∈ testFns (Metric.ball c r), (∫ x, ⟪gradient η x,H x⟫_ℝ) = 0) ∧
      a*‖hD.toLp D-H‖ ≤ δ*‖hD.toLp D‖ + r*(poincareFactor 0 1 : ℝ)*‖hF.toLp F‖ := by
  obtain ⟨H,hdir,hzero,he⟩ := frozen_coefficient_comparison c hr ha hδ A D P F hD hP hF hout hflux hosc hw
  let p := hD.toLp D-H
  obtain ⟨w,hwg,hws,_⟩ := variation_has_potential c r hdir
  refine ⟨w,H,hws,hdir,?_,hzero,he⟩
  intro i
  have hw0 := AdjointCoulomb.weakPartialOn_univ_of_gradient (Lp.memLp w) (Lp.memLp p) hwg i
  have hwloc := hw0.restrict (subset_univ (Metric.ball c r))
  have hwneg := hwloc.map Metric.isOpen_ball (-(ContinuousLinearMap.id ℝ ℝ))
  have h := (hpartial i).add hwneg Metric.isOpen_ball
  apply h.congr_ae Metric.isOpen_ball
  · filter_upwards with x
    simp [sub_eq_add_neg]
  · apply ae_restrict_of_ae
    filter_upwards [hD.coeFn_toLp,Lp.coeFn_sub (hD.toLp D) H] with x hx hp
    have hcoord := congrArg (fun v : Phys => v i) hp
    change (D x i + (-ContinuousLinearMap.id ℝ ℝ) (p x i)) = _
    simp only [neg_apply,ContinuousLinearMap.id_apply]
    change (p x) i = (hD.toLp D x) i - H x i at hcoord
    rw [hcoord,hx]; ring

/-- The comparison for the actual coordinate weak equation. All L² data, the
forcing, and the coefficient oscillation are needed only on the given ball.
The radius need not be one. -/
theorem ball_harmonic_replacement {c : Phys} {r a δ : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 ≤ δ)
    {A U F : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hpartial : ∀ i, HasWeakPartialOn U (D i) (Metric.ball c r) i)
    (hA : MemLp A ∞ (volume.restrict (Metric.ball c r)))
    (hF : MemLp F 2 (volume.restrict (Metric.ball c r)))
    (hosc : ∀ᵐ x ∂volume.restrict (Metric.ball c r), |a-A x| ≤ δ)
    (hw : Interior.WeakBallEquation c r A F D) :
    let B := Metric.ball c r
    let G := Interior.derivativeField (fun i => B.indicator (D i))
    ∃ (w : ScalarL2) (H : VectorL2),
      (∀ᵐ x ∂volume, x ∉ B → w x = 0) ∧
      (∀ i, HasWeakPartialOn (fun x => U x-w x) (fun x => H x i) B i) ∧
      (∀ η ∈ testFns B, (∫ x, ⟪gradient η x,H x⟫_ℝ) = 0) ∧
      a*lpNorm (fun x => G x - H x) 2 volume ≤
        δ*lpNorm G 2 volume + r*(poincareFactor 0 1 : ℝ)*lpNorm F 2 (volume.restrict B) := by
  intro B G
  let A' := B.indicator A
  let F' := B.indicator F
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hA' : MemLp A' ∞ volume := (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr hA
  have hF' : MemLp F' 2 volume := (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr hF
  have hDi (i : Fin 3) : MemLp (B.indicator (D i)) 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr (hpartial i).2.1
  have hG : MemLp G 2 volume := Interior.field_mem hDi
  have hP : MemLp (fun x => A' x • G x) 2 volume := hA'.smul hG
  have hpd (i : Fin 3) : HasWeakPartialOn U (fun x => G x i) B i := by
    apply (hpartial i).congr_ae Metric.isOpen_ball .rfl
    filter_upwards [ae_restrict_mem hB] with x hx
    simp only [G,Interior.field_coord]
    exact (indicator_of_mem (show x ∈ B from hx) (D i)).symm
  have hout : ∀ᵐ x ∂volume, x ∉ B → G x = 0 := by
    apply ae_of_all
    intro x hx
    ext i
    simp only [G,Interior.field_coord,indicator_of_notMem hx,PiLp.zero_apply]
  have hosc' : ∀ᵐ x ∂volume.restrict B, |a - A' x| ≤ δ := by
    filter_upwards [hosc,ae_restrict_mem hB] with x hx hmem
    simpa only [A',indicator_of_mem hmem] using hx
  obtain ⟨w,H,hws,_,hh,hz,he⟩ := harmonic_replacement c hr ha hδ A' U G
    (fun x => A' x • G x) F' hG hP hF' hpd hout (ae_of_all _ fun _ => rfl) hosc'
    (Interior.weighted_test_equation hw hA (fun i => (hpartial i).2.1))
  refine ⟨w,H,hws,hh,hz,?_⟩
  have hdiff : ((hG.toLp G-H : VectorL2) : Phys → Phys) =ᵐ[volume] fun x => G x-H x := by
    filter_upwards [Lp.coeFn_sub (hG.toLp G) H,hG.coeFn_toLp] with x hs hx
    simp only [hs,Pi.sub_apply,hx]
  simpa only [Lp.norm_def,eLpNorm_congr_ae hdiff,eLpNorm_congr_ae hG.coeFn_toLp,
    eLpNorm_congr_ae hF'.coeFn_toLp,F',eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet,
    toReal_eLpNorm] using he

end ThermalCrystals.InteriorOscillation
