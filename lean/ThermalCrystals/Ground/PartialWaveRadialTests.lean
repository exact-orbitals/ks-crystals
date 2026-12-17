import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Averaging test functions over the orthogonal group

Averaging over linear isometries preserves smoothness even at the origin.
The average has the same radial support bound as the original test.
-/
noncomputable section
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground.PartialWaveTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

private abbrev Rot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := unitary (E →L[ℝ] E)

private theorem compact_rot : IsCompact (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  refine (isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun A hA => ?_
  simp [mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hA]

private instance : CompactSpace (Rot E) := isCompact_iff_compactSpace.mp compact_rot
private local instance opMeasurable : MeasurableSpace (E →L[ℝ] E) := borel _
private local instance opBorel : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩

private def rotHaar : Measure (Rot E) :=
  (Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts (Rot E))).inv

private instance : IsProbabilityMeasure (rotHaar (E:=E)) where
  measure_univ := by
    rw [rotHaar, Measure.inv_apply, inv_univ]
    exact Measure.haarMeasure_self

private instance : (rotHaar (E:=E)).IsMulRightInvariant := by unfold rotHaar; infer_instance

/-- The normalized rotation average of a scalar test. -/
def average (φ : E → ℝ) (x : E) : ℝ :=
  ∫ U : Rot E, φ ((U : E →L[ℝ] E) x) ∂rotHaar

/-- The average is constant on each sphere, including the radius-zero sphere. -/
theorem average_radial (φ : E → ℝ) {x y : E} (h : ‖x‖ = ‖y‖) : average φ x = average φ y := by
  let L := (ℝ ∙ (x-y))ᗮ.reflection
  let V : Rot E := Unitary.linearIsometryEquiv.symm L
  have hv : (V : E →L[ℝ] E) x = y := by
    change L x = y
    exact Submodule.reflection_sub h
  rw [← hv]
  exact (integral_mul_right_eq_self (μ := rotHaar) (fun U : Rot E => φ ((U : E →L[ℝ] E) x)) V).symm

/-- A bound on the support is preserved under averaging. -/
theorem average_support_ball (φ : E → ℝ) {r : ℝ} (hs : Function.support φ ⊆ closedBall 0 r) :
    Function.support (average φ) ⊆ closedBall 0 r := by
  intro x hx
  by_contra out
  apply hx
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro U
  apply Function.notMem_support.mp
  intro mem
  have hn := (Unitary.linearIsometryEquiv U).norm_map x
  change ‖(U : E →L[ℝ] E) x‖ = ‖x‖ at hn
  apply out
  simpa only [Metric.mem_closedBall, dist_zero_right, hn] using hs mem

theorem average_hasCompactSupport {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (average φ) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp hφ.isBounded
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    (average_support_ball φ ((subset_tsupport φ).trans hr))

private def opMeasure : Measure (E →L[ℝ] E) := Measure.map Subtype.val (rotHaar (E:=E))

private theorem compactIntegral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : (E →L[ℝ] E) → B) :
    ∫ A in (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)), g A ∂opMeasure =
      ∫ U : Rot E, g U.val ∂rotHaar := by
  rw [opMeasure, (MeasurableEmbedding.subtype_coe isClosed_unitary.measurableSet).setIntegral_map]
  change (∫ U : Rot E in {U : Rot E | U.val ∈ unitary (E →L[ℝ] E)}, g U.val ∂rotHaar) = _
  rw [show {U : Rot E | U.val ∈ unitary (E →L[ℝ] E)} = univ from eq_univ_of_forall (fun U => U.property), setIntegral_univ]

private theorem opMass : opMeasure (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) ≠ ⊤ := by
  rw [opMeasure, Measure.map_apply measurable_subtype_coe isClosed_unitary.measurableSet]
  exact measure_ne_top _ _

/-- Rotation averaging preserves global smoothness. -/
theorem average_contDiff {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (average φ) := by
  let f (x : E) (A : E →L[ℝ] E) := φ (A x)
  have s : ContDiff ℝ ∞ f.uncurry := hφ.comp (contDiff_snd.clm_apply contDiff_fst)
  have h := s.parametric_integral compact_rot (Subset.rfl) opMass
  change ContDiff ℝ ∞ (fun x => ∫ U : Rot E, φ ((U : E →L[ℝ] E) x) ∂rotHaar)
  simpa only [compactIntegral, f] using h


private abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem partial_smooth {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E × Op E → B} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : E × Op E => fderiv ℝ (fun x => F (x,p.2)) p.1) := by
  apply ContDiff.fderiv (m := ∞) (f := fun (p : E × Op E) (x : E) => F (x,p.2)) _ contDiff_fst (by simp)
  exact hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))

private theorem fderiv_average_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : E × Op E → B} (hF : ContDiff ℝ ∞ F) (x : E) :
    fderiv ℝ (fun z => ∫ U : Rot E, F (z,U.val) ∂rotHaar) x =
      ∫ U : Rot E, fderiv ℝ (fun z => F (z,U.val)) x ∂rotHaar := by
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ)
    (f := fun (z : E) (A : Op E) => F (z,A)) (x₀ := x)
    univ_mem compact_rot opMass (Subset.rfl) (hF.of_le (by simp)).contDiffOn
  simp_rw [compactIntegral] at h
  exact h.fderiv

omit [Nontrivial E] in
private theorem laplacian_linearIsometry {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : E ≃ₗᵢ[ℝ] E) (x : E) :
    Laplacian.laplacian (φ ∘ L) x = Laplacian.laplacian φ (L x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ ∘ L) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (b.map L)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show φ ∘ L = φ ∘ (L.toContinuousLinearEquiv.toContinuousLinearMap : E →L[ℝ] E) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem rotIntegrable {B : Type*} [NormedAddCommGroup B] {f : Rot E → B} (hf : Continuous f) :
    Integrable f rotHaar := integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- Laplace commutes with the rotation average at every point, including the origin. -/
theorem laplacian_average {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E) :
    Laplacian.laplacian (average φ) x = average (Laplacian.laplacian φ) x := by
  let F (p : E × Op E) := φ (p.2 p.1)
  let F' (p : E × Op E) := fderiv ℝ (fun z => F (z,p.2)) p.1
  let F'' (p : E × Op E) := fderiv ℝ (fun z => F' (z,p.2)) p.1
  have hF : ContDiff ℝ ∞ F := hφ.comp (contDiff_snd.clm_apply contDiff_fst)
  have hF' : ContDiff ℝ ∞ F' := partial_smooth hF
  have hF'' : ContDiff ℝ ∞ F'' := partial_smooth hF'
  have first : fderiv ℝ (average φ) = fun z => ∫ U : Rot E, F' (z,U.val) ∂rotHaar :=
    funext (fderiv_average_integral hF)
  have second : fderiv ℝ (fderiv ℝ (average φ)) x = ∫ U : Rot E, F'' (x,U.val) ∂rotHaar := by
    rw [first]
    exact fderiv_average_integral hF' x
  have cont : Continuous (fun U : Rot E => F'' (x,U.val)) :=
    hF''.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  let b := stdOrthonormalBasis ℝ E
  have each (i : Fin (Module.finrank ℝ E)) :
      iteratedFDeriv ℝ 2 (average φ) x ![b i,b i] =
        ∫ U : Rot E, iteratedFDeriv ℝ 2 (fun z => φ ((U : Op E) z)) x ![b i,b i] ∂rotHaar := by
    simp_rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change ((fderiv ℝ (fderiv ℝ (average φ)) x) (b i)) (b i) =
      ∫ U : Rot E, ((F'' (x,U.val)) (b i)) (b i) ∂rotHaar
    rw [second]
    have hi := ContinuousLinearMap.integral_apply (𝕜:=ℝ) (μ:=rotHaar)
      (φ := fun U : Rot E => F'' (x,U.val)) (rotIntegrable cont) (b i)
    exact (congrArg (fun T : E →L[ℝ] ℝ => T (b i)) hi).trans
      (ContinuousLinearMap.integral_apply (𝕜:=ℝ) (μ:=rotHaar)
        (φ := fun U : Rot E => F'' (x,U.val) (b i)) (rotIntegrable (cont.clm_apply continuous_const)) (b i))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (average φ) b]
  simp_rw [each]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    apply ae_of_all
    intro U
    change ∑ i, iteratedFDeriv ℝ 2 (φ ∘ (Unitary.linearIsometryEquiv U)) x ![b i,b i] = _
    rw [← congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (φ ∘ (Unitary.linearIsometryEquiv U)) b) x]
    exact laplacian_linearIsometry hφ _ _
  · intro i _
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      using rotIntegrable ((cont.clm_apply (continuous_const (y:=b i))).clm_apply
        (continuous_const (y:=b i)))


section Pairing

variable [MeasurableSpace E] [BorelSpace E] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

/-- Against radial locally integrable data, averaging the compact test does not change
its Bochner pairing. No value of the data at the origin is prescribed. -/
private theorem integral_average_radial_compact {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {r : ℝ} (hs : Function.support φ ⊆ closedBall 0 r)
    {V : E → H} (hv : IntegrableOn V (closedBall 0 r) volume) (rad : ∀ x y : E, ‖x‖ = ‖y‖ → V x = V y) :
    (∫ x, average φ x • V x) = ∫ x, φ x • V x := by
  classical
  let B := closedBall (0:E) r
  let v := B.indicator V
  have inB : Function.support φ ⊆ B := hs
  have vi : Integrable v volume := hv.integrable_indicator
    measurableSet_closedBall
  have cut {g : E → ℝ} (s : Function.support g ⊆ B) (x : E) : g x • v x = g x • V x := by
    by_cases hx : x ∈ B
    · rw [show v x = V x from Set.indicator_of_mem hx _]
    · rw [show g x = 0 from Function.notMem_support.mp (fun hz => hx (s hz)), zero_smul, zero_smul]
  have vr (U : Rot E) (x : E) : v ((U : Op E) x) = v x := by
    have hn : ‖(U : Op E) x‖ = ‖x‖ := (Unitary.linearIsometryEquiv U).norm_map x
    by_cases hx : x ∈ B
    · have hu : (U : Op E) x ∈ B := by simpa [B,mem_closedBall,hn] using hx
      simp only [v, Set.indicator_of_mem hu, Set.indicator_of_mem hx, rad _ _ hn]
    · have hu : (U : Op E) x ∉ B := by simpa [B,mem_closedBall,hn] using hx
      simp only [v, Set.indicator_of_notMem hu, Set.indicator_of_notMem hx]
  have ct : Continuous fun p : E × Rot E => φ (p.2.val p.1) :=
    hφ.comp ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  have it : Integrable (fun p : E × Rot E => φ (p.2.val p.1) • v p.1) (volume.prod rotHaar) := by
    apply ((vi.norm.const_mul C).comp_fst rotHaar).mono'
      (ct.aestronglyMeasurable.smul (vi.comp_fst rotHaar).aestronglyMeasurable)
    exact ae_of_all _ fun p => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  calc
    (∫ x, average φ x • V x) = ∫ x, average φ x • v x :=
      integral_congr_ae (ae_of_all _ fun x => (cut (average_support_ball φ inB) x).symm)
    _ = ∫ x, ∫ U : Rot E, φ (U.val x) • v x ∂rotHaar :=
      integral_congr_ae (ae_of_all _ fun x => (integral_smul_const (fun U : Rot E => φ (U.val x)) (v x)).symm)
    _ = ∫ U : Rot E, ∫ x, φ (U.val x) • v x ∂volume ∂rotHaar := integral_integral_swap it
    _ = ∫ _ : Rot E, (∫ x, φ x • v x) ∂rotHaar := by
      apply integral_congr_ae (ae_of_all _ fun U => ?_)
      have h := (Unitary.linearIsometryEquiv U).measurePreserving.integral_comp
        (Unitary.linearIsometryEquiv U).toHomeomorph.measurableEmbedding (fun x => φ x • v x)
      exact (integral_congr_ae (ae_of_all _ fun x => congrArg (φ (U.val x) • ·) (vr U x).symm)).trans h
    _ = ∫ x, φ x • V x := by
      rw [integral_const, probReal_univ, one_smul]
      exact integral_congr_ae (ae_of_all _ fun x => cut inB x)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_test_continuous {φ : E → ℝ} (h : ContDiff ℝ ∞ φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (h.continuous_iteratedFDeriv (by simp))

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_tsupport (φ : E → ℝ) :
    tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra out
  have hn : x ∉ Function.support (iteratedFDeriv ℝ 2 φ) :=
    fun mem => out (tsupport_iteratedFDeriv_subset 2 (subset_tsupport _ mem))
  apply hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [Function.notMem_support.mp hn]

/-- The same reduction on an open Euclidean ball only uses local integrability in that ball.
A compact test can meet the origin; its support and the averaged support stay in the ball. -/
theorem weak_laplacian_ball_of_radial_tests {R : ℝ} (hR : 0 < R) {V F : E → H}
    (hV : LocallyIntegrableOn V (ball 0 R) volume) (hF : LocallyIntegrableOn F (ball 0 R) volume)
    (rV : ∀ x y : E, ‖x‖ = ‖y‖ → V x = V y) (rF : ∀ x y : E, ‖x‖ = ‖y‖ → F x = F y)
    (weak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∀ x y : E, ‖x‖ = ‖y‖ → φ x = φ y) →
      (∫ x, Laplacian.laplacian φ x • V x) = ∫ x, φ x • F x) :
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∫ x, Laplacian.laplacian φ x • V x) = ∫ x, φ x • F x := by
  intro φ hφ hc hin
  obtain ⟨r,hr,sub⟩ : ∃ r < R, tsupport φ ⊆ closedBall (0:E) r := by
    by_cases ne : (tsupport φ).Nonempty
    · obtain ⟨z,hz,largest⟩ := hc.exists_isMaxOn ne continuous_norm.continuousOn
      refine ⟨‖z‖,by simpa [mem_ball] using hin hz,fun x hx => ?_⟩
      simpa [mem_closedBall] using largest hx
    · exact ⟨0,hR,fun x hx => (ne ⟨x,hx⟩).elim⟩
  have sub' : closedBall (0:E) r ⊆ ball 0 R := closedBall_subset_ball hr
  have hφS := (subset_tsupport φ).trans sub
  have cs : tsupport (average φ) ⊆ ball 0 R :=
    (closure_minimal (average_support_ball φ hφS) isClosed_closedBall).trans sub'
  have hiV := hV.integrableOn_compact_subset sub' (isCompact_closedBall _ _)
  have hiF := hF.integrableOn_compact_subset sub' (isCompact_closedBall _ _)
  have he := weak (average φ) (average_contDiff hφ) (average_hasCompactSupport hc) cs
    (fun _ _ hh => average_radial φ hh)
  have cd := hc.of_isClosed_subset isClosed_closure (laplacian_tsupport φ)
  have hs := (subset_tsupport (Laplacian.laplacian φ)).trans ((laplacian_tsupport φ).trans sub)
  simpa only [laplacian_average hφ, integral_average_radial_compact (laplacian_test_continuous hφ)
    cd hs hiV rV, integral_average_radial_compact hφ.continuous hc hφS hiF rF] using he

end Pairing
end ThermalCrystals.Ground.PartialWaveTest
