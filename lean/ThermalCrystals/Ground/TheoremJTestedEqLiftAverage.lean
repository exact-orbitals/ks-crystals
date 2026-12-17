import ThermalCrystals.Ground.AxisBootstrapWeakPoisson
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Rotation averages in the first factor of a product chart

Averaging a test on `E × P` over the orthogonal group of `E` keeps it smooth and compactly
supported in a centred ball, and makes it radial in the first factor. On the joint chart the
chart Laplacian commutes with the average, and the average does not change the pairing with
data that are radial in the first factor.
-/

noncomputable section
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground.AxisBootstrap

/-! ## Second directional derivatives -/

section Calculus

variable {Q R : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- The iterated directional derivative is the second derivative in the two directions. -/
theorem fderiv_fderiv_dir {f : Q → ℝ} (hf : ContDiff ℝ ∞ f) (z v w : Q) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

theorem contDiff_fderiv_dir {f : Q → ℝ} (hf : ContDiff ℝ ∞ f) (v : Q) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Directional derivative of a function composed with a continuous linear map. -/
theorem fderiv_dir_comp_clm (M : Q →L[ℝ] R) {f : R → ℝ} (hf : Differentiable ℝ f) (z v : Q) :
    fderiv ℝ (fun x => f (M x)) z v = fderiv ℝ f (M z) (M v) := by
  have h := ((hf (M z)).hasFDerivAt.comp z M.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => f (M x)) z = _ at h
  rw [h]
  rfl

/-- Second directional derivative of a function composed with a continuous linear map. -/
theorem fderiv_dir2_comp_clm (M : Q →L[ℝ] R) {f : R → ℝ} (hf : ContDiff ℝ ∞ f) (z v w : Q) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => f (M y)) x v) z w =
      fderiv ℝ (fun y => fderiv ℝ f y (M v)) (M z) (M w) := by
  have e : (fun x => fderiv ℝ (fun y => f (M y)) x v) =
      fun x => (fun y => fderiv ℝ f y (M v)) (M x) :=
    funext fun x => fderiv_dir_comp_clm M (hf.differentiable (by simp)) x v
  rw [e]
  exact fderiv_dir_comp_clm M ((contDiff_fderiv_dir hf _).differentiable (by simp)) z w

end Calculus

/-! ## Trace of a bilinear form -/

/-- The trace of a bilinear form does not depend on the orthonormal basis. -/
theorem sum_bilin_orthonormalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (v : OrthonormalBasis ι ℝ E) (w : OrthonormalBasis κ ℝ E) :
    ∑ k, B (v k) (v k) = ∑ a, B (w a) (w a) := by
  calc ∑ k, B (v k) (v k) = ∑ k, B (∑ a, ⟪w a, v k⟫_ℝ • w a) (v k) := by
        simp only [w.sum_repr']
    _ = ∑ k, ∑ a, ⟪v k, w a⟫_ℝ * B (w a) (v k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [map_sum, map_smul, real_inner_comm]
    _ = ∑ a, ∑ k, ⟪v k, w a⟫_ℝ * B (w a) (v k) := Finset.sum_comm
    _ = ∑ a, B (w a) (∑ k, ⟪v k, w a⟫_ℝ • v k) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [map_sum, map_smul]
    _ = ∑ a, B (w a) (w a) := by simp only [v.sum_repr']

/-! ## The rotation group and its probability Haar measure -/

section Group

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

private instance : IsProbabilityMeasure (rotHaar (E := E)) where
  measure_univ := by
    rw [rotHaar, Measure.inv_apply, inv_univ]
    exact Measure.haarMeasure_self

private instance : (rotHaar (E := E)).IsMulRightInvariant := by unfold rotHaar; infer_instance

private def opMeasure : Measure (E →L[ℝ] E) := Measure.map Subtype.val (rotHaar (E := E))

private theorem compactIntegral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : (E →L[ℝ] E) → B) :
    ∫ A in (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)), g A ∂opMeasure =
      ∫ U : Rot E, g U.val ∂rotHaar := by
  rw [opMeasure, (MeasurableEmbedding.subtype_coe isClosed_unitary.measurableSet).setIntegral_map]
  change (∫ U : Rot E in {U : Rot E | U.val ∈ unitary (E →L[ℝ] E)}, g U.val ∂rotHaar) = _
  rw [show {U : Rot E | U.val ∈ unitary (E →L[ℝ] E)} = univ from
    eq_univ_of_forall (fun U => U.property), setIntegral_univ]

private theorem opMass : opMeasure (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) ≠ ⊤ := by
  rw [opMeasure, Measure.map_apply measurable_subtype_coe isClosed_unitary.measurableSet]
  exact measure_ne_top _ _

private theorem rotIntegrable {B : Type*} [NormedAddCommGroup B] {f : Rot E → B}
    (hf : Continuous f) : Integrable f rotHaar :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem partial_smooth {Q B : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Q × (E →L[ℝ] E) → B} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : Q × (E →L[ℝ] E) => fderiv ℝ (fun x => F (x, p.2)) p.1) := by
  apply ContDiff.fderiv (m := ∞) (f := fun (p : Q × (E →L[ℝ] E)) (x : Q) => F (x, p.2)) _
    contDiff_fst (by simp)
  exact hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))

private theorem fderiv_integral_rot {Q B : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : Q × (E →L[ℝ] E) → B} (hF : ContDiff ℝ ∞ F) (x : Q) :
    fderiv ℝ (fun z => ∫ U : Rot E, F (z, U.val) ∂rotHaar) x =
      ∫ U : Rot E, fderiv ℝ (fun z => F (z, U.val)) x ∂rotHaar := by
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ)
    (f := fun (z : Q) (A : E →L[ℝ] E) => F (z, A)) (x₀ := x)
    univ_mem compact_rot opMass (Subset.rfl) (hF.of_le (by simp)).contDiffOn
  simp_rw [compactIntegral] at h
  exact h.fderiv

/-! ## The average in the first factor -/

variable {P : Type*}

/-- Average of a test on `E × P` over the rotations of the first factor. -/
def xAverage (φ : E × P → ℝ) (z : E × P) : ℝ :=
  ∫ U : Rot E, φ ((U : E →L[ℝ] E) z.1, z.2) ∂rotHaar

/-- The average is radial in the first factor, including at the origin. -/
theorem xAverage_radial (φ : E × P → ℝ) {x x' : E} (h : ‖x‖ = ‖x'‖) (p : P) :
    xAverage φ (x, p) = xAverage φ (x', p) := by
  let L := (ℝ ∙ (x - x'))ᗮ.reflection
  let V : Rot E := Unitary.linearIsometryEquiv.symm L
  have hv : (V : E →L[ℝ] E) x = x' := by
    change L x = x'
    exact Submodule.reflection_sub h
  unfold xAverage
  dsimp only
  rw [← hv]
  exact (integral_mul_right_eq_self (μ := rotHaar)
    (fun U : Rot E => φ ((U : E →L[ℝ] E) x, p)) V).symm

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [Nontrivial E] [NormedSpace ℝ P] in
private theorem norm_rot (U : Rot E) (z : E × P) : ‖((U : E →L[ℝ] E) z.1, z.2)‖ = ‖z‖ := by
  have hn := (Unitary.linearIsometryEquiv U).norm_map z.1
  change ‖(U : E →L[ℝ] E) z.1‖ = ‖z.1‖ at hn
  simp only [Prod.norm_def, hn]

/-- The average of a smooth test is smooth. -/
theorem xAverage_contDiff {φ : E × P → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (xAverage φ) := by
  let f (z : E × P) (A : E →L[ℝ] E) := φ (A z.1, z.2)
  have s : ContDiff ℝ ∞ f.uncurry :=
    hφ.comp ((contDiff_snd.clm_apply (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have h := s.parametric_integral compact_rot (Subset.rfl) opMass
  change ContDiff ℝ ∞ (fun z : E × P => ∫ U : Rot E, φ ((U : E →L[ℝ] E) z.1, z.2) ∂rotHaar)
  simpa only [compactIntegral, f] using h

omit [NormedSpace ℝ P] in
/-- A centred closed ball bounding the support bounds the support of the average. -/
theorem xAverage_support_subset {φ : E × P → ℝ} {r : ℝ}
    (hs : Function.support φ ⊆ closedBall 0 r) :
    Function.support (xAverage φ) ⊆ closedBall 0 r := by
  intro z hz
  by_contra out
  apply hz
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun U => Function.notMem_support.mp fun mem => out ?_
  have := hs mem
  rw [mem_closedBall, dist_zero_right, norm_rot] at this
  simpa [mem_closedBall, dist_zero_right] using this

/-- The average of a compactly supported test in a centred ball stays compactly supported in
that ball. -/
theorem xAverage_tsupport [FiniteDimensional ℝ P] {φ : E × P → ℝ} (hc : HasCompactSupport φ)
    {ρ : ℝ} (hin : tsupport φ ⊆ ball 0 ρ) :
    HasCompactSupport (xAverage φ) ∧ tsupport (xAverage φ) ⊆ ball 0 ρ := by
  obtain ⟨r, hr, sub⟩ : ∃ r < ρ, tsupport φ ⊆ closedBall (0 : E × P) r := by
    by_cases ne : (tsupport φ).Nonempty
    · obtain ⟨z, hz, largest⟩ := hc.exists_isMaxOn ne continuous_norm.continuousOn
      refine ⟨‖z‖, by simpa [mem_ball] using hin hz, fun x hx => ?_⟩
      simpa [mem_closedBall] using largest hx
    · exact ⟨ρ - 1, by linarith, fun x hx => (ne ⟨x, hx⟩).elim⟩
  have hs := closure_minimal (xAverage_support_subset ((subset_tsupport φ).trans sub))
    isClosed_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (closedBall_subset_ball hr)⟩

end Group

/-! ## The chart Laplacian and the pairing -/

variable {d : ℕ}

private abbrev XRot (d : ℕ) := unitary (Dim (2*d+1) →L[ℝ] Dim (2*d+1))

/-- The chart Laplacian is invariant under rotations of the first factor. -/
theorem laplacian_comp_rot {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (U : XRot d) (z : Chart d) :
    laplacian (fun w : Chart d => φ ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) w.1, w.2)) z =
      laplacian φ ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) := by
  let A : Dim (2*d+1) →L[ℝ] Dim (2*d+1) := U
  let M : Chart d →L[ℝ] Chart d := A.prodMap (ContinuousLinearMap.id ℝ (Dim 1))
  let D := fderiv ℝ (fderiv ℝ φ) (M z)
  have hM (w : Chart d) : M w = (A w.1, w.2) := rfl
  have term (v : Chart d) :
      fderiv ℝ (fun x => fderiv ℝ (fun w : Chart d => φ (A w.1, w.2)) x v) z v = D (M v) (M v) := by
    rw [show (fun w : Chart d => φ (A w.1, w.2)) = fun w => φ (M w) from rfl,
      fderiv_dir2_comp_clm M hφ, fderiv_fderiv_dir hφ]
  have term' (v : Chart d) :
      fderiv ℝ (fun x => fderiv ℝ φ x v) (M z) v = D v v := fderiv_fderiv_dir hφ _ _ _
  let B : Dim (2*d+1) →L[ℝ] Dim (2*d+1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (Dim (2*d+1)) (Chart d) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Dim (2*d+1)) (Dim 1)) ∘L
      (D ∘L ContinuousLinearMap.inl ℝ (Dim (2*d+1)) (Dim 1))
  have hB (a b : Dim (2*d+1)) : B a b = D (a, 0) (b, 0) := rfl
  let b := EuclideanSpace.basisFun (Fin (2*d+1+2)) ℝ
  have tr := sum_bilin_orthonormalBasis B (b.map
    (Unitary.linearIsometryEquiv U)) b
  simp only [OrthonormalBasis.map_apply, hB] at tr
  have L1 : laplacian (fun w : Chart d => φ (A w.1, w.2)) z =
      ∑ i : Coord d, D (M (axis i)) (M (axis i)) := Finset.sum_congr rfl fun i _ => term _
  have L2 : laplacian φ (M z) = ∑ i : Coord d, D (axis i) (axis i) :=
    Finset.sum_congr rfl fun i _ => term' _
  change laplacian (fun w : Chart d => φ (A w.1, w.2)) z = laplacian φ (M z)
  rw [L1, L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => by simp [M, axis])
  simp only [axis, M, ContinuousLinearMap.coe_prodMap', Prod.map_apply]
  have hU (x : Dim (2*d+1)) : Unitary.linearIsometryEquiv U x = A x := by
    exact DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply U) x
  simp only [hU] at tr
  simpa [b] using tr

/-- The chart Laplacian commutes with the average in the first factor. -/
theorem laplacian_xAverage {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Chart d) :
    laplacian (xAverage φ) z = xAverage (laplacian φ) z := by
  let Op := Dim (2*d+1) →L[ℝ] Dim (2*d+1)
  let F (p : Chart d × Op) := φ (p.2 p.1.1, p.1.2)
  let F' (p : Chart d × Op) := fderiv ℝ (fun w => F (w, p.2)) p.1
  let F'' (p : Chart d × Op) := fderiv ℝ (fun w => F' (w, p.2)) p.1
  have hF : ContDiff ℝ ∞ F :=
    hφ.comp ((contDiff_snd.clm_apply (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have hF' : ContDiff ℝ ∞ F' := partial_smooth hF
  have hF'' : ContDiff ℝ ∞ F'' := partial_smooth hF'
  have first : fderiv ℝ (xAverage φ) = fun w => ∫ U : XRot d, F' (w, U.val) ∂rotHaar :=
    funext (fderiv_integral_rot hF)
  have second : fderiv ℝ (fderiv ℝ (xAverage φ)) z = ∫ U : XRot d, F'' (z, U.val) ∂rotHaar := by
    rw [first]
    exact fderiv_integral_rot hF' z
  have cont : Continuous (fun U : XRot d => F'' (z, U.val)) :=
    hF''.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have each (v : Chart d) : fderiv ℝ (fun x => fderiv ℝ (xAverage φ) x v) z v =
      ∫ U : XRot d, fderiv ℝ (fun x => fderiv ℝ (fun w => F (w, U.val)) x v) z v ∂rotHaar := by
    rw [fderiv_fderiv_dir (xAverage_contDiff hφ), second]
    have hi := ContinuousLinearMap.integral_apply (𝕜 := ℝ) (μ := rotHaar)
      (φ := fun U : XRot d => F'' (z, U.val)) (rotIntegrable cont) v
    rw [hi, ContinuousLinearMap.integral_apply (rotIntegrable (cont.clm_apply continuous_const)) v]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    have hU : ContDiff ℝ ∞ (fun w => F (w, U.val)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    exact (fderiv_fderiv_dir hU z v v).symm
  have int (i : Coord d) : Integrable (fun U : XRot d =>
      fderiv ℝ (fun x => fderiv ℝ (fun w => F (w, U.val)) x (axis i)) z (axis i)) rotHaar := by
    refine (rotIntegrable ((cont.clm_apply (continuous_const (y := axis i))).clm_apply
      (continuous_const (y := axis i)))).congr (ae_of_all _ fun U => ?_)
    have hU : ContDiff ℝ ∞ (fun w => F (w, U.val)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    exact (fderiv_fderiv_dir hU z _ _).symm
  simp only [laplacian, each]
  rw [← integral_finsetSum _ fun i _ => int i]
  exact integral_congr_ae (ae_of_all _ fun U => laplacian_comp_rot hφ U z)

/-- Against data radial in the first factor, the average does not change the pairing on a
centred chart ball. -/
theorem setIntegral_xAverage_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {χ : Chart d → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) {ρ : ℝ}
    {v : Chart d → H} (hv : IntegrableOn v (ball 0 ρ))
    (rad : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ → v (X, y) = v (X', y)) :
    ∫ z in ball (0 : Chart d) ρ, xAverage χ z • v z = ∫ z in ball (0 : Chart d) ρ, χ z • v z := by
  let Ω := ball (0 : Chart d) ρ
  let w := Ω.indicator v
  have hw : Integrable w := hv.integrable_indicator measurableSet_ball
  have cut (g : Chart d → ℝ) : ∫ z in Ω, g z • v z = ∫ z, g z • w z := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun z => indicator_smul_apply Ω g v z)
  have wr (U : XRot d) (z : Chart d) :
      w ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) = w z := by
    have hn := norm_rot U z
    by_cases hz : z ∈ Ω
    · have hu : ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) ∈ Ω := by
        simpa [Ω, mem_ball, hn] using hz
      simp only [w]
      have h1 := (Unitary.linearIsometryEquiv U).norm_map z.1
      change ‖(U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1‖ = ‖z.1‖ at h1
      rw [indicator_of_mem hu, indicator_of_mem hz]
      exact rad _ z.1 z.2 h1
    · have hu : ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) ∉ Ω := by
        simpa [Ω, mem_ball, hn] using hz
      simp only [w]
      rw [indicator_of_notMem hu, indicator_of_notMem hz]
  have ct : Continuous fun p : Chart d × XRot d =>
      χ ((p.2 : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) p.1.1, p.1.2) :=
    hχ.comp (((continuous_subtype_val.comp continuous_snd).clm_apply
      (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ
  have it : Integrable (fun p : Chart d × XRot d =>
      χ ((p.2 : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) p.1.1, p.1.2) • w p.1) (volume.prod rotHaar) := by
    apply ((hw.norm.const_mul C).comp_fst rotHaar).mono'
      (ct.aestronglyMeasurable.smul (hw.comp_fst rotHaar).aestronglyMeasurable)
    exact ae_of_all _ fun p => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  rw [cut, cut]
  calc
    (∫ z, xAverage χ z • w z) =
        ∫ z, ∫ U : XRot d, χ ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) • w z ∂rotHaar :=
      integral_congr_ae (ae_of_all _ fun z => (integral_smul_const _ (w z)).symm)
    _ = ∫ U : XRot d, ∫ z, χ ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) • w z ∂volume
        ∂rotHaar := integral_integral_swap it
    _ = ∫ _ : XRot d, (∫ z, χ z • w z) ∂rotHaar := by
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      let L := Unitary.linearIsometryEquiv U
      let e : Chart d ≃ₜ Chart d := L.toHomeomorph.prodCongr (Homeomorph.refl _)
      have hp : MeasurePreserving e := by
        rw [Measure.volume_eq_prod]
        exact L.measurePreserving.prod (MeasurePreserving.id _)
      have h := hp.integral_comp e.measurableEmbedding (fun z => χ z • w z)
      refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans h
      change _ = χ ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2) •
        w ((U : Dim (2*d+1) →L[ℝ] Dim (2*d+1)) z.1, z.2)
      rw [wr]
    _ = ∫ z, χ z • w z := by rw [integral_const, probReal_univ, one_smul]

end ThermalCrystals.Ground.AxisBootstrap
