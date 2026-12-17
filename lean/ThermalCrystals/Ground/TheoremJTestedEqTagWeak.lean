import ThermalCrystals.Ground.GenericTwoTagChartGradient
import ThermalCrystals.Ground.AxisBootstrapWeakPoisson

/-! # Weak Laplacians from two weak gradients, moved to the translated tag chart -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

/-- The trace of the Hessian of a test in the Cartesian coordinates of a product chart. -/
def productChartLaplacian {n : ℕ} (ψ : ProductChartSpace n → ℝ) (x : ProductChartSpace n) : ℝ :=
  ∑ j, fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)

theorem productChartLaplacian_continuous {n : ℕ} {ψ : ProductChartSpace n → ℝ}
    (sm : ContDiff ℝ ∞ ψ) : Continuous (productChartLaplacian ψ) :=
  continuous_finsetSum _ fun _ _ =>
    (((sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
      (by simp)).clm_apply continuous_const

theorem productChartLaplacian_hasCompactSupport {n : ℕ} {ψ : ProductChartSpace n → ℝ}
    (hc : HasCompactSupport ψ) : HasCompactSupport (productChartLaplacian ψ) := by
  refine hc.mono' fun x hx => ?_
  by_contra out
  apply hx
  refine Finset.sum_eq_zero fun j _ => ?_
  have off : x ∉ tsupport (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) :=
    fun h => out (tsupport_fderiv_apply_subset ℝ _ h)
  simp [fderiv_of_notMem_tsupport ℝ off]

/-- If the first weak gradient of `f` agrees with `a` on `W` and the `j`-th weak derivative of
`a j` agrees with `b j` on `W`, then the weak Laplacian of `f` is `∑ j, b j` on `W`. -/
theorem productChart_weak_trace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ProductChartSpace n → E} {G a b : Fin n → ProductChartSpace n → E}
    {H : Fin n → Fin n → ProductChartSpace n → E} {W : Set (ProductChartSpace n)}
    (hf : LocallyIntegrable f volume) (hb : ∀ j, LocallyIntegrable (b j) volume)
    (wf : HasHilbertWeakGradientN f G) (wa : ∀ j, HasHilbertWeakGradientN (a j) (H j))
    (eG : ∀ j, ∀ᵐ x ∂volume, x ∈ W → G j x = a j x)
    (eH : ∀ j, ∀ᵐ x ∂volume, x ∈ W → H j j x = b j x)
    {ψ : ProductChartSpace n → ℝ} (sm : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hW : tsupport ψ ⊆ W) :
    ∫ x, productChartLaplacian ψ x • f x = ∫ x, ψ x • ∑ j, b j x := by
  let e (j : Fin n) : ProductChartSpace n := EuclideanSpace.single j 1
  let D (j : Fin n) (y : ProductChartSpace n) := fderiv ℝ ψ y (e j)
  have dsm (j : Fin n) : ContDiff ℝ ∞ (D j) := (sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have dc (j : Fin n) : HasCompactSupport (D j) := hc.fderiv_apply ℝ (e j)
  have pick {F : Fin n → ProductChartSpace n → E} (j : Fin n) (x : ProductChartSpace n) :
      (∑ k, e j k • F k x) = F j x := by
    simp [e, Finset.sum_ite_eq']
  have off {x : ProductChartSpace n} (hx : x ∉ W) : ψ x = 0 ∧ ∀ j, D j x = 0 := by
    have out : x ∉ tsupport ψ := fun h => hx (hW h)
    exact ⟨image_eq_zero_of_notMem_tsupport out, fun j => by
      simp only [D, fderiv_of_notMem_tsupport ℝ out, zero_apply]⟩
  have each (j : Fin n) :
      (∫ x, fderiv ℝ (D j) x (e j) • f x) = ∫ x, ψ x • b j x := by
    have first := wf (D j) (dsm j) (dc j) (e j)
    have second := wa j ψ sm hc (e j)
    simp only [pick] at first second
    rw [first]
    have c₁ : (∫ x, D j x • G j x) = ∫ x, D j x • a j x := by
      apply integral_congr_ae
      filter_upwards [eG j] with x hx
      by_cases h : x ∈ W
      · rw [hx h]
      · simp [(off h).2 j]
    have c₂ : (∫ x, ψ x • H j j x) = ∫ x, ψ x • b j x := by
      apply integral_congr_ae
      filter_upwards [eH j] with x hx
      by_cases h : x ∈ W
      · rw [hx h]
      · simp [(off h).1]
    rw [c₁]
    change -∫ x, D j x • a j x = _
    rw [show (∫ x, D j x • a j x) = ∫ x, fderiv ℝ ψ x (e j) • a j x from rfl, second, c₂, neg_neg]
  have i₁ (j : Fin n) : Integrable (fun x => fderiv ℝ (D j) x (e j) • f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport
      (((dsm j).continuous_fderiv (by simp)).clm_apply continuous_const) ((dc j).fderiv_apply ℝ (e j))
  have i₂ (j : Fin n) : Integrable (fun x => ψ x • b j x) volume :=
    (hb j).integrable_smul_left_of_hasCompactSupport sm.continuous hc
  calc (∫ x, productChartLaplacian ψ x • f x)
      = ∫ x, ∑ j, fderiv ℝ (D j) x (e j) • f x := by
        simp only [productChartLaplacian, Finset.sum_smul]; rfl
    _ = ∑ j, ∫ x, fderiv ℝ (D j) x (e j) • f x := integral_finsetSum _ fun j _ => i₁ j
    _ = ∑ j, ∫ x, ψ x • b j x := Finset.sum_congr rfl fun j _ => each j
    _ = ∫ x, ∑ j, ψ x • b j x := (integral_finsetSum _ fun j _ => i₂ j).symm
    _ = ∫ x, ψ x • ∑ j, b j x := by simp only [Finset.smul_sum]

private theorem jointTagCoords_single_left (a : Fin 3) :
    jointTagCoords (EuclideanSpace.single (Fin.castAdd 3 a) 1) = (EuclideanSpace.single a 1, 0) := by
  have h : (finSumFinEquiv.symm (Fin.castAdd 3 a) : Fin 3 ⊕ Fin 3) = Sum.inl a :=
    finSumFinEquiv_symm_apply_castAdd a
  ext i
  · simp [h, eq_comm]
  · simp [h]

private theorem jointTagCoords_single_right (a : Fin 3) :
    jointTagCoords (EuclideanSpace.single (Fin.natAdd 3 a) 1) = (0, EuclideanSpace.single a 1) := by
  have h : (finSumFinEquiv.symm (Fin.natAdd 3 a) : Fin 3 ⊕ Fin 3) = Sum.inr a :=
    finSumFinEquiv_symm_apply_natAdd a
  ext i
  · simp [h, -Fin.natAdd_eq_addNat]
  · simp [h, -Fin.natAdd_eq_addNat, eq_comm]

/-- The Cartesian Laplacian of a pulled-back chart test is the chart Laplacian: the six
coordinates of the tag chart are the orthonormal coordinates of the two physical factors. -/
theorem productChartLaplacian_jointTag {φ : AxisBootstrap.Chart 0 → ℝ} (sm : ContDiff ℝ 2 φ)
    (p : Phys × Phys) (w : ProductChartSpace 6) :
    productChartLaplacian (fun y => φ (jointTagCoords y - p)) w =
      AxisBootstrap.laplacian φ (jointTagCoords w - p) := by
  let L : ProductChartSpace 6 →L[ℝ] Phys × Phys := jointTagCoords
  let T : ProductChartSpace 6 → AxisBootstrap.Chart 0 := fun y => jointTagCoords y - p
  have hT (y : ProductChartSpace 6) : HasFDerivAt T L y := jointTagCoords.hasFDerivAt.sub_const p
  have dφ : Differentiable ℝ φ := sm.differentiable (by norm_num)
  have d₂ (v : AxisBootstrap.Chart 0) : Differentiable ℝ (fun z => fderiv ℝ φ z v) :=
    ((sm.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have first (y v : ProductChartSpace 6) :
      fderiv ℝ (fun y => φ (T y)) y v = fderiv ℝ φ (T y) (L v) := by
    change fderiv ℝ (φ ∘ T) y v = _
    rw [((dφ (T y)).hasFDerivAt.comp y (hT y)).fderiv]
    rfl
  have second (v : ProductChartSpace 6) :
      fderiv ℝ (fun y => fderiv ℝ (fun y => φ (T y)) y v) w v =
        fderiv ℝ (fun z => fderiv ℝ φ z (L v)) (T w) (L v) := by
    have e : (fun y => fderiv ℝ (fun y => φ (T y)) y v) = (fun z => fderiv ℝ φ z (L v)) ∘ T :=
      funext fun y => first y v
    rw [e, ((d₂ (L v) (T w)).hasFDerivAt.comp w (hT w)).fderiv]
    rfl
  change (∑ j, fderiv ℝ (fun y => fderiv ℝ (fun y => φ (T y)) y (EuclideanSpace.single j 1)) w
    (EuclideanSpace.single j 1)) = _
  simp only [second]
  rw [Fin.sum_univ_add (a := 3) (b := 3)]
  simp only [L, ContinuousLinearEquiv.coe_coe, jointTagCoords_single_left, jointTagCoords_single_right]
  unfold AxisBootstrap.laplacian
  rw [Fintype.sum_sum_type]
  simp only [AxisBootstrap.axis, EuclideanSpace.basisFun_apply]
  rfl

/-- A weak Laplacian identity for tests supported in `W` on the Cartesian tag chart becomes the
weak Poisson equation on every chart set whose translate lies in `W`. -/
theorem weakPoissonOn_of_jointTag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Phys × Phys) {u f : ProductChartSpace 6 → E} {W : Set (ProductChartSpace 6)}
    {Ω : Set (AxisBootstrap.Chart 0)} (sub : ∀ w, jointTagCoords w - p ∈ Ω → w ∈ W)
    (h : ∀ ψ : ProductChartSpace 6 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      (∫ x, productChartLaplacian ψ x • u x) = (-2:ℝ) • ∫ x, ψ x • f x) :
    AxisBootstrap.WeakPoissonOn Ω (fun z => u (jointTagCoords.symm (z + p)))
      (fun z => f (jointTagCoords.symm (z + p))) := by
  intro φ sm hc hsub
  let T : ProductChartSpace 6 ≃ₜ AxisBootstrap.Chart 0 :=
    jointTagCoords.toHomeomorph.trans (Homeomorph.subRight p)
  have Tapp (w : ProductChartSpace 6) : T w = jointTagCoords w - p := rfl
  have Tinv (w : ProductChartSpace 6) : jointTagCoords.symm (T w + p) = w := by
    rw [Tapp, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
  have mp : MeasurePreserving T volume volume :=
    (measurePreserving_sub_right ((volume : Measure Phys).prod volume) p).comp jointTagCoords_preserving
  have emb := T.measurableEmbedding
  let ψ : ProductChartSpace 6 → ℝ := fun y => φ (jointTagCoords y - p)
  have sψ : ContDiff ℝ ∞ ψ := sm.comp (jointTagCoords.contDiff.sub contDiff_const)
  have cψ : HasCompactSupport ψ := hc.comp_homeomorph T
  have tψ : tsupport ψ ⊆ W := by
    intro w hw
    rw [show ψ = φ ∘ T from rfl, tsupport_comp_eq_preimage] at hw
    exact sub w (hsub hw)
  have key := h ψ sψ cψ tψ
  have lapOff (z : AxisBootstrap.Chart 0) (hz : z ∉ tsupport φ) : AxisBootstrap.laplacian φ z = 0 := by
    unfold AxisBootstrap.laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have out : z ∉ tsupport (fun x => fderiv ℝ φ x (AxisBootstrap.axis i)) :=
      fun hz' => hz (tsupport_fderiv_apply_subset ℝ _ hz')
    simp [fderiv_of_notMem_tsupport ℝ out]
  have lhs : (∫ z in Ω, AxisBootstrap.laplacian φ z • u (jointTagCoords.symm (z + p))) =
      ∫ x, productChartLaplacian ψ x • u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [lapOff z fun h' => hz (hsub h'), zero_smul]]
    rw [← mp.integral_comp emb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Tinv]
    rw [productChartLaplacian_jointTag (sm.of_le (by norm_num)) p w]
    rfl
  have rhs : (∫ z in Ω, φ z • f (jointTagCoords.symm (z + p))) = ∫ x, ψ x • f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hsub h'), zero_smul]]
    rw [← mp.integral_comp emb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Tinv]
    rfl
  rw [lhs, rhs, key]

/-- The inverse translated tag chart preserves Lebesgue measure. -/
theorem jointTagChart_symm_preserving (p : Phys × Phys) :
    MeasurePreserving (fun z : AxisBootstrap.Chart 0 => jointTagCoords.symm (z + p)) volume volume :=
  (MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving).comp
    (measurePreserving_add_right ((volume : Measure Phys).prod volume) p)

/-- A square-integrable column on the Cartesian tag chart is integrable on every chart ball
after translation. -/
theorem integrableOn_ball_jointTag {E : Type*} [NormedAddCommGroup E] (p : Phys × Phys)
    {g : ProductChartSpace 6 → E} (hg : MemLp g 2 volume) (ρ : ℝ) :
    IntegrableOn (fun z => g (jointTagCoords.symm (z + p))) (Metric.ball (0 : AxisBootstrap.Chart 0) ρ) :=
  (((hg.comp_measurePreserving (jointTagChart_symm_preserving p)).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

end ThermalCrystals.Ground.ColumnEngine
