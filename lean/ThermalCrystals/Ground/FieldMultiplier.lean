module

public import ThermalCrystals.Ground.LocalJet

/-!
# The product rule for operator-valued multipliers

A field `m : ℝⁿ → (H →L V)` of bounded operators acts pointwise on functions with values in `H`.
If `m` is continuously differentiable along a coordinate and `f` has a weak derivative along it,
then so has `m f`, with the usual product rule. Iterated, this gives the Leibniz rule for the
product of a smooth field and a function with several weak derivatives.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Integration by parts -/

/-- Integration by parts for two columns with square-integrable derivatives. -/
theorem HasCoordinateDerivative.inner_eq_neg {i : Fin n} {f g f' g' : Column n H}
    (hf : HasCoordinateDerivative i f g) (hf' : HasCoordinateDerivative i f' g') :
    inner ℝ g f' = -inner ℝ f g' := by
  have flip : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
    exact neg_ne_zero.mpr ht
  have first : Tendsto (fun t => inner ℝ (coordinateDifference i t f) f') (𝓝[≠] 0)
      (𝓝 (inner ℝ g f')) := Filter.Tendsto.inner (𝕜 := ℝ) hf tendsto_const_nhds
  have second : Tendsto (fun t => -inner ℝ f (coordinateDifference i (-t) f')) (𝓝[≠] 0)
      (𝓝 (-inner ℝ f g')) :=
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hf'.comp flip)).neg
  exact tendsto_nhds_unique (first.congr fun t => difference_adjoint _ t f f') second

/-- Integration by parts for two cutoffs. -/
theorem integral_cutDeriv_mul_eq (i : Fin n) (φ ψ : Cutoff n) :
    ∫ z, cutDeriv i ψ z * φ z = -∫ z, ψ z * cutDeriv i φ z := by
  have int (a b : Cutoff n) : Integrable (fun z => a z * b z) (volume : Measure (Euclid n)) :=
    (a.continuous.mul b.continuous).integrable_of_hasCompactSupport a.hasCompactSupport.mul_right
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Euclid n)))
    (f := ψ) (g := φ) (v := EuclideanSpace.single i (1:ℝ))
    (int (cutDeriv i ψ) φ) (int ψ (cutDeriv i φ)) (int ψ φ)
    (fun x _ => ψ.contDiff.differentiable (by simp) x)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
  rw [show ∫ z, ψ z * cutDeriv i φ z = -∫ z, cutDeriv i ψ z * φ z from this, neg_neg]

/-- The column `φ ⊗ k`. -/
private def tensor (φ : Cutoff n) (k : H) : Column n H :=
  ((φ.continuous.smul continuous_const).memLp_of_hasCompactSupport (p := 2)
    φ.hasCompactSupport.smul_right : MemLp (fun z => φ z • k) 2 volume).toLp _

private theorem tensor_ae (φ : Cutoff n) (k : H) :
    ⇑(tensor φ k) =ᵐ[volume] fun z => φ z • k := MemLp.coeFn_toLp _

private theorem tensor_derivative (i : Fin n) (φ : Cutoff n) (k : H) :
    HasCoordinateDerivative i (tensor φ k) (tensor (cutDeriv i φ) k) := by
  refine .of_weak fun ψ => ?_
  have read (a b : Cutoff n) : ∫ z, a z • tensor b k z = (∫ z, a z * b z) • k := by
    rw [← integral_smul_const]
    refine integral_congr_ae ((tensor_ae b k).mono fun z hz => ?_)
    change a z • tensor b k z = (a z * b z) • k
    rw [hz, smul_smul]
  rw [read, read, integral_cutDeriv_mul_eq, neg_smul]

private theorem inner_tensor (u : Column n H) (a : Cutoff n) (k : H) :
    inner ℝ u (tensor a k) = inner ℝ (∫ z, a z • u z) k := by
  have mem : Integrable (fun z => a z • u z) volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      a.continuous a.hasCompactSupport
  rw [L2.inner_def, real_inner_comm, ← integral_inner mem k]
  refine integral_congr_ae ((tensor_ae a k).mono fun z hz => ?_)
  change inner ℝ (u z) (tensor a k z) = inner ℝ k (a z • u z)
  rw [hz, inner_smul_right, inner_smul_right, real_inner_comm]

/-- A square-integrable derivative is a weak derivative. -/
theorem HasCoordinateDerivative.weak {i : Fin n} {f g : Column n H}
    (h : HasCoordinateDerivative i f g) (φ : Cutoff n) :
    ∫ z, cutDeriv i φ z • f z = -∫ z, φ z • g z := by
  refine ext_inner_right ℝ fun k => ?_
  rw [inner_neg_left, ← inner_tensor, ← inner_tensor, h.inner_eq_neg (tensor_derivative i φ k),
    neg_neg]

/-- Integration by parts against all differentiable columns characterizes the derivative. -/
theorem HasCoordinateDerivative.of_inner {i : Fin n} {f g : Column n H}
    (h : ∀ θ θ' : Column n H, HasCoordinateDerivative i θ θ' → inner ℝ g θ = -inner ℝ f θ') :
    HasCoordinateDerivative i f g := by
  refine .of_weak fun φ => ext_inner_right ℝ fun k => ?_
  rw [inner_neg_left, ← inner_tensor, ← inner_tensor, h _ _ (tensor_derivative i φ k), neg_neg]

/-! ## Fields of bounded operators -/

/-- The pointwise product of a field of operators and a column. -/
def fieldColumn (m : Euclid n → H →L[ℝ] V) (f : Column n H) : Column n V :=
  jetColumn fun z => m z (f z)

section Bounded

variable {m m' : Euclid n → H →L[ℝ] V} {C C' : ℝ}

private theorem field_memLp (hm : AEStronglyMeasurable m volume) (bound : ∀ z, ‖m z‖ ≤ C)
    (f : Column n H) : MemLp (fun z => m z (f z)) 2 volume :=
  (Lp.memLp f).of_le_mul (c := C)
    ((ContinuousLinearMap.id ℝ (H →L[ℝ] V)).aestronglyMeasurable_comp₂ hm
      (Lp.aestronglyMeasurable f))
    (.of_forall fun z => (m z).le_of_opNorm_le (bound z) (f z))

theorem fieldColumn_ae (hm : AEStronglyMeasurable m volume) (bound : ∀ z, ‖m z‖ ≤ C)
    (f : Column n H) : ⇑(fieldColumn m f) =ᵐ[volume] fun z => m z (f z) :=
  jetColumn_ae (field_memLp hm bound f)

theorem fieldColumn_norm_le (hm : AEStronglyMeasurable m volume) (bound : ∀ z, ‖m z‖ ≤ C)
    (f : Column n H) : ‖fieldColumn m f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fieldColumn_ae hm bound f] with z hz
  rw [hz]
  exact (m z).le_of_opNorm_le (bound z) (f z)

/-- The difference quotients of `m` along `i` converge to `m'` uniformly. -/
def HasUniformDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin n)
    (m m' : Euclid n → E) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ z,
    ‖h⁻¹ • (m (z + h • EuclideanSpace.single i (1:ℝ)) - m z) - m' z‖ ≤ ε

/-- Difference quotients of a function with a continuous compactly supported derivative along a
coordinate converge uniformly. -/
theorem HasUniformDerivative.of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Fin n} {m m' : Euclid n → E} (cont : Continuous m') (compact : HasCompactSupport m')
    (deriv : ∀ z, HasDerivAt (fun t : ℝ => m (z + t • EuclideanSpace.single i (1:ℝ))) (m' z) 0) :
    HasUniformDerivative i m m' := by
  set e : Euclid n := EuclideanSpace.single i (1:ℝ)
  have orbit (z : Euclid n) (t : ℝ) :
      HasDerivAt (fun s : ℝ => m (z + s • e)) (m' (z + t • e)) t := by
    have h := deriv (z + t • e)
    have inner : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h' : HasDerivAt (fun s : ℝ => m (z + t • e + s • e)) (m' (z + t • e)) (t - t) := by
      rwa [sub_self]
    have := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h' inner
    rw [one_smul] at this
    refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
    change m (z + s • e) = m (z + t • e + (s - t) • e)
    rw [add_assoc, ← add_smul, add_sub_cancel]
  intro ε pos
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuous_iff.mp
    (compact.uniformContinuous_of_continuous cont) ε pos
  have lim : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const hδ, self_mem_nhdsWithin] with h small ne z
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := ε)
    (f := fun s : ℝ => m (z + s • e) - s • m' z) (f' := fun s => m' (z + s • e) - m' z)
    (s := uIcc 0 h) (x := 0) (y := h)
    (fun t _ => ((orbit z t).sub
        (by simpa using (hasDerivAt_id t).smul_const (m' z))).hasDerivWithinAt)
    (fun t ht => ?_) (convex_uIcc 0 h) left_mem_uIcc right_mem_uIcc
  · have ne' : h ≠ 0 := ne
    have rewrite : h⁻¹ • (m (z + h • e) - m z) - m' z =
        h⁻¹ • (m (z + h • e) - h • m' z - (m (z + (0:ℝ) • e) - (0:ℝ) • m' z)) := by
      rw [zero_smul, zero_smul, add_zero, sub_zero, sub_right_comm, smul_sub _ _ (h • m' z),
        smul_smul, inv_mul_cancel₀ ne', one_smul]
    rw [rewrite, norm_smul, norm_inv]
    refine (inv_mul_le_iff₀ (norm_pos_iff.mpr ne')).2 (bound.trans_eq ?_)
    rw [sub_zero, mul_comm]
  · rw [← dist_eq_norm]
    refine (near ?_).le
    have size : |t| ≤ |h| := by
      simpa using abs_sub_left_of_mem_uIcc ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, show ‖e‖ = 1 by simp [e], mul_one]
    exact size.trans_lt small

/-- The product rule for a field with uniformly convergent difference quotients. -/
theorem HasCoordinateDerivative.field {i : Fin n} (hm : AEStronglyMeasurable m volume)
    (hm' : AEStronglyMeasurable m' volume) (bound : ∀ z, ‖m z‖ ≤ C) (bound' : ∀ z, ‖m' z‖ ≤ C')
    (quot : HasUniformDerivative i m m') {f g : Column n H} (hf : HasCoordinateDerivative i f g) :
    HasCoordinateDerivative i (fieldColumn m f) (fieldColumn m' f + fieldColumn m g) := by
  set e : Euclid n := EuclideanSpace.single i (1:ℝ)
  let q (h : ℝ) (z : Euclid n) : H →L[ℝ] V := h⁻¹ • (m (z + h • e) - m z) - m' z
  have shiftMeas (h : ℝ) := measurePreserving_add_right (volume : Measure (Euclid n)) (h • e)
  have hq (h : ℝ) : AEStronglyMeasurable (q h) volume :=
    (((hm.comp_measurePreserving (shiftMeas h)).sub hm).const_smul h⁻¹).sub hm'
  have split (h : ℝ) (b : ∃ c, ∀ z, ‖q h z‖ ≤ c) :
      coordinateDifference i h (fieldColumn m f) - (fieldColumn m' f + fieldColumn m g) =
        fieldColumn m (coordinateDifference i h f - g) + fieldColumn (q h) (translate (h • e) f) +
          fieldColumn m' (translate (h • e) f - f) := by
    obtain ⟨c, hc⟩ := b
    have r₁ := fieldColumn_ae hm bound f
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coordinateDifference i h (fieldColumn m f))
        (fieldColumn m' f + fieldColumn m g), Lp.coeFn_add (fieldColumn m' f) (fieldColumn m g),
      Lp.coeFn_smul h⁻¹ (translate (h • e) (fieldColumn m f) - fieldColumn m f),
      Lp.coeFn_sub (translate (h • e) (fieldColumn m f)) (fieldColumn m f),
      translate_ae (h • e) (fieldColumn m f), r₁, (shiftMeas h).quasiMeasurePreserving.ae r₁,
      fieldColumn_ae hm' bound' f, fieldColumn_ae hm bound g,
      Lp.coeFn_add (fieldColumn m (coordinateDifference i h f - g) +
        fieldColumn (q h) (translate (h • e) f)) (fieldColumn m' (translate (h • e) f - f)),
      Lp.coeFn_add (fieldColumn m (coordinateDifference i h f - g))
        (fieldColumn (q h) (translate (h • e) f)),
      fieldColumn_ae hm bound (coordinateDifference i h f - g),
      fieldColumn_ae (hq h) hc (translate (h • e) f),
      fieldColumn_ae hm' bound' (translate (h • e) f - f),
      Lp.coeFn_sub (coordinateDifference i h f) g, Lp.coeFn_sub (translate (h • e) f) f,
      Lp.coeFn_smul h⁻¹ (translate (h • e) f - f), translate_ae (h • e) f] with
      z a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉
    have left : coordinateDifference i h (fieldColumn m f) z =
        h⁻¹ • (m (z + h • e) (f (z + h • e)) - m z (f z)) := by
      refine a₃.trans ?_
      rw [Pi.smul_apply, a₄, Pi.sub_apply, a₅, a₆, a₇]
    have quotient : coordinateDifference i h f z = h⁻¹ • (f (z + h • e) - f z) := by
      refine b₈.trans ?_
      rw [Pi.smul_apply, b₇, Pi.sub_apply, b₉]
    rw [a₁, Pi.sub_apply, a₂, Pi.add_apply, left, a₈, a₉, b₁, Pi.add_apply, b₂, Pi.add_apply, b₃,
      b₄, b₅, b₆, Pi.sub_apply, quotient, b₇, Pi.sub_apply, b₉]
    simp only [q, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_sub]
    abel
  rw [HasCoordinateDerivative, tendsto_iff_norm_sub_tendsto_zero]
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have C0' : 0 ≤ C' := (norm_nonneg _).trans (bound' 0)
  have orbit : Tendsto (fun h : ℝ => ‖translate (h • e) f - f‖) (𝓝[≠] 0) (𝓝 0) := by
    have path : Continuous fun h : ℝ => h • e := by fun_prop
    have := ((translate_continuous f).comp path).tendsto (0:ℝ)
    simp only [Function.comp_def, zero_smul, translate_zero] at this
    exact (tendsto_iff_norm_sub_tendsto_zero.mp this).mono_left nhdsWithin_le_nhds
  have main := ((tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul C).add (orbit.const_mul C')
  rw [mul_zero, mul_zero, add_zero] at main
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  have pos' : 0 < ε / 2 / (‖f‖ + 1) := by positivity
  filter_upwards [quot _ pos', main.eventually_lt_const (half_pos pos)] with h hq' hm'
  rw [Real.dist_0_eq_abs, abs_norm, split h ⟨_, hq'⟩]
  calc _ ≤ C * ‖coordinateDifference i h f - g‖ + ε / 2 / (‖f‖ + 1) * ‖f‖ +
        C' * ‖translate (h • e) f - f‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (fieldColumn_norm_le hm bound _) ?_)) (fieldColumn_norm_le ‹_› bound' _))
        exact (fieldColumn_norm_le (hq h) hq' _).trans_eq (by rw [(translate _).norm_map])
    _ < ε := by
        have small : ε / 2 / (‖f‖ + 1) * ‖f‖ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg f]
        linarith

end Bounded

/-! ## Local products -/

section Local

variable {U : Set (Euclid n)} {m m' : Euclid n → H →L[ℝ] V} {f g : Euclid n → H}

theorem LocallyL2.field (openU : IsOpen U) (cont : ContinuousOn m U) (hf : LocallyL2 U f) :
    LocallyL2 U fun z => m z (f z) := by
  intro φ hφ
  obtain ⟨ψ, hψ, -, W, -, sub, one⟩ := Cutoff.exists_plateau φ.hasCompactSupport openU hφ
  have cont' : Continuous fun z => φ z • m z :=
    (φ.continuous.continuousOn.smul cont).continuous_of_tsupport_subset openU
      ((tsupport_smul_subset_left _ _).trans hφ)
  obtain ⟨C, hC⟩ := cont'.bounded_above_of_compact_support φ.hasCompactSupport.smul_right
  refine (field_memLp cont'.aestronglyMeasurable hC (cutFunction ψ f)).ae_eq ?_
  filter_upwards [cutFunction_ae hf hψ] with z hz
  rw [hz]
  by_cases h : z ∈ tsupport (⇑φ)
  · simp [one z (sub h)]
  · simp [image_eq_zero_of_notMem_tsupport h]

theorem LocallyL2.add (hf : LocallyL2 U f) (hg : LocallyL2 U g) :
    LocallyL2 U fun z => f z + g z := fun φ hφ =>
  ((hf φ hφ).add (hg φ hφ)).ae_eq (.of_forall fun _ => (smul_add _ _ _).symm)

private theorem continuous_cutField (openU : IsOpen U) (cont : ContinuousOn m U) {ψ : Cutoff n}
    (hψ : tsupport (⇑ψ) ⊆ U) : Continuous fun z => ψ z • m z :=
  (ψ.continuous.continuousOn.smul cont).continuous_of_tsupport_subset openU
    ((tsupport_smul_subset_left _ _).trans hψ)

private theorem hasDerivAt_cutoff (i : Fin n) (ψ : Cutoff n) (z : Euclid n) :
    HasDerivAt (fun t : ℝ => ψ (z + t • EuclideanSpace.single i (1:ℝ))) (cutDeriv i ψ z) 0 := by
  have path : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single i (1:ℝ))
      (EuclideanSpace.single i (1:ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i (1:ℝ))).const_add z
  have outer : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0:ℝ) • EuclideanSpace.single i (1:ℝ)) := by
    rw [zero_smul, add_zero]
    exact (ψ.contDiff.differentiable (by simp) z).hasFDerivAt
  exact outer.comp_hasDerivAt 0 path

private theorem hasDerivAt_cutField {i : Fin n} {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U)
    (deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ => m (z + t • EuclideanSpace.single i (1:ℝ))) (m' z) 0)
    (z : Euclid n) :
    HasDerivAt (fun t : ℝ => ψ (z + t • EuclideanSpace.single i (1:ℝ)) •
      m (z + t • EuclideanSpace.single i (1:ℝ))) (cutDeriv i ψ z • m z + ψ z • m' z) 0 := by
  by_cases h : z ∈ U
  · have := (hasDerivAt_cutoff i ψ z).smul (deriv z h)
    simp only [zero_smul, add_zero] at this
    rw [add_comm]
    exact this
  · have off : z ∉ tsupport (⇑ψ) := fun h' => h (hψ h')
    have off' : z ∉ tsupport (⇑(cutDeriv i ψ)) := fun h' => off (tsupport_cutDeriv i ψ h')
    rw [image_eq_zero_of_notMem_tsupport off, image_eq_zero_of_notMem_tsupport off', zero_smul,
      zero_smul, add_zero]
    refine (hasDerivAt_const (0:ℝ) (0 : H →L[ℝ] V)).congr_of_eventuallyEq ?_
    have path : Continuous fun t : ℝ => z + t • EuclideanSpace.single i (1:ℝ) := by fun_prop
    have near := (path.tendsto (0:ℝ)).eventually ((isClosed_tsupport (⇑ψ)).isOpen_compl.mem_nhds
      (by simpa using off))
    filter_upwards [near] with t ht
    rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]

private theorem cutField_derivative {i : Fin n} (openU : IsOpen U) (cont : ContinuousOn m U)
    (cont' : ContinuousOn m' U) {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U)
    (deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ => m (z + t • EuclideanSpace.single i (1:ℝ))) (m' z) 0)
    {F G : Column n H} (hF : HasCoordinateDerivative i F G) :
    HasCoordinateDerivative i (fieldColumn (fun z => ψ z • m z) F)
        (fieldColumn (fun z => cutDeriv i ψ z • m z + ψ z • m' z) F +
          fieldColumn (fun z => ψ z • m z) G) ∧
      (∀ F : Column n H, ⇑(fieldColumn (fun z => ψ z • m z) F) =ᵐ[volume]
        fun z => (ψ z • m z) (F z)) ∧
      ∀ F : Column n H, ⇑(fieldColumn (fun z => cutDeriv i ψ z • m z + ψ z • m' z) F) =ᵐ[volume]
        fun z => (cutDeriv i ψ z • m z + ψ z • m' z) (F z) := by
  have c₁ := continuous_cutField openU cont hψ
  have c₂ := (continuous_cutField openU cont ((tsupport_cutDeriv i ψ).trans hψ)).add
    (continuous_cutField openU cont' hψ)
  have s₁ : HasCompactSupport fun z => ψ z • m z := ψ.hasCompactSupport.smul_right
  have s₂ : HasCompactSupport fun z => cutDeriv i ψ z • m z + ψ z • m' z :=
    HasCompactSupport.add (cutDeriv i ψ).hasCompactSupport.smul_right
      ψ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := c₁.bounded_above_of_compact_support s₁
  obtain ⟨C', hC'⟩ := c₂.bounded_above_of_compact_support s₂
  exact ⟨hF.field c₁.aestronglyMeasurable c₂.aestronglyMeasurable hC hC'
    (.of_continuous c₂ s₂ (hasDerivAt_cutField hψ deriv)),
    fieldColumn_ae c₁.aestronglyMeasurable hC, fieldColumn_ae c₂.aestronglyMeasurable hC'⟩

/-- The product rule for weak derivatives. -/
theorem HasWeakDerivative.field {i : Fin n} (openU : IsOpen U) (cont : ContinuousOn m U)
    (cont' : ContinuousOn m' U)
    (deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ => m (z + t • EuclideanSpace.single i (1:ℝ))) (m' z) 0)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g) (weak : HasWeakDerivative U {i} f g) :
    HasWeakDerivative U {i} (fun z => m z (f z)) fun z => m' z (f z) + m z (g z) := by
  rw [hasWeakDerivative_single]
  intro φ hφ
  obtain ⟨ψ, hψ, -, W, openW, sub, one⟩ := Cutoff.exists_plateau φ.hasCompactSupport openU hφ
  have hψ' := (tsupport_cutDeriv i ψ).trans hψ
  obtain ⟨product, read, read'⟩ := cutField_derivative openU cont cont' hψ deriv
    (weak.cut hf hg hψ)
  have test := product.weak φ
  have onW {z : Euclid n} (hz : z ∈ tsupport (⇑φ)) : ψ z = 1 ∧ cutDeriv i ψ z = 0 := by
    refine ⟨one z (sub hz), ?_⟩
    have ev : ⇑ψ =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
      filter_upwards [openW.mem_nhds (sub hz)] with x hx using one x hx
    rw [cutDeriv_apply, ev.fderiv_eq]
    simp
  refine (integral_congr_ae ?_).trans (test.trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [read (cutFunction ψ f), cutFunction_ae hf hψ] with z h₁ h₂
    rw [h₁, h₂]
    by_cases hz : z ∈ tsupport (⇑φ)
    · rw [(onW hz).1, one_smul, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (tsupport_cutDeriv i φ h'), zero_smul,
        zero_smul]
  · filter_upwards [read' (cutFunction ψ f), read (cutFunction (cutDeriv i ψ) f + cutFunction ψ g),
      Lp.coeFn_add (fieldColumn (fun z => cutDeriv i ψ z • m z + ψ z • m' z) (cutFunction ψ f))
        (fieldColumn (fun z => ψ z • m z) (cutFunction (cutDeriv i ψ) f + cutFunction ψ g)),
      Lp.coeFn_add (cutFunction (cutDeriv i ψ) f) (cutFunction ψ g),
      cutFunction_ae hf hψ, cutFunction_ae hf hψ', cutFunction_ae hg hψ] with
      z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₃, Pi.add_apply, h₁, h₂, h₄, Pi.add_apply, h₅, h₆, h₇]
    by_cases hz : z ∈ tsupport (⇑φ)
    · rw [(onW hz).1, (onW hz).2]
      simp only [one_smul, zero_smul, zero_add]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul]

end Local

end ThermalCrystals.Ground.LiftRegularity
