import Mathlib.Analysis.InnerProductSpace.l2Space
import ThermalCrystals.GibbsCompactSpectralBasis

noncomputable section
open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression

private theorem compression_memLp_mul {ι : Type*} (m : ι → ℂ) {C : ℝ}
    (hm : ∀ i, ‖m i‖ ≤ C) (x : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => m i * x i) 2 := by
  refine Memℓp.mono ((lp.memℓp x).norm.const_mul C) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)

private theorem compression_l2_norm_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def compression_l2Mul {ι : Type*} (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => m i * x i, compression_memLp_mul m hm x⟩
      map_add' := fun x y => by
        ext i
        change m i * (x + y) i = m i * x i + m i * y i
        simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }
    C (fun x => by
      change ‖(⟨fun i => m i * x i, compression_memLp_mul m hm x⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤
        C * ‖x‖
      set y : lp (fun _ : ι => ℂ) 2 :=
        ⟨fun i => m i * x i, compression_memLp_mul m hm x⟩
      have hy := compression_l2_norm_sq y
      have hx := compression_l2_norm_sq x
      have hle : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
        refine hy.summable.tsum_le_tsum (fun i => ?_) (hx.summable.mul_left _)
        change ‖m i * x i‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
          (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
        (by norm_num)).mp hle)

private def compression_diagOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) : H →L[ℂ] H :=
  (b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι => ℂ) 2 →L[ℂ] H) ∘L
    compression_l2Mul m C hC hm ∘L
      (b.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ι => ℂ) 2)

private theorem compression_diagOp_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : H) (i : ι) :
    b.repr (compression_diagOp b m C hC hm f) i = m i * b.repr f i := by
  simp [compression_diagOp, compression_l2Mul]

private theorem compression_inner_diagOp {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : H) (i : ι) :
    inner ℂ (b i) (compression_diagOp b m C hC hm f) = m i * inner ℂ (b i) f := by
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    compression_diagOp_repr]

private theorem compression_norm_diagOp_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : H) :
    ‖compression_diagOp b m C hC hm f‖ ≤ C * ‖f‖ := by
  have h := (compression_l2Mul m C hC hm).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ hC _) (b.repr f)
  simpa [compression_diagOp, LinearIsometryEquiv.norm_map] using h

private theorem compression_diagOp_eq_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f g : H) :
    compression_diagOp b m C hC hm f = g ↔ ∀ i, m i * b.repr f i = b.repr g i := by
  constructor
  · rintro rfl i
    rw [compression_diagOp_repr]
  · intro h
    apply b.repr.injective
    ext i
    rw [compression_diagOp_repr, h]

private theorem compression_diagOp_sub {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (m m' : ι → ℂ) (C C' D : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C)
    (hC' : 0 ≤ C') (hm' : ∀ i, ‖m' i‖ ≤ C') (hD : 0 ≤ D)
    (hd : ∀ i, ‖m i - m' i‖ ≤ D) :
    compression_diagOp b m C hC hm - compression_diagOp b m' C' hC' hm' =
      compression_diagOp b (fun i => m i - m' i) D hD hd := by
  ext f
  symm
  apply (compression_diagOp_eq_iff b _ _ _ _ f _).mpr
  intro i
  simp only [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    compression_diagOp_repr]
  ring

private theorem compression_diagOp_isSymmetric {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (hreal : ∀ i, conj (m i) = m i) :
    (compression_diagOp b m C hC hm).IsSymmetric := by
  intro f g
  change inner ℂ (compression_diagOp b m C hC hm f) g =
    inner ℂ f (compression_diagOp b m C hC hm g)
  rw [← b.tsum_inner_mul_inner (compression_diagOp b m C hC hm f) g,
    ← b.tsum_inner_mul_inner f (compression_diagOp b m C hC hm g)]
  apply tsum_congr
  intro i
  rw [← inner_conj_symm, compression_inner_diagOp, compression_inner_diagOp]
  simp only [map_mul, hreal]
  rw [← inner_conj_symm (𝕜 := ℂ) f (b i)]
  ring

private theorem compression_rankOne_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v w : H) :
    IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ w) ∘L (innerSL ℂ v)) := by
  have hid : IsCompactOperator (_root_.id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  exact (hid.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ w)).comp_clm (innerSL ℂ v)

private theorem compression_diagOp_compact {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (m : ι → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (hzero : Tendsto m cofinite (𝓝 0)) :
    IsCompactOperator (compression_diagOp b m C hC hm) := by
  classical
  let mF (F : Finset ι) (i : ι) : ℂ := if i ∈ F then m i else 0
  have hmF (F : Finset ι) (i : ι) : ‖mF F i‖ ≤ C := by
    by_cases h : i ∈ F <;> simp [mF, h, hm i, hC]
  let T (F : Finset ι) := compression_diagOp b (mF F) C hC (hmF F)
  have hTc (F : Finset ι) : IsCompactOperator (T F) := by
    have heq : T F = ∑ i ∈ F, m i • ((ContinuousLinearMap.toSpanSingleton ℂ (b i)) ∘L
        (innerSL ℂ (b i))) := by
      ext f
      apply (compression_diagOp_eq_iff b _ _ _ _ f _).mpr
      intro j
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.toSpanSingleton_apply, map_sum, map_smul, b.repr_self,
        lp.coeFn_sum, Finset.sum_apply, mF]
      by_cases hj : j ∈ F
      · rw [Finset.sum_eq_single j]
        · simp [hj, mF, HilbertBasis.repr_apply_apply, lp.single_apply]
        · intro i _ hij
          simp [lp.single_apply, Pi.single_apply, Ne.symm hij]
        · intro h
          exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · simp [mF, hj]
        · intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [lp.single_apply, Pi.single_apply, Ne.symm hij]
    change T F ∈ compactOperator (RingHom.id ℂ) H H
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (compression_rankOne_compact (b i) (b i))
  apply isCompactOperator_of_tendsto (l := (atTop : Filter (Finset ι))) (F := T) _
    (Eventually.of_forall hTc)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : Set.Finite {i | ε / 2 ≤ ‖m i‖} := by
    have h := (hzero.norm).eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε))
    simpa [Filter.eventually_cofinite, not_lt] using h
  filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with F hF
  rw [dist_eq_norm]
  have hd (i : ι) : ‖mF F i - m i‖ ≤ ε / 2 := by
    by_cases hi : i ∈ F
    · simpa [mF, hi] using (half_pos hε).le
    · have hnot : i ∉ {i | ε / 2 ≤ ‖m i‖} :=
        fun h => hi (hF (hfin.mem_toFinset.mpr h))
      simp only [Set.mem_setOf_eq, not_le] at hnot
      simp [mF, hi, hnot.le]
  rw [compression_diagOp_sub b _ _ C C (ε / 2) hC (hmF F) hC hm (half_pos hε).le hd]
  calc
    ‖compression_diagOp b (fun i => mF F i - m i) (ε / 2) (half_pos hε).le hd‖ ≤ ε / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
        (compression_norm_diagOp_le b _ _ _ hd)
    _ < ε := half_lt_self hε

variable {K H ι : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eigenbasis of the compressed resolvent.** For an isometric embedding `V : K → H`,
a Hilbert basis `E` of `H` and weights `a ≥ 1` with finite sublevel sets, the
compressed form `B(x,y) = Σ_n a_n⁻¹ conj⟨E_n,Vx⟩⟨E_n,Vy⟩` is diagonal in some Hilbert
basis of `K`, with eigenvalues in `(0,1]`. -/
theorem compression_eigenbasis (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∀ n, 1 ≤ a n) (fin : ∀ c : ℝ, {n | a n ≤ c}.Finite) :
    ∃ (κ : Type) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ), (∀ k, 0 < μ k ∧ μ k ≤ 1) ∧
      (∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ)) ∧
      ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0 := by
  classical
  let m : ι → ℂ := fun n => ((a n)⁻¹ : ℝ)
  have ha0 (n : ι) : 0 < a n := zero_lt_one.trans_le (ha n)
  have hm (n : ι) : ‖m n‖ ≤ 1 := by
    simp only [m, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (ha0 n).le)]
    exact inv_le_one_of_one_le₀ (ha n)
  have hzero : Tendsto m cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfin : {n | ε ≤ ‖m n‖}.Finite := by
      apply (fin ε⁻¹).subset
      intro n hn
      change ε ≤ ‖m n‖ at hn
      change a n ≤ ε⁻¹
      apply le_inv_of_le_inv₀ hε
      simpa only [m, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (ha0 n).le)] using hn
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    have hlt : ‖m n‖ < ε := lt_of_not_ge hn
    simpa [dist_eq_norm] using hlt
  let G : H →L[ℂ] H := compression_diagOp E m 1 zero_le_one hm
  have hGc : IsCompactOperator G := compression_diagOp_compact E m 1 zero_le_one hm hzero
  have hGs : G.IsSymmetric := compression_diagOp_isSymmetric E m 1 zero_le_one hm
    (fun n => by simp [m])
  let Vc : K →L[ℂ] H := V.toContinuousLinearMap
  let R : K →L[ℂ] K := Vc.adjoint ∘L G ∘L Vc
  have hRc : IsCompactOperator R := (hGc.comp_clm Vc).clm_comp Vc.adjoint
  have hRs : R.IsSymmetric := by
    intro x y
    change inner ℂ (Vc.adjoint (G (Vc x))) y = inner ℂ x (Vc.adjoint (G (Vc y)))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hGs (Vc x) (Vc y)
  have hform (x y : K) :
      (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V x)) * inner ℂ (E n) (V y))) = inner ℂ x (R y) := by
    change (∑' n, ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (Vc x)) * inner ℂ (E n) (Vc y))) =
        inner ℂ x (Vc.adjoint (G (Vc y)))
    rw [ContinuousLinearMap.adjoint_inner_right]
    rw [← E.tsum_inner_mul_inner (Vc x) (G (Vc y))]
    apply tsum_congr
    intro n
    change ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (Vc x)) * inner ℂ (E n) (Vc y)) =
        inner ℂ (Vc x) (E n) * inner ℂ (E n) (G (Vc y))
    rw [show G = compression_diagOp E m 1 zero_le_one hm from rfl,
      compression_inner_diagOp, inner_conj_symm]
    dsimp [m]
    simp only [Complex.ofReal_inv]
    ring
  obtain ⟨κ, φ, eig, hspec⟩ :=
    PhysicalBoundary.compact_symmetric_eigenbasis R hRc hRs
  let μ : κ → ℝ := fun k => (eig k).re
  have hdiag (k : κ) : inner ℂ (φ k) (R (φ k)) = eig k := by
    rw [hspec, inner_smul_right, inner_self_eq_norm_sq_to_K, φ.orthonormal.norm_eq_one]
    simp
  have heig (k : κ) : eig k = (μ k : ℂ) := by
    apply Complex.ext
    · simp [μ]
    · calc
        (eig k).im = (inner ℂ (φ k) (R (φ k))).im := congrArg Complex.im (hdiag k).symm
        _ = 0 := hRs.im_inner_self_apply (φ k)
        _ = (μ k : ℂ).im := by simp
  have hself (k : κ) : (∑' n, ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ) := by
    rw [hform, hdiag, heig]
  have hterm_cast (k : κ) (n : ι) :
      ((((a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 : ℝ)) : ℂ) =
        ((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hrealSum (k : κ) :
      (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) = μ k := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_tsum]
    simpa only [hterm_cast] using hself k
  have hw (k : κ) (n : ι) :
      0 ≤ (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (ha0 n).le) (sq_nonneg _)
  have hw_le (k : κ) (n : ι) :
      (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 ≤
        ‖inner ℂ (E n) (V (φ k))‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ (ha n)) (sq_nonneg ‖inner ℂ (E n) (V (φ k))‖)
  have hs (k : κ) : Summable (fun n =>
      (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) :=
    Summable.of_nonneg_of_le (hw k) (hw_le k)
      (E.orthonormal.inner_products_summable (x := V (φ k)))
  have hμpos (k : κ) : 0 < μ k := by
    by_contra h
    have hμ0 : μ k ≤ 0 := le_of_not_gt h
    have hcoeff (n : ι) : inner ℂ (E n) (V (φ k)) = 0 := by
      have hle : (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 ≤ μ k := by
        rw [← hrealSum k]
        exact (hs k).le_tsum n (fun j _ => hw k j)
      have hz : (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 = 0 :=
        le_antisymm (hle.trans hμ0) (hw k n)
      have hnorm : ‖inner ℂ (E n) (V (φ k))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hz).resolve_left (inv_pos.mpr (ha0 n)).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hV : V (φ k) = 0 := by
      apply E.repr.injective
      ext n
      simp [HilbertBasis.repr_apply_apply, hcoeff n]
    exact φ.orthonormal.ne_zero k (V.injective (by simpa using hV))
  have hμle (k : κ) : μ k ≤ 1 := by
    rw [← hrealSum k]
    calc
      (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) ≤
          ∑' n, ‖inner ℂ (E n) (V (φ k))‖ ^ 2 :=
        (hs k).tsum_le_tsum (hw_le k)
          (E.orthonormal.inner_products_summable (x := V (φ k)))
      _ ≤ ‖V (φ k)‖ ^ 2 := E.orthonormal.tsum_inner_products_le (x := V (φ k))
      _ = 1 := by rw [V.norm_map, φ.orthonormal.norm_eq_one, one_pow]
  refine ⟨κ, φ, μ, fun k => ⟨hμpos k, hμle k⟩, hself, ?_⟩
  intro k k' hkk'
  rw [hform, hspec, inner_smul_right, φ.orthonormal.inner_eq_zero hkk', mul_zero]

end ThermalCrystals.Compression
