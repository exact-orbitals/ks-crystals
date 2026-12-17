import ThermalCrystals.SharedCountCalibratedEntropy
import ThermalCrystals.LocalWindowPreparedSpectrum

/-!
# Separable mixtures and exterior marginals

A block of the antisymmetrized region basis is a (closed span of a) tensor
product `Hin ⊗ Hout`. Here it is modelled by a bilinear map `tens` with
`⟪a ⊗ b, a' ⊗ b'⟫ = ⟪a,a'⟫⟪b,b'⟫`. A *separable mixture* is a quadratic form
`F ↦ ∫ |⟪a_t ⊗ b_t, F⟫|² dτ(t)` with unit inside vectors `a_t`. Its exterior
marginal is the ensemble operator of `b`.

* `mixture_le_diag`: a separable mixture is dominated by `1 ⊗ (marginal)`, in
  the coordinates of a product basis `ψ ⊗ η` where `η` diagonalizes the
  marginal. This is the domination field `dom` of the chart.
* `mixture_marginal`: summing the mixture over an inside Hilbert basis gives
  the marginal (a partial trace). This is the `trialMarginal` computation.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
namespace ExteriorMarginal

section Block
variable {Hin Hout P : Type} [NormedAddCommGroup Hin] [InnerProductSpace ℂ Hin] [CompleteSpace Hin]
  [NormedAddCommGroup Hout] [InnerProductSpace ℂ Hout] [CompleteSpace Hout]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]

/-- Expansion of a tensor against a finite combination of tensors. -/
theorem inner_tens_sum (tens : Hin →ₗ[ℂ] Hout →ₗ[ℂ] P)
    (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
    {κ ε : Type} (ψ : κ → Hin) (η : ε → Hout) (G : Finset (κ × ε)) (c : κ × ε → ℂ) (a : Hin) (b : Hout) :
    inner ℂ (tens a b) (∑ p ∈ G, c p • tens (ψ p.1) (η p.2)) =
      ∑ p ∈ G, c p * (inner ℂ a (ψ p.1) * inner ℂ b (η p.2)) := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_right, inner_tens]

/-- A finite sum over pairs, written over the rectangle of its projections. -/
theorem sum_rect {κ ε M : Type} [AddCommMonoid M] [DecidableEq κ] [DecidableEq ε]
    (G : Finset (κ × ε)) (f : κ × ε → M) :
    ∑ p ∈ G, f p = ∑ k ∈ G.image Prod.fst, ∑ e ∈ G.image Prod.snd, if (k, e) ∈ G then f (k, e) else 0 := by
  have sub : G ⊆ G.image Prod.fst ×ˢ G.image Prod.snd := fun p hp =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  rw [← Finset.sum_product' (f := fun k e => if (k, e) ∈ G then f (k, e) else 0)]
  simp only [Prod.mk.eta]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]

/-- Quadratic form of a finite combination of eigenvectors. -/
theorem re_inner_eigen_sum {ε : Type} (η : HilbertBasis ε ℂ Hout) (R : Hout →L[ℂ] Hout)
    (lam : ε → ℝ) (heig : ∀ e, R (η e) = (lam e : ℂ) • η e) (E : Finset ε) (d : ε → ℂ) :
    (inner ℂ (∑ e ∈ E, d e • η e) (R (∑ e ∈ E, d e • η e))).re = ∑ e ∈ E, lam e * ‖d e‖^2 := by
  have h : R (∑ e ∈ E, d e • η e) = ∑ e ∈ E, (d e * lam e) • η e := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, heig, smul_smul]
  rw [h, η.orthonormal.inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, Complex.conj_mul', mul_comm]
  norm_cast

/-- **Separable mixtures are dominated by their exterior marginal.** -/
theorem mixture_le_diag (tens : Hin →ₗ[ℂ] Hout →ₗ[ℂ] P)
    (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
    {κ ε : Type} (ψ : HilbertBasis κ ℂ Hin) (η : HilbertBasis ε ℂ Hout) (R : Hout →L[ℂ] Hout)
    (lam : ε → ℝ) (heig : ∀ e, R (η e) = (lam e : ℂ) • η e)
    {Z : Type} [MeasurableSpace Z] (τ : Measure Z) (a : Z → Hin) (b : Z → Hout)
    (ha : ∀ t, ‖a t‖ ≤ 1) (hb : AEStronglyMeasurable b τ)
    (hint : ∀ g, Integrable (fun t => ‖inner ℂ (b t) g‖^2) τ)
    (hR : ∀ g, (inner ℂ g (R g)).re = ∫ t, ‖inner ℂ (b t) g‖^2 ∂τ)
    (G : Finset (κ × ε)) (c : κ × ε → ℂ) :
    (∫⁻ t, ENNReal.ofReal (‖inner ℂ (tens (a t) (b t)) (∑ p ∈ G, c p • tens (ψ p.1) (η p.2))‖^2) ∂τ) ≤
      ENNReal.ofReal (∑ p ∈ G, lam p.2 * ‖c p‖^2) := by
  classical
  let I := G.image Prod.fst
  let E := G.image Prod.snd
  let c' : κ → ε → ℂ := fun k e => if (k, e) ∈ G then c (k, e) else 0
  let g : κ → Hout := fun k => ∑ e ∈ E, c' k e • η e
  have point t : inner ℂ (tens (a t) (b t)) (∑ p ∈ G, c p • tens (ψ p.1) (η p.2)) =
      ∑ k ∈ I, inner ℂ (a t) (ψ k) * inner ℂ (b t) (g k) := by
    rw [inner_tens_sum tens inner_tens, sum_rect]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [c']
    split_ifs <;> ring
  have bound t : ‖inner ℂ (tens (a t) (b t)) (∑ p ∈ G, c p • tens (ψ p.1) (η p.2))‖^2 ≤
      ∑ k ∈ I, ‖inner ℂ (b t) (g k)‖^2 := by
    rw [point]
    have h1 : ‖∑ k ∈ I, inner ℂ (a t) (ψ k) * inner ℂ (b t) (g k)‖ ≤
        ∑ k ∈ I, ‖inner ℂ (a t) (ψ k)‖ * ‖inner ℂ (b t) (g k)‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun k => ‖inner ℂ (a t) (ψ k)‖)
      (fun k => ‖inner ℂ (b t) (g k)‖)
    have h3 : ∑ k ∈ I, ‖inner ℂ (a t) (ψ k)‖^2 ≤ 1 := by
      have hb := ψ.orthonormal.sum_inner_products_le (a t) (s := I)
      have e : ∀ k, ‖inner ℂ (a t) (ψ k)‖ = ‖inner ℂ (ψ k) (a t)‖ := fun k => norm_inner_symm _ _
      calc ∑ k ∈ I, ‖inner ℂ (a t) (ψ k)‖^2 = ∑ k ∈ I, ‖inner ℂ (ψ k) (a t)‖^2 := by simp only [e]
        _ ≤ ‖a t‖^2 := hb
        _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (ha t)
    calc ‖∑ k ∈ I, inner ℂ (a t) (ψ k) * inner ℂ (b t) (g k)‖^2
        ≤ (∑ k ∈ I, ‖inner ℂ (a t) (ψ k)‖ * ‖inner ℂ (b t) (g k)‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k ∈ I, ‖inner ℂ (a t) (ψ k)‖^2) * ∑ k ∈ I, ‖inner ℂ (b t) (g k)‖^2 := h2
      _ ≤ 1 * ∑ k ∈ I, ‖inner ℂ (b t) (g k)‖^2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ k ∈ I, ‖inner ℂ (b t) (g k)‖^2 := one_mul _
  have meas k : AEMeasurable (fun t => ENNReal.ofReal (‖inner ℂ (b t) (g k)‖^2)) τ :=
    ((hb.inner aestronglyMeasurable_const).norm.pow 2).aemeasurable.ennreal_ofReal
  calc (∫⁻ t, ENNReal.ofReal (‖inner ℂ (tens (a t) (b t)) (∑ p ∈ G, c p • tens (ψ p.1) (η p.2))‖^2) ∂τ)
        ≤ ∫⁻ t, ∑ k ∈ I, ENNReal.ofReal (‖inner ℂ (b t) (g k)‖^2) ∂τ := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (bound t)
    _ = ∑ k ∈ I, ∫⁻ t, ENNReal.ofReal (‖inner ℂ (b t) (g k)‖^2) ∂τ :=
        lintegral_finsetSum' _ fun k _ => meas k
    _ = ∑ k ∈ I, ENNReal.ofReal (∑ e ∈ E, lam e * ‖c' k e‖^2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ fun _ => sq_nonneg _),
          ← hR, re_inner_eigen_sum η R lam heig E (c' k)]
    _ = ENNReal.ofReal (∑ k ∈ I, ∑ e ∈ E, lam e * ‖c' k e‖^2) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        refine Finset.sum_nonneg fun e _ => ?_
        have := hR (η e)
        rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, η.orthonormal.1 e] at this
        have h0 : 0 ≤ lam e := by
          simp at this
          rw [this]
          exact integral_nonneg fun _ => sq_nonneg _
        positivity
    _ = ENNReal.ofReal (∑ p ∈ G, lam p.2 * ‖c p‖^2) := by
        rw [sum_rect G (fun p => lam p.2 * ‖c p‖^2)]
        refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_)
        simp only [c']
        split_ifs <;> simp

/-- **Partial trace of a separable mixture.** Summing a separable mixture with unit
inside vectors over an inside Hilbert basis leaves its exterior marginal. -/
theorem mixture_marginal (tens : Hin →ₗ[ℂ] Hout →ₗ[ℂ] P)
    (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
    {κ : Type} [Countable κ] (ψ : HilbertBasis κ ℂ Hin)
    {Z : Type} [MeasurableSpace Z] (τ : Measure Z) (a : Z → Hin) (b : Z → Hout)
    (ha : ∀ t, ‖a t‖ = 1) (haM : AEStronglyMeasurable a τ) (hb : AEStronglyMeasurable b τ) (g : Hout) :
    (∑' k, ∫⁻ t, ENNReal.ofReal (‖inner ℂ (tens (a t) (b t)) (tens (ψ k) g)‖^2) ∂τ) =
      ∫⁻ t, ENNReal.ofReal (‖inner ℂ (b t) g‖^2) ∂τ := by
  simp_rw [inner_tens, norm_mul, mul_pow]
  have m1 (k : κ) : AEMeasurable (fun t => ‖inner ℂ (a t) (ψ k)‖^2) τ := by
    have h1 : AEStronglyMeasurable (fun t => inner ℂ (a t) (ψ k)) τ :=
      haM.inner aestronglyMeasurable_const
    exact (h1.norm.pow 2).aemeasurable
  have m2 : AEMeasurable (fun t => ‖inner ℂ (b t) g‖^2) τ := by
    have h1 : AEStronglyMeasurable (fun t => inner ℂ (b t) g) τ :=
      hb.inner aestronglyMeasurable_const
    exact (h1.norm.pow 2).aemeasurable
  have m (k : κ) : AEMeasurable
      (fun t => ENNReal.ofReal (‖inner ℂ (a t) (ψ k)‖^2 * ‖inner ℂ (b t) g‖^2)) τ :=
    ((m1 k).mul m2).ennreal_ofReal
  rw [← lintegral_tsum m]
  refine lintegral_congr fun t => ?_
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [ENNReal.tsum_mul_right, unit_parseval ψ (a t) (ha t), one_mul]

end Block

section Basis
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem norm_tens (tens : E →ₗ[ℂ] F →ₗ[ℂ] Q)
    (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
    (a : E) (b : F) : ‖tens a b‖ = ‖a‖ * ‖b‖ := by
  have h := inner_tens a b a b
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tens a b‖^2 = (‖a‖ * ‖b‖)^2 := by
    rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'

/-- A continuous functional vanishing on a Hilbert basis vanishes. -/
theorem clm_vanish_of_basis {κ : Type} (ψ : HilbertBasis κ ℂ E) (f : E →L[ℂ] ℂ)
    (h : ∀ k, f (ψ k) = 0) (a : E) : f a = 0 := by
  have hs := (ψ.hasSum_repr a).mapL f
  simp only [map_smul, h, smul_zero] at hs
  exact (hasSum_zero.unique hs).symm

/-- Orthogonality to all basis tensors gives orthogonality to all tensors. -/
theorem tens_orth_of_basis (tens : E →ₗ[ℂ] F →ₗ[ℂ] Q)
    (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
    {κ ε : Type} (ψ : HilbertBasis κ ℂ E) (η : HilbertBasis ε ℂ F) (G : Q)
    (h : ∀ k e, inner ℂ (tens (ψ k) (η e)) G = 0) (a : E) (b : F) : inner ℂ (tens a b) G = 0 := by
  have nt := norm_tens tens inner_tens
  let fr : E → F →L[ℂ] ℂ := fun a' => LinearMap.mkContinuous ((innerₛₗ ℂ G).comp (tens a'))
    (‖G‖ * ‖a'‖) fun b' => by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply]
      calc ‖inner ℂ G (tens a' b')‖ ≤ ‖G‖ * ‖tens a' b'‖ := norm_inner_le_norm _ _
        _ = ‖G‖ * ‖a'‖ * ‖b'‖ := by rw [nt, mul_assoc]
  have step1 k b' : inner ℂ G (tens (ψ k) b') = 0 := by
    have := clm_vanish_of_basis η (fr (ψ k)) (fun e => by
      change inner ℂ G (tens (ψ k) (η e)) = 0
      rw [← inner_conj_symm, h, map_zero]) b'
    exact this
  let fl : E →L[ℂ] ℂ := LinearMap.mkContinuous ((innerₛₗ ℂ G).comp (tens.flip b))
    (‖G‖ * ‖b‖) fun a' => by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, LinearMap.flip_apply]
      calc ‖inner ℂ G (tens a' b)‖ ≤ ‖G‖ * ‖tens a' b‖ := norm_inner_le_norm _ _
        _ = ‖G‖ * ‖b‖ * ‖a'‖ := by rw [nt]; ring
  have := clm_vanish_of_basis ψ fl (fun k => step1 k b) a
  change inner ℂ G (tens a b) = 0 at this
  rw [← inner_conj_symm, this, map_zero]

/-- A vector orthogonal to a Hilbert basis vanishes. -/
theorem eq_zero_of_basis {κ : Type} (ψ : HilbertBasis κ ℂ E) (z : E) (h : ∀ k, inner ℂ (ψ k) z = 0) :
    z = 0 := by
  have := ψ.tsum_inner_mul_inner z z
  simp only [h, mul_zero, tsum_zero] at this
  exact inner_self_eq_zero.mp this.symm

end Basis

/-! ### The chart from block coordinates and a separable trial -/

section Chart
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : Submodule ℂ H)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Hin Hout P : ι → Type)
  [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
  [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
  [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]

/-- **Block coordinates of an antisymmetric space** (the API used by the chart).
For each inside count `n`: a tensor product `tens n : Hin n × Hout n → P n` (antisymmetric
inside ⊗ antisymmetric outside of the representative block `J_n`), the block map
`R n = √C(N,n) · blockRestrict_{J_n}` and its partial inverse `B n = √C(N,n) ·
blockAntisymmetrize_{J_n}` (`countUnitary` of `RegionBlockAsym` and its inverse). -/
structure BlockAPI where
  tens : ∀ n, Hin n →ₗ[ℂ] Hout n →ₗ[ℂ] P n
  inner_tens : ∀ n a b a' b', inner ℂ (tens n a b) (tens n a' b') = inner ℂ a a' * inner ℂ b b'
  R : ∀ n, H →L[ℂ] P n
  B : ∀ n, P n → H
  B_mem : ∀ n F, B n F ∈ A
  adj : ∀ n F x, x ∈ A → inner ℂ (B n F) x = inner ℂ F (R n x)
  RB : ∀ n a b, R n (B n (tens n a b)) = tens n a b
  RB_off : ∀ n n', n ≠ n' → ∀ a b, R n' (B n (tens n a b)) = 0
  complete : ∀ x ∈ A, (∀ n a b, inner ℂ (tens n a b) (R n x) = 0) → x = 0

namespace BlockAPI
variable {A Hin Hout P} (api : BlockAPI A Hin Hout P)

/-- The chart vectors: `B n (ψ_k ⊗ η_e)` on the antisymmetric space, `c j` on its complement. -/
def vec {κ ε : ι → Type} {ρ : Type} (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (c : HilbertBasis ρ ℂ Aᗮ) :
    (Σ n, κ n × ε n) ⊕ ρ → H :=
  Sum.elim (fun q => api.B q.1 (api.tens q.1 (ψ q.1 q.2.1) (η q.1 q.2.2))) (fun j => (c j : H))

theorem inner_B_B {n n' : ι} (a : Hin n) (b : Hout n) (a' : Hin n') (b' : Hout n') :
    inner ℂ (api.B n (api.tens n a b)) (api.B n' (api.tens n' a' b')) =
      if h : n = n' then inner ℂ (api.tens n' (h ▸ a) (h ▸ b)) (api.tens n' a' b') else 0 := by
  rw [api.adj n _ _ (api.B_mem _ _)]
  split_ifs with h
  · subst h; rw [api.RB]
  · rw [api.RB_off n' n (Ne.symm h), inner_zero_right]

theorem orthonormal_vec {κ ε : ι → Type} {ρ : Type} (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (c : HilbertBasis ρ ℂ Aᗮ) :
    Orthonormal ℂ (api.vec ψ η c) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (⟨n, k, e⟩ | j) (⟨n', k', e'⟩ | j')
  · simp only [vec, Sum.elim_inl]
    rw [inner_B_B]
    by_cases h : n = n'
    · subst h
      simp only [dite_true, api.inner_tens, orthonormal_iff_ite.mp (ψ n).orthonormal,
        orthonormal_iff_ite.mp (η n).orthonormal]
      by_cases hk : k = k' <;> by_cases he : e = e' <;> simp [hk, he]
    · simp [h]
  · simp only [vec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact Submodule.inner_right_of_mem_orthogonal (api.B_mem _ _) (c j').2
  · simp only [vec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact Submodule.inner_left_of_mem_orthogonal (api.B_mem _ _) (c j).2
  · simp only [vec, Sum.elim_inr, Sum.inr.injEq]
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp c.orthonormal]

theorem span_vec_orth_eq_bot [CompleteSpace A] {κ ε : ι → Type} {ρ : Type}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (c : HilbertBasis ρ ℂ Aᗮ) :
    (Submodule.span ℂ (Set.range (api.vec ψ η c)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hv i : inner ℂ (api.vec ψ η c i) x = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
  have hr := A.sub_starProjection_mem_orthogonal x
  set y := A.starProjection x
  have hy : y ∈ A := A.starProjection_apply_mem x
  have r0 : x - y = 0 := by
    have : (⟨x - y, hr⟩ : Aᗮ) = 0 := by
      apply eq_zero_of_basis c
      intro j
      rw [Submodule.coe_inner]
      change inner ℂ (c j : H) (x - y) = 0
      rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hy (c j).2, sub_zero]
      exact hv (Sum.inr j)
    exact congrArg Subtype.val this
  have y0 : y = 0 := by
    apply api.complete y hy
    intro n
    apply tens_orth_of_basis (api.tens n) (api.inner_tens n) (ψ n) (η n)
    intro k e
    rw [← api.adj n _ _ hy]
    have h1 := hv (Sum.inl ⟨n, k, e⟩)
    have h2 : inner ℂ (api.B n (api.tens n (ψ n k) (η n e))) (x - y) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (api.B_mem _ _) hr
    simp only [vec, Sum.elim_inl] at h1
    rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
    exact h2
  rw [sub_eq_zero] at r0
  rw [r0, y0]

/-- **The chart basis**: the antisymmetrized region basis `B n (ψ_k ⊗ η_e)` on the
antisymmetric space, completed by a Hilbert basis of its orthogonal complement. -/
def chartBasis [CompleteSpace A] {κ ε : ι → Type} {ρ : Type}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (c : HilbertBasis ρ ℂ Aᗮ) :
    HilbertBasis ((Σ n, κ n × ε n) ⊕ ρ) ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot (api.orthonormal_vec ψ η c) (api.span_vec_orth_eq_bot ψ η c)

theorem coe_chartBasis [CompleteSpace A] {κ ε : ι → Type} {ρ : Type}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (c : HilbertBasis ρ ℂ Aᗮ) :
    ⇑(api.chartBasis ψ η c) = api.vec ψ η c :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end BlockAPI

/-- A positive operator with range in `A` vanishes on `Aᗮ`. -/
theorem positive_kill {S : H →L[ℂ] H} (hS : S.IsPositive) (hSA : ∀ x, S x ∈ A)
    {z : H} (hz : z ∈ Aᗮ) : S z = 0 := by
  have h : inner ℂ (S z) (S z) = 0 := by
    rw [hS.inner_left_eq_inner_right]
    exact Submodule.inner_left_of_mem_orthogonal (hSA _) hz
  exact inner_self_eq_zero.mp h

/-- **A separable trial in block coordinates.** The form of the trial operator `op` on the
antisymmetric space is, count by count, a separable mixture `∫ |⟪a_t ⊗ b_t, R n x⟫|² dτ`
with unit inside vectors; and the postselected operator `T` has, block by block, the same
exterior marginal divided by `p`. -/
structure SeparableTrial (api : BlockAPI A Hin Hout P) (op T : H →L[ℂ] H) (p : ℝ)
    (Z : ι → Type) [∀ n, MeasurableSpace (Z n)] where
  τ : ∀ n, Measure (Z n)
  a : ∀ n, Z n → Hin n
  b : ∀ n, Z n → Hout n
  a_norm : ∀ n t, ‖a n t‖ = 1
  a_meas : ∀ n, AEStronglyMeasurable (a n) (τ n)
  b_meas : ∀ n, AEStronglyMeasurable (b n) (τ n)
  b_sq : ∀ n, Integrable (fun t => ‖b n t‖^2) (τ n)
  op_form : ∀ x ∈ A, ENNReal.ofReal (inner ℂ x (op x)).re =
    ∑ n, ∫⁻ t, ENNReal.ofReal (‖inner ℂ (api.tens n (a n t) (b n t)) (api.R n x)‖^2) ∂τ n
  T_marginal : ∀ n {κ : Type} [Countable κ] (ψ : HilbertBasis κ ℂ (Hin n)) (g : Hout n),
    (∑' k, ENNReal.ofReal (inner ℂ (api.B n (api.tens n (ψ k) g))
      (T (api.B n (api.tens n (ψ k) g)))).re) =
      ENNReal.ofReal p⁻¹ * ∫⁻ t, ENNReal.ofReal (‖inner ℂ (b n t) g‖^2) ∂τ n

/-- Exterior label of a chart index: the count and the exterior basis index. -/
def chartExt {κ ε : ι → Type} {ρ : Type} : (Σ n, κ n × ε n) ⊕ ρ → (Σ n, ε n) ⊕ ρ :=
  Sum.map (fun q => ⟨q.1, q.2.2⟩) id

/-- Exterior weights: marginal eigenvalue over `p`, zero on the complement. -/
def chartB {ε : ι → Type} {ρ : Type} (lam : ∀ n, ε n → ℝ) (p : ℝ) : (Σ n, ε n) ⊕ ρ → ℝ :=
  Sum.elim (fun x => lam x.1 x.2 / p) 0

/-- The fibre of an exterior label `(n, e)` is the inside basis index set `κ n`. -/
def fibreEquiv {κ ε : ι → Type} {ρ : Type} (n : ι) (e : ε n) :
    κ n ≃ {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = Sum.inl ⟨n, e⟩} :=
  Equiv.ofBijective (fun k => ⟨Sum.inl ⟨n, k, e⟩, rfl⟩) (by
    constructor
    · intro k k' h
      have h' := congrArg Subtype.val h
      simpa using h'
    · rintro ⟨(⟨n', k', e'⟩ | j), h⟩
      · simp only [chartExt, Sum.map_inl, Sum.inl.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        cases h2
        exact ⟨k', rfl⟩
      · simp [chartExt] at h)

theorem fibreEquiv_apply {κ ε : ι → Type} {ρ : Type} (n : ι) (e : ε n) (k : κ n) :
    ((fibreEquiv (ρ := ρ) n e k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = Sum.inl ⟨n, e⟩}) :
      (Σ n, κ n × ε n) ⊕ ρ) = Sum.inl ⟨n, k, e⟩ := rfl

theorem fibre_inr {κ ε : ι → Type} {ρ : Type} (j : ρ)
    (k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = Sum.inr j}) : k.1 = Sum.inr j := by
  rcases k with ⟨(q | j'), h⟩
  · simp [chartExt] at h
  · simpa [chartExt] using h

namespace BlockAPI
variable {A Hin Hout P} (api : BlockAPI A Hin Hout P)

/-- The quadratic form of `op` at a chart vector of the antisymmetric space. -/
theorem op_at_vec {op T : H →L[ℂ] H} {p : ℝ} {Z : ι → Type} [∀ n, MeasurableSpace (Z n)]
    (st : SeparableTrial A Hin Hout P api op T p Z) (n : ι) (a : Hin n) (b : Hout n) :
    ENNReal.ofReal (inner ℂ (api.B n (api.tens n a b)) (op (api.B n (api.tens n a b)))).re =
      ∫⁻ t, ENNReal.ofReal (‖inner ℂ (api.tens n (st.a n t) (st.b n t)) (api.tens n a b)‖^2) ∂st.τ n := by
  rw [st.op_form _ (api.B_mem _ _), Finset.sum_eq_single n]
  · rw [api.RB]
  · intro n' _ hn'
    rw [api.RB_off n n' (Ne.symm hn')]
    simp
  · simp

/-- **The exterior side of the chart from a separable trial.** For block coordinates of
the antisymmetric space `A`, a trial operator `op ≥ 0` with range in `A` whose form is a
separable mixture, a postselected `T ≥ 0` with range in `A` and the same exterior marginal,
and the spectrum `(e, q)` of `op / p`: there is an exterior basis `η` (an eigenbasis of each
exterior marginal) such that the chart basis `B n (ψ_k ⊗ η_e)` ⊕ `c` satisfies the fields
`b_range`, `dom`, `trialMarginal` and `postMarginal` of `CalibratedProductChart`, with
`ext = chartExt` and `b = chartB lam p`. -/
theorem exterior_chart [CompleteSpace A] {op T : H →L[ℂ] H} {p : ℝ} {Z : ι → Type}
    [∀ n, MeasurableSpace (Z n)] (st : SeparableTrial A Hin Hout P api op T p Z) (hp : 0 < p)
    (hop : op.IsPositive) (hopA : ∀ x, op x ∈ A) (hT : T.IsPositive) (hTA : ∀ x, T x ∈ A)
    {J : Type} (e : HilbertBasis J ℂ H) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hq1 : (∑' j, ENNReal.ofReal (q j)) = 1) (heig : ∀ j, op (e j) = ((p * q j : ℝ) : ℂ) • e j)
    {κ : ι → Type} [∀ n, Countable (κ n)] (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    {ρ : Type} (c : HilbertBasis ρ ℂ Aᗮ) :
    ∃ (ε : ι → Type) (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (lam : ∀ n, ε n → ℝ),
      (∀ x, chartB (ρ := ρ) lam p x ∈ Icc (0:ℝ) 1) ∧
      (∀ (F : Finset ((Σ n, κ n × ε n) ⊕ ρ)) (d : (Σ n, κ n × ε n) ⊕ ρ → ℂ),
        (inner ℂ (∑ k ∈ F, d k • api.chartBasis ψ η c k)
          (op (∑ k ∈ F, d k • api.chartBasis ψ η c k))).re ≤
          p * ∑ k ∈ F, chartB lam p (chartExt k) * ‖d k‖^2) ∧
      (∀ x, (∑' i, ∑' k : {k // chartExt k = x},
        ENNReal.ofReal (q i * ‖inner ℂ (e i) (api.chartBasis ψ η c k.1)‖^2)) =
          ENNReal.ofReal (chartB lam p x)) ∧
      (∀ x, (∑' k : {k // chartExt k = x}, ENNReal.ofReal
        (inner ℂ (api.chartBasis ψ η c k.1) (T (api.chartBasis ψ η c k.1))).re) =
          ENNReal.ofReal (chartB lam p x)) := by
  classical
  -- the exterior marginals and their eigenbases
  let Rb := fun n => ensembleOperator (st.τ n) (st.b n)
  have hint n (g : Hout n) : Integrable (fun t => ‖inner ℂ (st.b n t) g‖^2) (st.τ n) := by
    refine ((st.b_sq n).mul_const (‖g‖^2)).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((st.b_meas n).inner aestronglyMeasurable_const).norm.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have quad n (g : Hout n) : inner ℂ g (Rb n g) = ((∫ t, ‖inner ℂ (st.b n t) g‖^2 ∂st.τ n : ℝ) : ℂ) :=
    ensembleOperator_quad (st.τ n) (st.b n) (st.b_meas n) (st.b_sq n) g
  have symm n : (Rb n).IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    change conj (inner ℂ (Rb n v) v) = inner ℂ (Rb n v) v
    rw [← inner_conj_symm, quad, Complex.conj_conj, Complex.conj_ofReal]
  have spec n := compact_symmetric_eigenbasis (Rb n) (ensembleOperator_compact _ _) (symm n)
  choose ε η eig heig' using spec
  let lam : ∀ n, ε n → ℝ := fun n k => ∫ t, ‖inner ℂ (st.b n t) (η n k)‖^2 ∂st.τ n
  have hlam0 n k : 0 ≤ lam n k := integral_nonneg fun _ => sq_nonneg _
  have hlam n k : Rb n (η n k) = (lam n k : ℂ) • η n k := by
    have h := quad n (η n k)
    rw [heig', inner_smul_right, orthonormal_iff_ite.mp (η n).orthonormal k k, if_pos rfl,
      mul_one] at h
    rw [heig', h]
  have hR n (g : Hout n) : (inner ℂ g (Rb n g)).re = ∫ t, ‖inner ℂ (st.b n t) g‖^2 ∂st.τ n := by
    rw [quad, Complex.ofReal_re]
  have lamE n k : ENNReal.ofReal (lam n k) =
      ∫⁻ t, ENNReal.ofReal (‖inner ℂ (st.b n t) (η n k)‖^2) ∂st.τ n :=
    ofReal_integral_eq_lintegral_ofReal (hint n _) (ae_of_all _ fun _ => sq_nonneg _)
  refine ⟨ε, η, lam, ?_⟩
  set u := api.chartBasis ψ η c with hu
  have uinl n k e' : u (Sum.inl ⟨n, k, e'⟩) = api.B n (api.tens n (ψ n k) (η n e')) := by
    rw [hu, coe_chartBasis]; rfl
  have uinr j : u (Sum.inr j) = (c j : H) := by
    rw [hu, coe_chartBasis]; rfl
  have kill_op j : op (u (Sum.inr j)) = 0 := by
    rw [uinr]; exact positive_kill A hop hopA (c j).2
  have kill_T j : T (u (Sum.inr j)) = 0 := by
    rw [uinr]; exact positive_kill A hT hTA (c j).2
  -- the spectral expansion of `op`
  have spec_op (x : H) : (∑' i, ENNReal.ofReal (q i * ‖inner ℂ (e i) x‖^2)) =
      ENNReal.ofReal ((inner ℂ x (op x)).re / p) := by
    have h := (spectral_diag_hasSum op hop e (fun j => p * q j) heig x).div_const p
    have h' : HasSum (fun i => q i * ‖inner ℂ (e i) x‖^2) ((inner ℂ x (op x)).re / p) := by
      convert h using 1
      funext i
      field_simp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hq i) (sq_nonneg _)) h'.summable,
      h'.tsum_eq]
  -- the trial marginal
  have trial x : (∑' i, ∑' k : {k // chartExt k = x},
      ENNReal.ofReal (q i * ‖inner ℂ (e i) (u k.1)‖^2)) = ENNReal.ofReal (chartB lam p x) := by
    rw [tsum_comm]
    simp_rw [spec_op]
    rcases x with ⟨n, e'⟩ | j
    · rw [← (fibreEquiv (κ := κ) (ρ := ρ) n e').tsum_eq]
      simp_rw [fibreEquiv_apply, uinl]
      have : ∀ k : κ n, ENNReal.ofReal
          ((inner ℂ (api.B n (api.tens n (ψ n k) (η n e')))
            (op (api.B n (api.tens n (ψ n k) (η n e'))))).re / p) =
          (∫⁻ t, ENNReal.ofReal (‖inner ℂ (api.tens n (st.a n t) (st.b n t))
            (api.tens n (ψ n k) (η n e'))‖^2) ∂st.τ n) * ENNReal.ofReal p⁻¹ := by
        intro k
        rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr hp.le), api.op_at_vec st]
      simp_rw [this]
      rw [ENNReal.tsum_mul_right, mixture_marginal (api.tens n) (api.inner_tens n) (ψ n) (st.τ n)
        (st.a n) (st.b n) (st.a_norm n) (st.a_meas n) (st.b_meas n), ← lamE, chartB, Sum.elim_inl,
        div_eq_mul_inv, ENNReal.ofReal_mul (hlam0 n e')]
    · have : ∀ k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = Sum.inr j},
          ENNReal.ofReal ((inner ℂ (u k.1) (op (u k.1))).re / p) = 0 := by
        intro k
        rw [fibre_inr j k, kill_op, inner_zero_right]
        simp
      simp_rw [this]
      simp [chartB]
  refine ⟨?_, ?_, trial, ?_⟩
  · -- b_range
    intro x
    have nn : 0 ≤ chartB lam p x := by
      rcases x with ⟨n, e'⟩ | j
      · exact div_nonneg (hlam0 n e') hp.le
      · exact le_rfl
    refine ⟨nn, ?_⟩
    have h := trial x
    have le : (∑' i, ∑' k : {k // chartExt k = x},
        ENNReal.ofReal (q i * ‖inner ℂ (e i) (u k.1)‖^2)) ≤ 1 := by
      calc _ ≤ ∑' i, ENNReal.ofReal (q i) * 1 := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            simp_rw [ENNReal.ofReal_mul (hq i)]
            rw [ENNReal.tsum_mul_left]
            gcongr
            calc _ ≤ ∑' k, ENNReal.ofReal (‖inner ℂ (e i) (u k)‖^2) :=
                  tsum_comp_le_tsum_of_injective Subtype.val_injective
                    (fun k => ENNReal.ofReal (‖inner ℂ (e i) (u k)‖^2))
              _ = 1 := unit_parseval u (e i) ((e.orthonormal).1 i)
        _ = 1 := by simp [hq1]
    rw [h] at le
    exact ENNReal.ofReal_le_one.mp le
  · -- dom
    intro F d
    set FL := F.toLeft
    set FR := F.toRight
    let FLn : ∀ n, Finset (κ n × ε n) := fun n =>
      FL.preimage (Sigma.mk (β := fun n => κ n × ε n) n) sigma_mk_injective.injOn
    have hFL : Finset.univ.sigma FLn = FL := Finset.sigma_preimage_mk_of_subset FL (Finset.subset_univ _)
    have uinl' n (pr : κ n × ε n) : u (Sum.inl ⟨n, pr⟩) = api.B n (api.tens n (ψ n pr.1) (η n pr.2)) :=
      uinl n pr.1 pr.2
    set xA := ∑ q ∈ FL, d (Sum.inl q) • u (Sum.inl q) with hxAdef
    set xr := ∑ j ∈ FR, d (Sum.inr j) • u (Sum.inr j) with hxrdef
    have hx : ∑ k ∈ F, d k • u k = xA + xr := Finset.sum_sum_eq_sum_toLeft_add_sum_toRight _ _
    have hxA : xA ∈ A := A.sum_mem fun q _ => A.smul_mem _ (by rw [uinl']; exact api.B_mem _ _)
    have hxr : xr ∈ Aᗮ := Aᗮ.sum_mem fun j _ => Aᗮ.smul_mem _ (by rw [uinr]; exact (c j).2)
    have reduce : (inner ℂ (xA + xr) (op (xA + xr))).re = (inner ℂ xA (op xA)).re := by
      rw [map_add, positive_kill A hop hopA hxr, add_zero, inner_add_left,
        Submodule.inner_left_of_mem_orthogonal (hopA xA) hxr, add_zero]
    have RxA n : api.R n xA = ∑ pr ∈ FLn n, d (Sum.inl ⟨n, pr⟩) • api.tens n (ψ n pr.1) (η n pr.2) := by
      calc api.R n xA = ∑ q ∈ Finset.univ.sigma FLn, d (Sum.inl q) • api.R n (u (Sum.inl q)) := by
            rw [hFL, hxAdef, map_sum]
            exact Finset.sum_congr rfl fun q _ => map_smul _ _ _
        _ = _ := by
            rw [Finset.sum_sigma, Finset.sum_eq_single n]
            · exact Finset.sum_congr rfl fun pr _ => by rw [uinl', api.RB]
            · intro n' _ hn'
              exact Finset.sum_eq_zero fun pr _ => by rw [uinl', api.RB_off n' n hn', smul_zero]
            · simp
    have lhs : ENNReal.ofReal (inner ℂ xA (op xA)).re ≤
        ENNReal.ofReal (∑ q ∈ FL, lam q.1 q.2.2 * ‖d (Sum.inl q)‖^2) := by
      rw [st.op_form xA hxA]
      calc _ ≤ ∑ n, ENNReal.ofReal (∑ pr ∈ FLn n, lam n pr.2 * ‖d (Sum.inl ⟨n, pr⟩)‖^2) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [RxA n]
            exact mixture_le_diag (api.tens n) (api.inner_tens n) (ψ n) (η n) (Rb n) (lam n)
              (hlam n) (st.τ n) (st.a n) (st.b n) (fun t => (st.a_norm n t).le) (st.b_meas n)
              (hint n) (hR n) (FLn n) (fun pr => d (Sum.inl ⟨n, pr⟩))
        _ = ENNReal.ofReal (∑ n, ∑ pr ∈ FLn n, lam n pr.2 * ‖d (Sum.inl ⟨n, pr⟩)‖^2) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro n _
            exact Finset.sum_nonneg fun pr _ => mul_nonneg (hlam0 n pr.2) (sq_nonneg _)
        _ = _ := by
            rw [← hFL, Finset.sum_sigma]
    have rhs : p * ∑ k ∈ F, chartB lam p (chartExt k) * ‖d k‖^2 =
        ∑ q ∈ FL, lam q.1 q.2.2 * ‖d (Sum.inl q)‖^2 := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [chartExt, chartB, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp
    have rnn : 0 ≤ ∑ q ∈ FL, lam q.1 q.2.2 * ‖d (Sum.inl q)‖^2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hlam0 _ _) (sq_nonneg _)
    rw [hx, reduce, rhs]
    exact (ENNReal.ofReal_le_ofReal_iff rnn).mp lhs
  · -- postMarginal
    rintro (⟨n, e'⟩ | j)
    · rw [← (fibreEquiv (κ := κ) (ρ := ρ) n e').tsum_eq]
      simp_rw [fibreEquiv_apply, uinl]
      rw [st.T_marginal n (ψ n) (η n e'), ← lamE, chartB, Sum.elim_inl, div_eq_mul_inv,
        ENNReal.ofReal_mul (hlam0 n e'), mul_comm]
    · have : ∀ k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = Sum.inr j},
          ENNReal.ofReal (inner ℂ (u k.1) (T (u k.1))).re = 0 := by
        intro k
        rw [fibre_inr j k, kill_T, inner_zero_right]
        simp
      simp_rw [this]
      simp [chartB]

end BlockAPI

end Chart

end ExteriorMarginal
end ThermalCrystals.PhysicalBoundary

/-! ### The window: the actual trial and postselected operators -/

namespace ThermalCrystals.PhysicalBoundary

theorem SpinTrace.space_le_fermion {N : ℕ} (s : SpinTrace N) (S : Lattice) :
    s.space S ≤ FermionSpace S N := by
  cases s with
  | full => exact le_rfl
  | fixed k => exact inf_le_left

/-! ### The alternating extension against an antisymmetric vector -/

section Collapse
variable {n m N : ℕ}

/-- **Collapse of an alternating extension.** Let `W` be the alternating sum over all label
permutations of a function `G` of (inside list, outside list), placed by `chamberJoin e`.
Against an antisymmetric `x`, every permutation contributes the same overlap, so
`⟪W, x⟫ = conj c · N! · ∫ conj G · (x ∘ chamberJoin e)`. -/
theorem inner_alternating_fermion (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (G : SectorConfig n × SectorConfig m → ℂ)
    (hG : MemLp G 2 ((fermionConfigMeasure S n).prod (fermionConfigMeasure S m))) (c : ℂ)
    {W x : SpaceSpinL2 S N}
    (hW : ⇑W =ᵐ[fermionConfigMeasure S N] fun z => c * ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * G ((chamberJoin e).symm (z ∘ σ)))
    (hx : x ∈ FermionSpace S N) :
    inner ℂ W x = conj c * (Fintype.card (Equiv.Perm (Fin N)) : ℂ) *
      ∫ q, conj (G q) * x (chamberJoin e q) ∂((fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) := by
  classical
  set ρ := fermionConfigMeasure S N
  have hE := chamberJoin_preserving S e
  have hEs : MeasurePreserving (chamberJoin e).symm ρ
      ((fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) := hE.symm _
  have hg : MemLp (fun z => G ((chamberJoin e).symm z)) 2 ρ := hG.comp_measurePreserving hEs
  set G0 : SpaceSpinL2 S N := hg.toLp _
  have perm (σ : Equiv.Perm (Fin N)) : MeasurePreserving (fun z : SectorConfig N => z ∘ σ) ρ ρ :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have each (σ : Equiv.Perm (Fin N)) :
      ⇑(((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ G0) =ᵐ[ρ]
        fun z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * G ((chamberJoin e).symm (z ∘ σ)) := by
    have h1 := fermionPerm_apply_ae σ G0
    have h2 : (fun z => G0 (z ∘ σ)) =ᵐ[ρ] fun z => G ((chamberJoin e).symm (z ∘ σ)) :=
      (perm σ).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
    filter_upwards [Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) (fermionPerm S σ G0), h1, h2]
      with z hz hz1 hz2
    rw [hz, Pi.smul_apply, hz1, hz2, smul_eq_mul]
  have hWeq : W = c • ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ G0 := by
    apply Lp.ext
    refine hW.trans ?_
    have hs := Lp.coeFn_finsetSum Finset.univ
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ G0)
    have hsum := eventuallyEq_sum (s := Finset.univ) fun σ (_ : σ ∈ Finset.univ) => each σ
    filter_upwards [Lp.coeFn_smul c (∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ G0),
      hs, hsum] with z hz hz1 hz2
    simp only [hz, Pi.smul_apply, hz1, hz2, smul_eq_mul, Finset.sum_apply]
  have term (σ : Equiv.Perm (Fin N)) :
      inner ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ G0) x = inner ℂ G0 x := by
    have inv : fermionPerm S σ (fermionPerm S σ⁻¹ x) = x := by
      rw [← fermionPerm_mul, mul_inv_cancel, fermionPerm_one]
    rw [inner_smul_left]
    conv_lhs => rw [← inv]
    rw [fermionPerm_unitary, (mem_fermionSpace x).mp hx σ⁻¹,
      inner_smul_right, Equiv.Perm.sign_inv, ← mul_assoc]
    have : conj (((Equiv.Perm.sign σ : ℤ) : ℂ)) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rw [map_intCast, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [this, one_mul]
  have base : inner ℂ G0 x =
      ∫ q, conj (G q) * x (chamberJoin e q) ∂((fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) := by
    rw [L2.inner_def]
    calc (∫ z, inner ℂ (G0 z) (x z) ∂ρ) = ∫ z, conj (G ((chamberJoin e).symm z)) * x z ∂ρ := by
          refine integral_congr_ae ?_
          filter_upwards [hg.coeFn_toLp] with z hz
          rw [RCLike.inner_apply', hz]
      _ = _ := by
          rw [← hE.integral_comp' (fun z => conj (G ((chamberJoin e).symm z)) * x z)]
          simp only [MeasurableEquiv.symm_apply_apply]
  rw [hWeq, inner_smul_left, sum_inner, Finset.sum_congr rfl fun σ _ => term σ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, base, mul_assoc]
end Collapse

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

private theorem tagged_perm {N : ℕ} (U : Set Cell) (x : SectorConfig N)
    (σ : Equiv.Perm (Fin N)) : taggedCount U (x ∘ σ) = taggedCount U x := by
  classical
  unfold taggedCount regionTagCount
  congr 1
  simp only [Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if (x i).1 ∈ U then (1:ℕ) else 0)

/-- The calibrated gate is permutation symmetric. -/
theorem gate_perm (x : SectorConfig w.D.N) (σ : Equiv.Perm (Fin w.D.N)) :
    w.D.gate (x ∘ σ) = w.D.gate x := by
  rw [w.val, w.val, tagged_perm]
  simp only [CountWindow.physGate, RadialCountGate.symmetric]

theorem op_mem_fermion (z : SpaceSpinL2 w.D.S w.D.N) : w.op z ∈ FermionSpace w.D.S w.D.N :=
  SpinTrace.space_le_fermion _ _ (w.trace.sector z)

theorem T_mem_fermion (z : SpaceSpinL2 w.D.S w.D.N) : w.D.T z ∈ FermionSpace w.D.S w.D.N :=
  SpinTrace.space_le_fermion _ _ (w.D.B.radialSelectedOperator_member w.D.gate
    w.D.gate.continuous.measurable w.D.gate_le w.hp w.gate_perm z)

theorem T_positive : w.D.T.IsPositive :=
  (w.D.B.radialSelectedOperator_data w.D.gate w.D.gate.continuous.measurable w.D.gate_le w.hp).2.1

theorem p_pos : 0 < w.D.p := by
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  exact pe ▸ w.mass_pos

open ExteriorMarginal in
/-- **The fields `b_range`, `dom`, `trialMarginal` and `postMarginal` of
`CalibratedProductChart w z` for the antisymmetrized region basis.** The inputs are block
coordinates of the fermion space (`BlockAPI`) and the separable form of
the actual trial `w.op` with the exterior-marginal identity for the actual postselected
operator `w.D.T` (`SeparableTrial`). The chart basis is `chartBasis ψ η c`, with
`ext = chartExt` and `b = chartB lam w.D.p`. -/
theorem exterior_chart_fields {ι : Type} [Fintype ι] [DecidableEq ι] {Hin Hout P : ι → Type}
    [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
    [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
    [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]
    (api : BlockAPI (FermionSpace w.D.S w.D.N) Hin Hout P) {Z : ι → Type} [∀ n, MeasurableSpace (Z n)]
    (st : SeparableTrial (FermionSpace w.D.S w.D.N) Hin Hout P api w.op w.D.T w.D.p Z)
    {κ : ι → Type} [∀ n, Countable (κ n)] (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n))
    {ρ : Type} (c : HilbertBasis ρ ℂ (FermionSpace w.D.S w.D.N)ᗮ) :
    haveI : CompleteSpace (FermionSpace w.D.S w.D.N) :=
      (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
    ∃ (ε : ι → Type) (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (lam : ∀ n, ε n → ℝ),
      (∀ x, chartB (ρ := ρ) lam w.D.p x ∈ Icc (0:ℝ) 1) ∧
      (∀ (F : Finset ((Σ n, κ n × ε n) ⊕ ρ)) (d : (Σ n, κ n × ε n) ⊕ ρ → ℂ),
        (inner ℂ (∑ k ∈ F, d k • api.chartBasis ψ η c k)
          (w.op (∑ k ∈ F, d k • api.chartBasis ψ η c k))).re ≤
          w.D.p * ∑ k ∈ F, chartB lam w.D.p (chartExt k) * ‖d k‖^2) ∧
      (∀ x, (∑' i, ∑' k : {k // chartExt k = x},
        ENNReal.ofReal (w.trial.q i * ‖inner ℂ (w.trial.e i) (api.chartBasis ψ η c k.1)‖^2)) =
          ENNReal.ofReal (chartB lam w.D.p x)) ∧
      (∀ x, (∑' k : {k // chartExt k = x}, ENNReal.ofReal
        (inner ℂ (api.chartBasis ψ η c k.1) (w.D.T (api.chartBasis ψ η c k.1))).re) =
          ENNReal.ofReal (chartB lam w.D.p x)) := by
  have : CompleteSpace (FermionSpace w.D.S w.D.N) :=
    (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  exact api.exterior_chart st w.p_pos w.op_positive w.op_mem_fermion w.T_positive w.T_mem_fermion
    w.trial.e w.trial.q (fun i => (w.trial.range i).1) w.trial.mass
    (fun i => by rw [w.trial_eigen, pe]) ψ c

end CalibratedWindow
end ThermalCrystals.PhysicalBoundary
