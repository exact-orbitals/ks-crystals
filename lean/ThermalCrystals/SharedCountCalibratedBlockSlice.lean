import ThermalCrystals.SharedCountCalibratedBlockTransport
import ThermalCrystals.SharedCountCalibratedInsideChart
import ThermalCrystals.SharedTraceForm

/-!
# Partial inner products over the exterior factor

For `G` in the `L²` of a product and `g` in the `L²` of the second factor, `slice g G` is
the partial inner product `u ↦ ∫ conj (g z) · G (u, z) dz`. It is square integrable, and
`⟪f ⊗ g, G⟫ = ⟪f, slice g G⟫` (`inner_prodLp_eq_inner_slice`). Summing over a Hilbert basis
of a closed subspace that contains the slice gives its squared norm
(`tsum_inner_prodLp_basis`): the partial trace over the first factor.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
namespace BlockTransport
open RegionBlocks ProductHilbertBasis

section Slice
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ₁ : Measure X} {μ₂ : Measure Y}
  [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- The partial inner product of `G` with `g` over the second factor. -/
def slice (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) (u : X) : ℂ :=
  ∫ z, conj (g z) * G (u, z) ∂μ₂

omit [SigmaFinite μ₁] in
theorem stronglyMeasurable_slice (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) :
    StronglyMeasurable (slice g G) := by
  have h : StronglyMeasurable (fun q : X × Y => conj (g q.2) * G q) :=
    (Complex.continuous_conj.comp_stronglyMeasurable
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)).mul (Lp.stronglyMeasurable G)
  exact h.integral_prod_right'

/-- Almost every fibre of a square-integrable function on a product is square integrable. -/
theorem fibre_memLp (G : Lp ℂ 2 (μ₁.prod μ₂)) :
    ∀ᵐ u ∂μ₁, MemLp (fun z => G (u, z)) 2 μ₂ := by
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  filter_upwards [sq.prod_right_ae] with u hu
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable G).comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 hu

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
/-- The slice at a square-integrable fibre is an inner product in the second factor. -/
theorem slice_eq_inner (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) {u : X}
    (hu : MemLp (fun z => G (u, z)) 2 μ₂) : slice g G u = inner ℂ g (hu.toLp _) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with z hz
  rw [RCLike.inner_apply', hz]

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
theorem norm_slice_sq_le (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) {u : X}
    (hu : MemLp (fun z => G (u, z)) 2 μ₂) :
    ‖slice g G u‖ ^ 2 ≤ ‖g‖ ^ 2 * ∫ z, ‖G (u, z)‖ ^ 2 ∂μ₂ := by
  have hn : ‖hu.toLp _‖ ^ 2 = ∫ z, ‖G (u, z)‖ ^ 2 ∂μ₂ := by
    rw [← integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz]
  rw [slice_eq_inner g G hu, ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem slice_memLp (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) : MemLp (slice g G) 2 μ₁ := by
  have hm := (stronglyMeasurable_slice g G).aestronglyMeasurable (μ := μ₁)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  refine (sq.integral_prod_left.const_mul (‖g‖ ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [fibre_memLp G] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_slice_sq_le g G hu

/-- `⟪f ⊗ g, G⟫ = ∫ conj f · slice g G`. -/
theorem inner_prodLp_slice (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) :
    inner ℂ (prodLp f g) G = ∫ u, conj (f u) * slice g G u ∂μ₁ := by
  have hint : Integrable (fun q : X × Y => conj (f q.1 * g q.2) * G q) (μ₁.prod μ₂) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (prodLp f g) G).congr ?_
    filter_upwards [prodLp_ae f g] with q hq
    rw [RCLike.inner_apply', hq]
  rw [L2.inner_def]
  calc ∫ q, inner ℂ (prodLp f g q) (G q) ∂μ₁.prod μ₂
      = ∫ q, conj (f q.1 * g q.2) * G q ∂μ₁.prod μ₂ := by
        apply integral_congr_ae
        filter_upwards [prodLp_ae f g] with q hq
        rw [RCLike.inner_apply', hq]
    _ = ∫ u, ∫ z, conj (f u * g z) * G (u, z) ∂μ₂ ∂μ₁ := integral_prod _ hint
    _ = ∫ u, conj (f u) * slice g G u ∂μ₁ := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        change ∫ z, conj (f u * g z) * G (u, z) ∂μ₂ = conj (f u) * ∫ z, conj (g z) * G (u, z) ∂μ₂
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [map_mul]
        ring

/-- `⟪f ⊗ g, G⟫ = ⟪f, slice g G⟫`. -/
theorem inner_prodLp_eq_inner_slice (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂)) :
    inner ℂ (prodLp f g) G = inner ℂ f ((slice_memLp g G).toLp _) := by
  rw [inner_prodLp_slice, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(slice_memLp g G).coeFn_toLp] with u hu
  rw [RCLike.inner_apply', hu]

/-- **Partial trace over a basis of the first factor.** If the slice lies in a subspace `K`,
then the overlaps of `G` with `ψ_k ⊗ g` over a Hilbert basis `ψ` of `K` sum to the squared
norm of the slice. -/
theorem tsum_inner_prodLp_basis {ι : Type*} (K : Submodule ℂ (Lp ℂ 2 μ₁))
    (ψ : HilbertBasis ι ℂ K) (g : Lp ℂ 2 μ₂) (G : Lp ℂ 2 (μ₁.prod μ₂))
    (hK : (slice_memLp g G).toLp _ ∈ K) :
    (∑' k, ENNReal.ofReal (‖inner ℂ (prodLp (ψ k : Lp ℂ 2 μ₁) g) G‖ ^ 2)) =
      ∫⁻ u, ENNReal.ofReal (‖slice g G u‖ ^ 2) ∂μ₁ := by
  have hp := Compression.hilbertBasis_parseval_ennreal ψ ⟨_, hK⟩
  have hk (k : ι) : inner ℂ (prodLp (ψ k : Lp ℂ 2 μ₁) g) G =
      inner ℂ (ψ k) (⟨_, hK⟩ : K) := inner_prodLp_eq_inner_slice _ g G
  simp_rw [hk, hp]
  change ENNReal.ofReal (‖(slice_memLp g G).toLp _‖ ^ 2) = _
  rw [TraceForm.ofReal_L2_norm_sq]
  apply lintegral_congr_ae
  filter_upwards [(slice_memLp g G).coeFn_toLp] with u hu
  rw [hu]

end Slice

/-! ### The slice of a block-antisymmetric function -/

section SliceAsym
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

local instance (J : Finset ι) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset ι) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- The slice of a block-antisymmetric function is antisymmetric in the inside labels. -/
theorem slice_mem_asymL2 (J : Finset ι) (g : Lp ℂ 2 (outMeasure ν O J))
    (G : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) (hG : G ∈ blockAsym ν O J) :
    (slice_memLp g G).toLp _ ∈ asymL2 (Ins J) (ν.restrict O) := by
  refine toLp_mem_asymL2_ae (ν.restrict O) (slice_memLp g G) fun σ => ?_
  have h := (mem_blockAsym ν J G).mp hG σ 1
  filter_upwards [Measure.ae_ae_of_ae_prod h] with u hu
  unfold slice
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  have hz' : G (u ∘ σ, z) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * G (u, z) := by simpa using hz
  rw [hz']
  ring

end SliceAsym

end BlockTransport
end ThermalCrystals.PhysicalBoundary
