import ThermalCrystals.RegionBlockBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.GroupTheory.Perm.Subgroup

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.RegionBlocks

section SumOrthogonal
variable {E ι ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Sum of Hilbert bases of a closed subspace and its orthogonal complement.** -/
def sumOrthogonalBasis (K : Submodule ℂ E) [CompleteSpace K]
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis ρ ℂ Kᗮ) : HilbertBasis (ι ⊕ ρ) ℂ E := by
  classical
  let v : ι ⊕ ρ → E := Sum.elim (fun i => (b i : E)) (fun j => (c j : E))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · change inner ℂ (K.subtypeₗᵢ (b i)) (K.subtypeₗᵢ (b i')) = _
      rw [K.subtypeₗᵢ.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
      simp
    · change inner ℂ (b i : E) (c j' : E) = _
      rw [Submodule.inner_right_of_mem_orthogonal (b i).2 (c j').2]
      simp
    · change inner ℂ (c j : E) (b i' : E) = _
      rw [Submodule.inner_left_of_mem_orthogonal (b i').2 (c j).2]
      simp
    · change inner ℂ (Kᗮ.subtypeₗᵢ (c j)) (Kᗮ.subtypeₗᵢ (c j')) = _
      rw [Kᗮ.subtypeₗᵢ.inner_map_map, orthonormal_iff_ite.mp c.orthonormal]
      simp
  apply HilbertBasis.mkOfOrthogonalEqBot hv
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hK : K.orthogonalProjectionOnto x = 0 := by
    apply b.repr.injective
    ext i
    calc
      b.repr (K.orthogonalProjectionOnto x) i = inner ℂ (b i) (K.orthogonalProjectionOnto x) :=
        b.repr_apply_apply _ _
      _ = inner ℂ (b i : E) x := K.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
      _ = 0 := hx _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      _ = b.repr 0 i := by simp
  have hKo : Kᗮ.orthogonalProjectionOnto x = 0 := by
    apply c.repr.injective
    ext j
    calc
      c.repr (Kᗮ.orthogonalProjectionOnto x) j = inner ℂ (c j) (Kᗮ.orthogonalProjectionOnto x) :=
        c.repr_apply_apply _ _
      _ = inner ℂ (c j : E) x := Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
      _ = 0 := hx _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      _ = c.repr 0 j := by simp
  have hdecomp := K.starProjection_add_starProjection_orthogonal x
  rw [Submodule.starProjection_apply, hK, Submodule.starProjection_apply, hKo] at hdecomp
  simpa using hdecomp.symm

theorem sumOrthogonalBasis_inl (K : Submodule ℂ E) [CompleteSpace K]
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis ρ ℂ Kᗮ) (i : ι) :
    sumOrthogonalBasis K b c (Sum.inl i) = (b i : E) := by
  unfold sumOrthogonalBasis
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (Sum.inl i)

theorem sumOrthogonalBasis_inr (K : Submodule ℂ E) [CompleteSpace K]
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis ρ ℂ Kᗮ) (j : ρ) :
    sumOrthogonalBasis K b c (Sum.inr j) = (c j : E) := by
  unfold sumOrthogonalBasis
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (Sum.inr j)

end SumOrthogonal

section Asym
variable (κ : Type*) [Fintype κ] [DecidableEq κ] {β : Type*} [MeasurableSpace β]
variable (μ : Measure β) [SigmaFinite μ]

private theorem perm_preserving (σ : Equiv.Perm κ) :
    MeasurePreserving (fun x : κ → β => x ∘ σ)
      (Measure.pi fun _ : κ => μ) (Measure.pi fun _ : κ => μ) :=
  measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

private abbrev permLp (σ : Equiv.Perm κ) :
    Lp ℂ 2 (Measure.pi fun _ : κ => μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : κ => μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (perm_preserving κ μ σ)

private theorem permLp_mul (σ τ : Equiv.Perm κ)
    (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    permLp κ μ (σ * τ) f = permLp κ μ σ (permLp κ μ τ f) :=
  Lp.compMeasurePreserving_comp_apply f (perm_preserving κ μ τ) (perm_preserving κ μ σ)

private theorem permLp_one (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) : permLp κ μ 1 f = f :=
  Lp.compMeasurePreserving_id_apply f

private def permUnitary (σ : Equiv.Perm κ) :
    Lp ℂ 2 (Measure.pi fun _ : κ => μ) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : κ => μ) :=
  LinearIsometryEquiv.ofSurjective (permLp κ μ σ) fun f =>
    ⟨permLp κ μ σ⁻¹ f, by rw [← permLp_mul, mul_inv_cancel, permLp_one]⟩

private theorem permUnitary_apply (σ : Equiv.Perm κ)
    (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) : permUnitary κ μ σ f = permLp κ μ σ f := rfl

private theorem permUnitary_symm (σ : Equiv.Perm κ)
    (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    (permUnitary κ μ σ).symm f = permLp κ μ σ⁻¹ f := by
  apply (permUnitary κ μ σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, permUnitary_apply, ← permLp_mul,
    mul_inv_cancel, permLp_one]

private theorem inner_permLp (σ : Equiv.Perm κ)
    (f g : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    inner ℂ (permLp κ μ σ f) g = inner ℂ f (permLp κ μ σ⁻¹ g) := by
  calc
    inner ℂ (permLp κ μ σ f) g = inner ℂ (permUnitary κ μ σ f) g := rfl
    _ = inner ℂ (permUnitary κ μ σ f)
          (permUnitary κ μ σ ((permUnitary κ μ σ).symm g)) := by rw [LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℂ f ((permUnitary κ μ σ).symm g) := (permUnitary κ μ σ).inner_map_map _ _
    _ = inner ℂ f (permLp κ μ σ⁻¹ g) := by rw [permUnitary_symm]

private theorem permLp_ae (σ : Equiv.Perm κ) (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    ⇑(permLp κ μ σ f) =ᵐ[Measure.pi fun _ : κ => μ] fun x => f (x ∘ σ) :=
  Lp.coeFn_compMeasurePreserving f (perm_preserving κ μ σ)

/-- Antisymmetric `L²` of `κ`-labelled configurations in `β`: the joint sign eigenspace
of all label permutations. -/
def asymL2 : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :=
  ⨅ σ : Equiv.Perm κ, LinearMap.ker
    ((permUnitary κ μ σ).toContinuousLinearEquiv.toContinuousLinearMap -
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • ContinuousLinearMap.id ℂ
        (Lp ℂ 2 (Measure.pi fun _ : κ => μ))).toLinearMap

private theorem mem_asymL2_eq (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    f ∈ asymL2 κ μ ↔ ∀ σ : Equiv.Perm κ,
      permLp κ μ σ f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  simp [asymL2, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero, permUnitary_apply]

theorem mem_asymL2 (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    f ∈ asymL2 κ μ ↔ ∀ σ : Equiv.Perm κ,
      (fun x => f (x ∘ σ)) =ᵐ[Measure.pi fun _ : κ => μ]
        fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * f x := by
  rw [mem_asymL2_eq]
  constructor
  · intro h σ
    have he : ⇑(permLp κ μ σ f) =ᵐ[Measure.pi fun _ : κ => μ]
        ⇑(((Equiv.Perm.sign σ : ℤ) : ℂ) • f) := by rw [h σ]
    filter_upwards [permLp_ae κ μ σ f, Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) f, he] with x hp hs he
    exact (hp.symm.trans he).trans hs
  · intro h σ
    apply Lp.ext
    filter_upwards [permLp_ae κ μ σ f, Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) f, h σ] with x hp hs he
    exact hp.trans (he.trans hs.symm)

theorem asymL2_isClosed : IsClosed (asymL2 κ μ : Set (Lp ℂ 2 (Measure.pi fun _ : κ => μ))) := by
  unfold asymL2
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

instance asymL2_completeSpace : CompleteSpace (asymL2 κ μ) :=
  (asymL2_isClosed κ μ).completeSpace_coe

end Asym

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

/-- Number of labels inside `O`. -/
def insideCount (O : Set α) (x : ι → α) : ℕ := by
  classical exact (Finset.univ.filter fun i => x i ∈ O).card

private def countSupport (O : Set α) (n : ℕ) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : ι => ν)) where
  carrier := {f | ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), insideCount O x ≠ n → f x = 0}
  zero_mem' := (Lp.coeFn_zero ..).mono fun _ h _ => h
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy hz
    intro h
    exact hz.trans (by simp [hx h, hy h])
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x hx hy
    intro h
    simp [hy, hx h]

/-- Antisymmetric functions supported on configurations with exactly `n` labels in `O`. -/
def countSector (O : Set α) (n : ℕ) : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :=
  asymL2 ι ν ⊓ countSupport ν O n

theorem mem_countSector (n : ℕ) (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :
    f ∈ countSector ν O n ↔ f ∈ asymL2 ι ν ∧
      ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), f x ≠ 0 → insideCount O x = n := by
  change (f ∈ asymL2 ι ν ∧ ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), insideCount O x ≠ n → f x = 0) ↔ _
  refine and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards with x
  constructor
  · intro h hf
    exact Classical.byContradiction fun hn => hf (h hn)
  · intro h hn
    by_contra hf
    exact hn (h hf)

local instance (J : Finset ι) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset ι) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

private theorem blockPerm_preserving (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J)) :
    MeasurePreserving (fun yz : (Ins J → α) × (Out J → α) => (yz.1 ∘ σ, yz.2 ∘ τ))
      ((insMeasure ν O J).prod (outMeasure ν O J))
      ((insMeasure ν O J).prod (outMeasure ν O J)) := by
  change MeasurePreserving (Prod.map (fun y : Ins J → α => y ∘ σ) (fun z : Out J → α => z ∘ τ)) _ _
  apply MeasurePreserving.prod
  · exact measurePreserving_arrowCongr' (fun _ => ν.restrict O) (fun _ => ν.restrict O)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  · exact measurePreserving_arrowCongr' (fun _ => ν.restrict Oᶜ) (fun _ => ν.restrict Oᶜ)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

private abbrev blockPermLp (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J)) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) →ₗᵢ[ℂ]
      Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (blockPerm_preserving ν J σ τ)

private theorem blockPermLp_ae (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J))
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    ⇑(blockPermLp ν J σ τ F) =ᵐ[(insMeasure ν O J).prod (outMeasure ν O J)]
      fun yz => F (yz.1 ∘ σ, yz.2 ∘ τ) :=
  Lp.coeFn_compMeasurePreserving F (blockPerm_preserving ν J σ τ)

/-- Functions on block `J` that are antisymmetric in the inside labels and, separately,
in the outside labels: the closed span of (antisymmetric inside) ⊗ (antisymmetric outside). -/
def blockAsym (O : Set α) (J : Finset ι) :
    Submodule ℂ (Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :=
  ⨅ σ : Equiv.Perm (Ins J), ⨅ τ : Equiv.Perm (Out J), LinearMap.ker
    ((blockPermLp ν J σ τ).toContinuousLinearMap -
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) •
        ContinuousLinearMap.id ℂ (Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))).toLinearMap

private theorem mem_blockAsym_eq (J : Finset ι)
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    F ∈ blockAsym ν O J ↔ ∀ (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J)),
      blockPermLp ν J σ τ F =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) • F := by
  simp [blockAsym, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem mem_blockAsym (J : Finset ι) (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    F ∈ blockAsym ν O J ↔ ∀ (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J)),
      (fun yz : (Ins J → α) × (Out J → α) => F (yz.1 ∘ σ, yz.2 ∘ τ))
        =ᵐ[(insMeasure ν O J).prod (outMeasure ν O J)]
        fun yz => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * F yz := by
  rw [mem_blockAsym_eq]
  constructor
  · intro h σ τ
    have he : ⇑(blockPermLp ν J σ τ F) =ᵐ[(insMeasure ν O J).prod (outMeasure ν O J)]
        ⇑(((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ))) • F) := by rw [h σ τ]
    filter_upwards [blockPermLp_ae ν J σ τ F,
      Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) F, he] with yz hp hs he
    exact (hp.symm.trans he).trans hs
  · intro h σ τ
    apply Lp.ext
    filter_upwards [blockPermLp_ae ν J σ τ F,
      Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) F,
      h σ τ] with yz hp hs he
    exact hp.trans (he.trans hs.symm)

theorem blockAsym_isClosed (J : Finset ι) :
    IsClosed (blockAsym ν O J : Set (Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))) := by
  unfold blockAsym
  rw [Submodule.coe_iInf]
  apply isClosed_iInter
  intro σ
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

instance blockAsym_completeSpace (J : Finset ι) : CompleteSpace (blockAsym ν O J) :=
  (blockAsym_isClosed ν J).completeSpace_coe

section Antisymmetrizer
variable (κ : Type*) [Fintype κ] [DecidableEq κ] {β : Type*} [MeasurableSpace β]
variable (μ : Measure β) [SigmaFinite μ]

private def antisymmetrizer :
    Lp ℂ 2 (Measure.pi fun _ : κ => μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : κ => μ) :=
  ((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹ •
    ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      (permLp κ μ σ).toContinuousLinearMap

private theorem antisymmetrizer_apply_of_mem
    {f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)} (hf : f ∈ asymL2 κ μ) :
    antisymmetrizer κ μ f = f := by
  have h := (mem_asymL2_eq κ μ f).mp hf
  have hterm (σ : Equiv.Perm κ) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp κ μ σ f = f := by
    rw [h σ, smul_smul]
    simp [← Int.cast_mul, Int.units_mul_self]
  simp only [antisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.card_univ,
    Fintype.card_perm]
  have hn : (Nat.factorial (Fintype.card κ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hn, one_smul]

private theorem antisymmetrizer_mem (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    antisymmetrizer κ μ f ∈ asymL2 κ μ := by
  apply (mem_asymL2_eq κ μ _).mpr
  intro τ
  simp only [antisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_smul, map_sum]
  rw [smul_comm (((Equiv.Perm.sign τ : ℤ) : ℂ)) (((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rw [← permLp_mul]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp κ μ (τ * σ) f =
    ((Equiv.Perm.sign τ : ℤ) : ℂ) • ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) •
      permLp κ μ (τ * σ) f
  rw [Equiv.Perm.sign_mul]
  push_cast
  simp only [smul_smul]
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
    norm_cast
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  rw [← hs]

private theorem inner_antisymmetrizer (f g : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    inner ℂ (antisymmetrizer κ μ f) g = inner ℂ f (antisymmetrizer κ μ g) := by
  simp only [antisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [map_natCast, map_intCast, map_inv₀, inner_permLp]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm κ))
  intro σ
  simp [mul_comm]

private theorem antisymmetrizer_ae (f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)) :
    ⇑(antisymmetrizer κ μ f) =ᵐ[Measure.pi fun _ : κ => μ] fun x =>
      ((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹ * ∑ σ : Equiv.Perm κ,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * f (x ∘ σ) := by
  simp only [antisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap]
  filter_upwards [Lp.coeFn_smul (((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹)
      (∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp κ μ σ f),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun σ : Equiv.Perm κ => ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp κ μ σ f),
    eventually_all.2 (fun σ : Equiv.Perm κ =>
      (Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) (permLp κ μ σ f)).trans
        ((permLp_ae κ μ σ f).mono fun x hx => by simp only [Pi.smul_apply]; rw [hx]))]
    with x hc hs hσ
  rw [hc]
  change ((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹ *
    (∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp κ μ σ f) x = _
  rw [hs]
  apply congrArg (((Fintype.card (Equiv.Perm κ) : ℂ))⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro σ _
  exact hσ σ

end Antisymmetrizer

section BlockInsert

private abbrev blockEquivA (J : Finset ι) :
    (ι → α) ≃ᵐ ((Ins J → α) × (Out J → α)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∈ J)

private lemma measurableSet_blockA (hO : MeasurableSet O) (J : Finset ι) :
    MeasurableSet (block O J) := by
  rw [RegionBlocks.block_eq_pi]
  exact MeasurableSet.univ_pi fun i => by
    by_cases hi : i ∈ J
    · simp only [if_pos hi]
      exact hO
    · simp only [if_neg hi]
      exact hO.compl

private lemma restrict_blockA (O : Set α) (J : Finset ι) :
    (Measure.pi fun _ : ι => ν).restrict (block O J) =
      Measure.pi (fun i => ν.restrict (if i ∈ J then O else Oᶜ)) := by
  rw [RegionBlocks.block_eq_pi, Measure.restrict_pi_pi]

private lemma blockMeasurePreservingA (O : Set α) (J : Finset ι) :
    MeasurePreserving (blockEquivA (α := α) J)
      ((Measure.pi fun _ : ι => ν).restrict (block O J))
      ((insMeasure ν O J).prod (outMeasure ν O J)) := by
  refine ⟨(blockEquivA (α := α) J).measurable, ?_⟩
  rw [restrict_blockA]
  change Measure.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∈ J))
    (Measure.pi fun i => ν.restrict (if i ∈ J then O else Oᶜ)) = _
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun i => ν.restrict (if i ∈ J then O else Oᶜ)) (· ∈ J)
  have hIns : (Measure.pi fun i : Ins J => ν.restrict (if (i : ι) ∈ J then O else Oᶜ)) =
      insMeasure ν O J := by
    apply congrArg Measure.pi
    funext i
    simp only [i.property, ↓reduceIte]
  have hOut : (Measure.pi fun i : Out J => ν.restrict (if (i : ι) ∈ J then O else Oᶜ)) =
      outMeasure ν O J := by
    apply congrArg Measure.pi
    funext i
    simp only [i.property, ↓reduceIte]
  rw [h.map_eq, hIns, hOut]

private def indicatorLpA {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Set X) (hs : MeasurableSet s) : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let mem (f : Lp ℂ 2 (μ.restrict s)) : MemLp (s.indicator f) 2 μ :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)
  refine
    { toLinearMap :=
        { toFun := fun f => (mem f).toLp (s.indicator f)
          map_add' := ?_
          map_smul' := ?_ }
      norm_map' := ?_ }
  · intro f g
    have hi : s.indicator (f + g) =ᵐ[μ] s.indicator f + s.indicator g := by
      have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)
      apply h.trans
      filter_upwards with x
      by_cases hx : x ∈ s <;> simp [hx]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mem (f + g)),
      Lp.coeFn_add ((mem f).toLp (s.indicator f)) ((mem g).toLp (s.indicator g)), hi,
      MemLp.coeFn_toLp (mem f), MemLp.coeFn_toLp (mem g)] with x h₀ h₁ h₂ h₃ h₄
    rw [h₀, h₁, h₂]
    simp only [Pi.add_apply]
    rw [h₃, h₄]
  · intro c f
    have hi : s.indicator (c • f) =ᵐ[μ] c • s.indicator f := by
      have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)
      apply h.trans
      filter_upwards with x
      by_cases hx : x ∈ s <;> simp [hx]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mem (c • f)),
      Lp.coeFn_smul c ((mem f).toLp (s.indicator f)), hi,
      MemLp.coeFn_toLp (mem f)] with x h₀ h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₀, h₁, h₂]
    simp only [Pi.smul_apply]
    rw [h₃]
  · intro f
    change ‖(mem f).toLp (s.indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      ← Lp.norm_def]

private lemma indicatorLpA_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Set X) (hs : MeasurableSet s) (f : Lp ℂ 2 (μ.restrict s)) :
    ⇑(indicatorLpA s hs f) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f))

private def blockInsertA (hO : MeasurableSet O) (J : Finset ι) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : ι => ν) :=
  (indicatorLpA (block O J) (measurableSet_blockA hO J)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (blockEquivA J) (blockMeasurePreservingA ν O J))

private lemma blockInsertA_ae (hO : MeasurableSet O) (J : Finset ι)
    (g : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    ⇑(blockInsertA ν hO J g) =ᵐ[Measure.pi fun _ : ι => ν]
      (block O J).indicator (fun x => g (blockEquivA J x)) := by
  apply (indicatorLpA_ae (block O J) (measurableSet_blockA hO J) _).trans
  rw [← ae_eq_restrict_iff_indicator_ae_eq (measurableSet_blockA hO J)]
  exact Lp.coeFn_compMeasurePreserving g (blockMeasurePreservingA ν O J)

private lemma mem_block_symm_aeA (hO : MeasurableSet O) (J : Finset ι) :
    ∀ᵐ yz ∂(insMeasure ν O J).prod (outMeasure ν O J),
      (blockEquivA J).symm yz ∈ block O J := by
  have hi (i : Ins J) : ∀ᵐ yz ∂(insMeasure ν O J).prod (outMeasure ν O J), yz.1 i ∈ O :=
    Measure.quasiMeasurePreserving_fst.ae
      ((Measure.quasiMeasurePreserving_eval (fun _ : Ins J => ν.restrict O) i).ae
        (ae_restrict_mem hO))
  have ho (i : Out J) : ∀ᵐ yz ∂(insMeasure ν O J).prod (outMeasure ν O J), yz.2 i ∈ Oᶜ :=
    Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (fun _ : Out J => ν.restrict Oᶜ) i).ae
        (ae_restrict_mem hO.compl))
  filter_upwards [eventually_all.2 hi, eventually_all.2 ho] with yz hy hz
  intro i
  by_cases h : i ∈ J
  · have hmem := hy ⟨i, h⟩
    simp [blockEquivA, h, hmem]
  · have hmem := hz ⟨i, h⟩
    simp [blockEquivA, h]
    exact hmem

private lemma inner_blockInsertA (hO : MeasurableSet O) (J : Finset ι)
    (g : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))
    (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :
    inner ℂ (blockInsertA ν hO J g) f = inner ℂ g (blockRestrict ν hO J f) := by
  let e := blockEquivA (α := α) J
  let hmp := blockMeasurePreservingA ν O J
  rw [L2.inner_def, L2.inner_def]
  calc
    (∫ x, inner ℂ (blockInsertA ν hO J g x) (f x) ∂(Measure.pi fun _ : ι => ν)) =
        ∫ x in block O J, inner ℂ (blockInsertA ν hO J g x) (f x)
          ∂(Measure.pi fun _ : ι => ν) := by
      rw [← integral_indicator (measurableSet_blockA hO J)]
      apply integral_congr_ae
      filter_upwards [blockInsertA_ae ν hO J g] with x hx
      by_cases hxb : x ∈ block O J <;> simp [hxb, hx]
    _ = ∫ x in block O J, inner ℂ (g (e x)) (blockRestrict ν hO J f (e x))
          ∂(Measure.pi fun _ : ι => ν) := by
      apply integral_congr_ae
      have hb := hmp.quasiMeasurePreserving.ae_eq_comp (blockRestrict_ae ν hO J f)
      filter_upwards [ae_restrict_of_ae (blockInsertA_ae ν hO J g), hb,
        ae_restrict_mem (measurableSet_blockA hO J)] with x hi hbr hx
      rw [hi, Set.indicator_of_mem hx]
      change inner ℂ (g (e x)) (f x) = inner ℂ (g (e x)) (blockRestrict ν hO J f (e x))
      simp only [Function.comp_apply] at hbr
      rw [hbr]
      have he : (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => α)).symm ((blockEquivA J) x) = x := by
        exact (blockEquivA J).symm_apply_apply x
      rw [he]
    _ = ∫ yz, inner ℂ (g yz) (blockRestrict ν hO J f yz)
          ∂(insMeasure ν O J).prod (outMeasure ν O J) :=
      hmp.integral_comp' (fun yz => inner ℂ (g yz) (blockRestrict ν hO J f yz))

end BlockInsert

/-- Put a function of (inside, outside) coordinates on block `J` (zero elsewhere) and
antisymmetrize over all label permutations. -/
def blockAntisymmetrize (hO : MeasurableSet O) (J : Finset ι) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : ι => ν) :=
  (antisymmetrizer ι ν).comp (blockInsertA ν hO J).toContinuousLinearMap

theorem blockAntisymmetrize_ae (hO : MeasurableSet O) (J : Finset ι)
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    ⇑(blockAntisymmetrize ν hO J F) =ᵐ[Measure.pi fun _ : ι => ν] fun x =>
      ((Fintype.card (Equiv.Perm ι) : ℂ))⁻¹ * ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (block O J).indicator
            (fun y => F (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => α) y)) (x ∘ σ) := by
  exact (antisymmetrizer_ae ι ν (blockInsertA ν hO J F)).trans
    (eventually_all.2 (fun σ : Equiv.Perm ι =>
      (perm_preserving ι ν σ).quasiMeasurePreserving.ae_eq_comp
        (blockInsertA_ae ν hO J F)) |>.mono fun x hx => by
      simp only [Function.comp_apply] at hx
      simp only
      apply congrArg (((Fintype.card (Equiv.Perm ι) : ℂ))⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro σ _
      rw [hx σ]
      rfl)

private lemma insideCount_comp (O : Set α) (x : ι → α) (σ : Equiv.Perm ι) :
    insideCount O (x ∘ σ) = insideCount O x := by
  classical
  unfold insideCount
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ⁻¹ j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

private lemma card_insideCount_eq (O : Set α) {J : Finset ι} {x : ι → α} (hx : x ∈ block O J) :
    insideCount O x = J.card := by
  classical
  unfold insideCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx i

/-- The antisymmetrization lands in the antisymmetric sector with `|J|` labels in `O`. -/
theorem blockAntisymmetrize_mem (hO : MeasurableSet O) (J : Finset ι)
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    blockAntisymmetrize ν hO J F ∈ countSector ν O J.card := by
  apply (mem_countSector ν _ _).mpr
  refine ⟨antisymmetrizer_mem ι ν _, ?_⟩
  filter_upwards [blockAntisymmetrize_ae ν hO J F] with x hx hne
  rw [hx] at hne
  have hex : ∃ σ : Equiv.Perm ι, x ∘ σ ∈ block O J := by
    by_contra h
    push_neg at h
    apply hne
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro σ _
    rw [Set.indicator_of_notMem (h σ), mul_zero]
  obtain ⟨σ, hσ⟩ := hex
  rw [← card_insideCount_eq O hσ, insideCount_comp]

/-- Adjointness against antisymmetric vectors. -/
theorem inner_blockAntisymmetrize (hO : MeasurableSet O) (J : Finset ι)
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν) :
    inner ℂ (blockAntisymmetrize ν hO J F) f = inner ℂ F (blockRestrict ν hO J f) := by
  change inner ℂ (antisymmetrizer ι ν (blockInsertA ν hO J F)) f = _
  rw [inner_antisymmetrizer, antisymmetrizer_apply_of_mem ι ν hf]
  exact inner_blockInsertA ν hO J F f

private def blockStabilizer (J : Finset ι) : Set (Equiv.Perm ι) :=
  {π | ∀ i, i ∈ J ↔ π i ∈ J}

private noncomputable instance blockStabilizerFintype (J : Finset ι) :
    Fintype (blockStabilizer J) := Fintype.ofFinite _

private def blockStabilizerEquiv (J : Finset ι) :
    (Equiv.Perm (Ins J) × Equiv.Perm (Out J)) ≃ blockStabilizer J where
  toFun q := ⟨q.1.subtypeCongr q.2, by
    intro i
    by_cases hi : i ∈ J
    · simp [Equiv.Perm.subtypeCongr.apply, hi]
    · simp only [Equiv.Perm.subtypeCongr.right_apply _ _ hi, hi, false_iff]
      exact (q.2 ⟨i, hi⟩).property⟩
  invFun π := ⟨π.1.subtypeEquiv π.2,
    π.1.subtypeEquiv (fun i => not_congr (π.2 i))⟩
  left_inv q := by
    apply Prod.ext <;> apply Equiv.ext <;> intro i <;> apply Subtype.ext <;>
      simp [Equiv.subtypeEquiv, Equiv.Perm.subtypeCongr.apply, i.property]
  right_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ J <;>
      simp [Equiv.Perm.subtypeCongr.apply, hi, Equiv.subtypeEquiv]

private lemma card_blockStabilizer (J : Finset ι) :
    Fintype.card (blockStabilizer J) = J.card.factorial * (Fintype.card ι - J.card).factorial := by
  classical
  rw [← Fintype.card_congr (blockStabilizerEquiv J)]
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
  have hi : Fintype.card (Ins J) = J.card := by simp [Fintype.card_subtype]
  have ho : Fintype.card (Out J) = Fintype.card ι - J.card := by
    change Fintype.card {x : ι // ¬x ∈ J} = _
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_subtype]
  rw [hi, ho]

private lemma join_perm_subtypeCongr (J : Finset ι) (σ : Equiv.Perm (Ins J))
    (τ : Equiv.Perm (Out J)) (yz : (Ins J → α) × (Out J → α)) :
    (blockEquivA J).symm (yz.1 ∘ σ, yz.2 ∘ τ) =
      (blockEquivA J).symm yz ∘ σ.subtypeCongr τ := by
  funext i
  by_cases hi : i ∈ J
  · simp [blockEquivA, Equiv.Perm.subtypeCongr.apply, hi]
  · simp [blockEquivA, Equiv.Perm.subtypeCongr.apply, hi, (τ ⟨i, hi⟩).property]

theorem blockRestrict_mem_blockAsym (hO : MeasurableSet O) (J : Finset ι)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν) :
    blockRestrict ν hO J f ∈ blockAsym ν O J := by
  apply (mem_blockAsym ν J _).mpr
  intro σ τ
  let π := σ.subtypeCongr τ
  have hcomp := (blockPerm_preserving ν J σ τ).quasiMeasurePreserving.ae_eq_comp
    (blockRestrict_ae ν hO J f)
  have hperm := (blockMeasurePreservingA ν O J).symm.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae ((mem_asymL2 ι ν f).mp hf π))
  filter_upwards [hcomp, blockRestrict_ae ν hO J f, hperm] with yz h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₃
  rw [h₁, h₂]
  change f ((blockEquivA J).symm (yz.1 ∘ σ, yz.2 ∘ τ)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      f ((blockEquivA J).symm yz)
  rw [join_perm_subtypeCongr, h₃, Equiv.Perm.sign_subtypeCongr]
  push_cast
  ring

/-- **Inverse formula, one way.** -/
theorem blockRestrict_blockAntisymmetrize (hO : MeasurableSet O) (J : Finset ι)
    {F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))} (hF : F ∈ blockAsym ν O J) :
    blockRestrict ν hO J (blockAntisymmetrize ν hO J F) =
      (((Fintype.card ι).choose J.card : ℂ))⁻¹ • F := by
  classical
  apply Lp.ext
  let e := blockEquivA (α := α) J
  let hmp := blockMeasurePreservingA ν O J
  have hba := hmp.symm.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae (blockAntisymmetrize_ae ν hO J F))
  have hF' := eventually_all.2 (fun σ : Equiv.Perm (Ins J) => eventually_all.2
    (fun τ : Equiv.Perm (Out J) => (mem_blockAsym ν J F).mp hF σ τ))
  filter_upwards [blockRestrict_ae ν hO J (blockAntisymmetrize ν hO J F), hba,
    mem_block_symm_aeA ν hO J, hF', Lp.coeFn_smul
      (((Fintype.card ι).choose J.card : ℂ))⁻¹ F] with yz hbr ha hx hFall hs
  simp only [Function.comp_apply] at ha
  rw [hbr]
  change blockAntisymmetrize ν hO J F (e.symm yz) = _
  rw [ha, hs]
  let x := e.symm yz
  let term : Equiv.Perm ι → ℂ := fun π => ((Equiv.Perm.sign π : ℤ) : ℂ) *
    (block O J).indicator (fun y => F (e y)) (x ∘ π)
  change ((Fintype.card (Equiv.Perm ι) : ℂ))⁻¹ * ∑ π, term π = _
  have hstab_of_mem {π : Equiv.Perm ι} (hπ : x ∘ π ∈ block O J) : π ∈ blockStabilizer J := by
    intro i
    exact ((hx (π i)).symm.trans (hπ i)).symm
  have hmem_of_stab {π : Equiv.Perm ι} (hπ : π ∈ blockStabilizer J) : x ∘ π ∈ block O J := by
    intro i
    exact (hx (π i)).trans (hπ i).symm
  have hzero {π : Equiv.Perm ι} (hπ : π ∉ blockStabilizer J) : term π = 0 := by
    change ((Equiv.Perm.sign π : ℤ) : ℂ) *
      (block O J).indicator (fun y => F (e y)) (x ∘ π) = 0
    rw [Set.indicator_of_notMem]
    · simp
    · intro hm
      exact hπ (hstab_of_mem hm)
  let S : Finset (Equiv.Perm ι) := Finset.univ.filter (fun π => π ∈ blockStabilizer J)
  have hsub : ∑ π ∈ S, term π = ∑ π, term π := by
    apply Finset.sum_subset (by simp [S])
    intro π _ hπ
    apply hzero
    simpa [S] using hπ
  have hfull : ∑ π, term π = ∑ π : blockStabilizer J, term π := by
    rw [← hsub]
    exact S.sum_subtype (fun π => by simp [S]) term
  rw [hfull]
  rw [← Fintype.sum_equiv (blockStabilizerEquiv J)
    (fun q => term (blockStabilizerEquiv J q)) (fun π : blockStabilizer J => term π)
    (fun _ => rfl)]
  have hterm (q : Equiv.Perm (Ins J) × Equiv.Perm (Out J)) :
      term (blockStabilizerEquiv J q) = F yz := by
    let σ := q.1
    let τ := q.2
    let π := σ.subtypeCongr τ
    have hπ : blockStabilizerEquiv J q = ⟨π, (blockStabilizerEquiv J q).2⟩ := rfl
    have hm : x ∘ π ∈ block O J := hmem_of_stab (blockStabilizerEquiv J q).2
    rw [hπ]
    change ((Equiv.Perm.sign π : ℤ) : ℂ) *
      (block O J).indicator (fun y => F (e y)) (x ∘ π) = F yz
    rw [Set.indicator_of_mem hm]
    have he : e (x ∘ π) = (yz.1 ∘ σ, yz.2 ∘ τ) := by
      rw [← join_perm_subtypeCongr J σ τ yz]
      exact e.apply_symm_apply _
    change ((Equiv.Perm.sign π : ℤ) : ℂ) * F (e (x ∘ π)) = F yz
    rw [he, hFall σ τ, Equiv.Perm.sign_subtypeCongr]
    push_cast
    have hsσ : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      simp [← Int.cast_mul]
    have hsτ : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
      simp [← Int.cast_mul]
    calc
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) * F yz) =
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) * F yz := by ring
      _ = F yz := by rw [hsσ, hsτ, one_mul, one_mul]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (blockStabilizerEquiv J)
    (fun _ : Equiv.Perm (Ins J) × Equiv.Perm (Out J) => F yz)
    (fun _ : blockStabilizer J => F yz) (fun _ => rfl)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  have hle : J.card ≤ Fintype.card ι := by
    simpa using Finset.card_le_univ J
  have hfact : (Fintype.card (Equiv.Perm ι) : ℂ) =
      ((Fintype.card ι).choose J.card : ℂ) * (J.card.factorial : ℂ) *
        ((Fintype.card ι - J.card).factorial : ℂ) := by
    rw [Fintype.card_perm]
    norm_cast
    exact (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hC : ((Fintype.card ι).choose J.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hn₁ : (J.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn₂ : ((Fintype.card ι - J.card).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hscalar : ((Fintype.card (Equiv.Perm ι) : ℂ))⁻¹ *
      (Fintype.card (blockStabilizer J) : ℂ) = ((Fintype.card ι).choose J.card : ℂ)⁻¹ := by
    rw [card_blockStabilizer, hfact]
    push_cast
    field_simp [hC, hn₁, hn₂]
    <;> ring
  rw [hscalar]

private lemma eq_zero_of_mem_countSector_of_blockRestrict_eq_zero
    (hO : MeasurableSet O) (J : Finset ι) {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)}
    (hf : f ∈ countSector ν O J.card) (hR : blockRestrict ν hO J f = 0) : f = 0 := by
  classical
  have hf' := (mem_countSector ν J.card f).mp hf
  have hbase : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), x ∈ block O J → f x = 0 := by
    rw [← ae_restrict_iff' (measurableSet_blockA hO J)]
    have h := blockRestrict_ae ν hO J f
    rw [hR] at h
    have hp : (fun yz => f ((blockEquivA J).symm yz)) =ᵐ[
        (insMeasure ν O J).prod (outMeasure ν O J)] 0 := by
      filter_upwards [h, Lp.coeFn_zero (α := (Ins J → α) × (Out J → α))
        (μ := (insMeasure ν O J).prod (outMeasure ν O J)) (E := ℂ) (p := 2)] with yz h₁ h₂
      exact h₁.symm.trans h₂
    have hc := (blockMeasurePreservingA ν O J).quasiMeasurePreserving.ae_eq_comp hp
    filter_upwards [hc] with x hx
    simp only [Function.comp_apply] at hx
    change f ((blockEquivA J).symm ((blockEquivA J) x)) = 0 at hx
    rw [(blockEquivA J).symm_apply_apply] at hx
    exact hx
  have hblocks : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ K : Finset ι,
      K.card = J.card → x ∈ block O K → f x = 0 := by
    apply eventually_all.2
    intro K
    by_cases hcard : K.card = J.card
    · let e₀ : Ins J ≃ Ins K := Finset.equivOfCardEq hcard.symm
      let π : Equiv.Perm ι := e₀.extendSubtype
      have hπ (i : ι) : π i ∈ K ↔ i ∈ J := by
        by_cases hi : i ∈ J
        · exact iff_of_true (Equiv.extendSubtype_mem e₀ i hi) hi
        · exact iff_of_false (Equiv.extendSubtype_not_mem e₀ i hi) hi
      have hc := (perm_preserving ι ν π).quasiMeasurePreserving.ae hbase
      filter_upwards [hc, (mem_asymL2 ι ν f).mp hf'.1 π] with x hcx hpx
      intro _ hxK
      have hxJ : x ∘ π ∈ block O J := by
        intro i
        exact (hxK (π i)).trans (hπ i)
      have hz := hcx hxJ
      change f (x ∘ π) = 0 at hz
      rw [hpx] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by
        norm_cast
        exact Units.ne_zero _)
    · filter_upwards with x
      intro h
      exact (hcard h).elim
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hf'.2, hblocks] with x hs hb
  by_contra hne
  have hn := hs hne
  let K : Finset ι := Finset.univ.filter fun i => x i ∈ O
  have hxK : x ∈ block O K := by
    intro i
    simp [K]
  have hK : K.card = J.card := by
    change insideCount O x = J.card
    exact hn
  exact hne (hb K hK hxK)

/-- **Inverse formula, the other way.** -/
theorem blockAntisymmetrize_blockRestrict (hO : MeasurableSet O) (J : Finset ι)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ countSector ν O J.card) :
    blockAntisymmetrize ν hO J (blockRestrict ν hO J f) =
      (((Fintype.card ι).choose J.card : ℂ))⁻¹ • f := by
  have hRf : blockRestrict ν hO J f ∈ blockAsym ν O J :=
    blockRestrict_mem_blockAsym ν hO J ((mem_countSector ν J.card f).mp hf).1
  let d := blockAntisymmetrize ν hO J (blockRestrict ν hO J f) -
    (((Fintype.card ι).choose J.card : ℂ))⁻¹ • f
  have hd : d ∈ countSector ν O J.card := by
    exact (countSector ν O J.card).sub_mem (blockAntisymmetrize_mem ν hO J _)
      ((countSector ν O J.card).smul_mem _ hf)
  have hRd : blockRestrict ν hO J d = 0 := by
    change blockRestrict ν hO J (blockAntisymmetrize ν hO J (blockRestrict ν hO J f) -
      (((Fintype.card ι).choose J.card : ℂ))⁻¹ • f) = 0
    rw [map_sub, blockRestrict_blockAntisymmetrize ν hO J hRf, map_smul, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mem_countSector_of_blockRestrict_eq_zero ν hO J hd hRd)

private lemma norm_blockRestrict_countSector (hO : MeasurableSet O) (J : Finset ι)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ countSector ν O J.card) :
    ((Fintype.card ι).choose J.card : ℝ) * ‖blockRestrict ν hO J f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hi := inner_blockAntisymmetrize ν hO J (blockRestrict ν hO J f)
    ((mem_countSector ν J.card f).mp hf).1
  rw [blockAntisymmetrize_blockRestrict ν hO J hf] at hi
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hC : ((Fintype.card ι).choose J.card : ℂ) ≠ 0 := by
    have hle : J.card ≤ Fintype.card ι := by simpa using Finset.card_le_univ J
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hi' : (‖blockRestrict ν hO J f‖ : ℂ) ^ 2 =
      (((Fintype.card ι).choose J.card : ℂ))⁻¹ * (‖f‖ : ℂ) ^ 2 := by
    calc
      (‖blockRestrict ν hO J f‖ : ℂ) ^ 2 =
          (starRingEnd ℂ) (((Fintype.card ι).choose J.card : ℂ))⁻¹ * (‖f‖ : ℂ) ^ 2 := hi.symm
      _ = _ := by simp [map_natCast, map_inv₀]
  have hcomplex : ((Fintype.card ι).choose J.card : ℂ) * (‖blockRestrict ν hO J f‖ : ℂ) ^ 2 =
      (‖f‖ : ℂ) ^ 2 := by
    calc
      ((Fintype.card ι).choose J.card : ℂ) * (‖blockRestrict ν hO J f‖ : ℂ) ^ 2 =
          ((Fintype.card ι).choose J.card : ℂ) *
            ((((Fintype.card ι).choose J.card : ℂ))⁻¹ * (‖f‖ : ℂ) ^ 2) := by
        rw [hi']
      _ = (‖f‖ : ℂ) ^ 2 := by field_simp
  exact_mod_cast hcomplex

private def countMap (hO : MeasurableSet O) (J : Finset ι) :
    countSector (ι := ι) ν O J.card →ₗᵢ[ℂ] blockAsym ν O J := by
  let C : ℝ := (Fintype.card ι).choose J.card
  let toFun : countSector (ι := ι) ν O J.card → blockAsym ν O J := fun f =>
    ⟨(Real.sqrt C : ℂ) • blockRestrict ν hO J (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)),
      (blockAsym ν O J).smul_mem _ (blockRestrict_mem_blockAsym ν hO J
        ((mem_countSector ν J.card (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))).mp f.2).1)⟩
  refine
    { toLinearMap :=
        { toFun := toFun
          map_add' := fun f g => by
            apply Subtype.ext
            simp [toFun, map_add, smul_add]
          map_smul' := fun c f => by
            apply Subtype.ext
            simp [toFun]
            module }
      norm_map' := ?_ }
  intro f
  change ‖(Real.sqrt C : ℂ) • blockRestrict ν hO J (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))‖ =
    ‖(f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs := norm_blockRestrict_countSector ν hO J f.2
  have hsquare : (Real.sqrt C * ‖blockRestrict ν hO J (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))‖) ^ 2 =
      ‖(f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hs
  exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg C)
    (norm_nonneg (blockRestrict ν hO J (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)))))
    (norm_nonneg (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)))).mp hsquare

private lemma countMap_apply (hO : MeasurableSet O) (J : Finset ι)
    (f : countSector (ι := ι) ν O J.card) :
    (countMap ν hO J f : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) =
      (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
        blockRestrict ν hO J (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) := rfl

private lemma sqrt_choose_mul_inverse (J : Finset ι) :
    ((Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) *
      (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ)) *
        (((Fintype.card ι).choose J.card : ℂ))⁻¹ = 1 := by
  have hle : J.card ≤ Fintype.card ι := by simpa using Finset.card_le_univ J
  have hC : ((Fintype.card ι).choose J.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hs : (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) *
      (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) =
        ((Fintype.card ι).choose J.card : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  calc
    _ = (((Fintype.card ι).choose J.card : ℂ)) *
        (((Fintype.card ι).choose J.card : ℂ))⁻¹ := by rw [hs]
    _ = 1 := mul_inv_cancel₀ hC

/-- **The block unitary** `U_J f = √C(N,|J|) · blockRestrict_J f` from the antisymmetric
`|J|`-inside sector onto the block-antisymmetric space of `J`. -/
def countUnitary (hO : MeasurableSet O) (J : Finset ι) :
    countSector (ι := ι) ν O J.card ≃ₗᵢ[ℂ] blockAsym ν O J := by
  apply LinearIsometryEquiv.ofSurjective (countMap ν hO J)
  intro F
  let f : countSector (ι := ι) ν O J.card :=
    ⟨(Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
      blockAntisymmetrize ν hO J (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))),
      (countSector ν O J.card).smul_mem _ (blockAntisymmetrize_mem ν hO J _)⟩
  refine ⟨f, ?_⟩
  apply Subtype.ext
  rw [countMap_apply]
  change (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) • blockRestrict ν hO J
    ((Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
      blockAntisymmetrize ν hO J (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))) = F
  rw [map_smul, blockRestrict_blockAntisymmetrize ν hO J F.2, smul_smul, smul_smul,
    sqrt_choose_mul_inverse, one_smul]

theorem countUnitary_symm_apply (hO : MeasurableSet O) (J : Finset ι) (F : blockAsym ν O J) :
    ((countUnitary ν hO J).symm F : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) =
      (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
        blockAntisymmetrize ν hO J (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) := by
  let f : countSector (ι := ι) ν O J.card :=
    ⟨(Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
      blockAntisymmetrize ν hO J (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))),
      (countSector ν O J.card).smul_mem _ (blockAntisymmetrize_mem ν hO J _)⟩
  have heq : (countUnitary ν hO J).symm F = f := by
    apply (countUnitary ν hO J).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Subtype.ext
    change F = (countMap ν hO J f : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)))
    rw [countMap_apply]
    change F = (Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) • blockRestrict ν hO J
      ((Real.sqrt ((Fintype.card ι).choose J.card) : ℂ) •
        blockAntisymmetrize ν hO J (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))))
    symm
    rw [map_smul, blockRestrict_blockAntisymmetrize ν hO J F.2, smul_smul, smul_smul,
      sqrt_choose_mul_inverse, one_smul]
  exact congrArg Subtype.val heq

private lemma inner_prodLpA {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} [SigmaFinite μ] [SigmaFinite ρ]
    (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ρ) :
    inner ℂ (ProductHilbertBasis.prodLp f g) (ProductHilbertBasis.prodLp f' g') =
      inner ℂ f f' * inner ℂ g g' := by
  rw [L2.inner_def]
  calc
    (∫ z, inner ℂ (ProductHilbertBasis.prodLp f g z)
        (ProductHilbertBasis.prodLp f' g' z) ∂μ.prod ρ) =
        ∫ z, inner ℂ (f z.1) (f' z.1) * inner ℂ (g z.2) (g' z.2) ∂μ.prod ρ := by
      apply integral_congr_ae
      filter_upwards [ProductHilbertBasis.prodLp_ae f g,
        ProductHilbertBasis.prodLp_ae f' g'] with z h₁ h₂
      rw [h₁, h₂]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = (∫ x, inner ℂ (f x) (f' x) ∂μ) * ∫ y, inner ℂ (g y) (g' y) ∂ρ :=
      integral_prod_mul (μ := μ) (ν := ρ)
        (fun x => inner ℂ (f x) (f' x)) (fun y => inner ℂ (g y) (g' y))
    _ = _ := by rw [← L2.inner_def, ← L2.inner_def]

private lemma prodLp_mem_blockAsym (J : Finset ι)
    {f : Lp ℂ 2 (insMeasure ν O J)} {g : Lp ℂ 2 (outMeasure ν O J)}
    (hf : f ∈ asymL2 (Ins J) (ν.restrict O)) (hg : g ∈ asymL2 (Out J) (ν.restrict Oᶜ)) :
    ProductHilbertBasis.prodLp f g ∈ blockAsym ν O J := by
  apply (mem_blockAsym ν J _).mpr
  intro σ τ
  have hp := (blockPerm_preserving ν J σ τ).quasiMeasurePreserving.ae_eq_comp
    (ProductHilbertBasis.prodLp_ae f g)
  have hi : (fun yz : (Ins J → α) × (Out J → α) => f (yz.1 ∘ σ)) =ᵐ[
      (insMeasure ν O J).prod (outMeasure ν O J)]
      fun yz => ((Equiv.Perm.sign σ : ℤ) : ℂ) * f yz.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((mem_asymL2 _ _ f).mp hf σ)
  have ho : (fun yz : (Ins J → α) × (Out J → α) => g (yz.2 ∘ τ)) =ᵐ[
      (insMeasure ν O J).prod (outMeasure ν O J)]
      fun yz => ((Equiv.Perm.sign τ : ℤ) : ℂ) * g yz.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((mem_asymL2 _ _ g).mp hg τ)
  filter_upwards [hp, ProductHilbertBasis.prodLp_ae f g, hi, ho] with yz h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

private theorem blockPermLp_comp (J : Finset ι) (σ σ' : Equiv.Perm (Ins J))
    (τ τ' : Equiv.Perm (Out J)) (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    blockPermLp ν J (σ * σ') (τ * τ') F = blockPermLp ν J σ τ (blockPermLp ν J σ' τ' F) :=
  Lp.compMeasurePreserving_comp_apply F (blockPerm_preserving ν J σ' τ')
    (blockPerm_preserving ν J σ τ)

private theorem blockPermLp_one (J : Finset ι)
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    blockPermLp ν J 1 1 F = F := Lp.compMeasurePreserving_id_apply F

private def blockPermUnitary (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J)) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) :=
  LinearIsometryEquiv.ofSurjective (blockPermLp ν J σ τ) fun F =>
    ⟨blockPermLp ν J σ⁻¹ τ⁻¹ F, by rw [← blockPermLp_comp, mul_inv_cancel, mul_inv_cancel,
      blockPermLp_one]⟩

private theorem blockPermUnitary_symm (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J))
    (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    (blockPermUnitary ν J σ τ).symm F = blockPermLp ν J σ⁻¹ τ⁻¹ F := by
  apply (blockPermUnitary ν J σ τ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  change blockPermLp ν J σ τ (blockPermLp ν J σ⁻¹ τ⁻¹ F) = F
  rw [← blockPermLp_comp, mul_inv_cancel, mul_inv_cancel, blockPermLp_one]

private theorem inner_blockPermLp (J : Finset ι) (σ : Equiv.Perm (Ins J)) (τ : Equiv.Perm (Out J))
    (F G : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    inner ℂ (blockPermLp ν J σ τ F) G = inner ℂ F (blockPermLp ν J σ⁻¹ τ⁻¹ G) := by
  calc
    inner ℂ (blockPermLp ν J σ τ F) G = inner ℂ (blockPermUnitary ν J σ τ F) G := rfl
    _ = inner ℂ (blockPermUnitary ν J σ τ F)
        (blockPermUnitary ν J σ τ ((blockPermUnitary ν J σ τ).symm G)) := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℂ F ((blockPermUnitary ν J σ τ).symm G) :=
      (blockPermUnitary ν J σ τ).inner_map_map _ _
    _ = _ := by rw [blockPermUnitary_symm]

private def insideAntisymmetrizer (J : Finset ι) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) →L[ℂ]
      Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) :=
  ((Fintype.card (Equiv.Perm (Ins J)) : ℂ))⁻¹ •
    ∑ σ : Equiv.Perm (Ins J), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      (blockPermLp ν J σ 1).toContinuousLinearMap

private theorem insideAntisymmetrizer_apply_of_mem (J : Finset ι)
    {F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))} (hF : F ∈ blockAsym ν O J) :
    insideAntisymmetrizer ν J F = F := by
  have h := (mem_blockAsym_eq ν J F).mp hF
  have hterm (σ : Equiv.Perm (Ins J)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • blockPermLp ν J σ 1 F = F := by
    rw [h σ 1]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one, smul_smul]
    simp [← Int.cast_mul]
  simp only [insideAntisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Fintype.card_perm]
  have hn : (Nat.factorial (Fintype.card (Ins J)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hn, one_smul]

private theorem inner_insideAntisymmetrizer (J : Finset ι)
    (F G : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    inner ℂ (insideAntisymmetrizer ν J F) G = inner ℂ F (insideAntisymmetrizer ν J G) := by
  simp only [insideAntisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [map_natCast, map_intCast, map_inv₀, inner_blockPermLp]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Ins J)))
  intro σ
  simp

private lemma insideAntisymmetrizer_prodLp (J : Finset ι)
    (f : Lp ℂ 2 (insMeasure ν O J)) (g : Lp ℂ 2 (outMeasure ν O J)) :
    insideAntisymmetrizer ν J (ProductHilbertBasis.prodLp f g) =
      ProductHilbertBasis.prodLp (antisymmetrizer (Ins J) (ν.restrict O) f) g := by
  have hterm (σ : Equiv.Perm (Ins J)) :
      blockPermLp ν J σ 1 (ProductHilbertBasis.prodLp f g) =
        ProductHilbertBasis.prodLp (permLp (Ins J) (ν.restrict O) σ f) g := by
    apply Lp.ext
    filter_upwards [blockPermLp_ae ν J σ 1 _,
      (blockPerm_preserving ν J σ 1).quasiMeasurePreserving.ae_eq_comp
        (ProductHilbertBasis.prodLp_ae f g),
      ProductHilbertBasis.prodLp_ae (permLp (Ins J) (ν.restrict O) σ f) g,
      Measure.quasiMeasurePreserving_fst.ae_eq_comp
        (permLp_ae (Ins J) (ν.restrict O) σ f)] with yz h₁ h₂ h₃ h₄
    rw [h₁, h₃]
    simp only [Function.comp_apply] at h₂ h₄
    rw [h₂, h₄]
    simp
  simp only [insideAntisymmetrizer, antisymmetrizer, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm, ← ProductHilbertBasis.prodLp_smul_left]
  rw [ProductHilbertBasis.prodLp_smul_left]
  change ((Fintype.card (Equiv.Perm (Ins J)) : ℂ))⁻¹ •
      (∑ σ : Equiv.Perm (Ins J), ProductHilbertBasis.prodLp
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp (Ins J) (ν.restrict O) σ f) g) =
    ((Fintype.card (Equiv.Perm (Ins J)) : ℂ))⁻¹ •
      (ProductHilbertBasis.prodLpLeft g) (∑ σ : Equiv.Perm (Ins J),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • permLp (Ins J) (ν.restrict O) σ f)
  simp [ProductHilbertBasis.prodLp_smul_left]

private def outsideAntisymmetrizer (J : Finset ι) :
    Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) →L[ℂ]
      Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) :=
  ((Fintype.card (Equiv.Perm (Out J)) : ℂ))⁻¹ •
    ∑ τ : Equiv.Perm (Out J), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
      (blockPermLp ν J 1 τ).toContinuousLinearMap

private theorem outsideAntisymmetrizer_apply_of_mem (J : Finset ι)
    {F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))} (hF : F ∈ blockAsym ν O J) :
    outsideAntisymmetrizer ν J F = F := by
  have h := (mem_blockAsym_eq ν J F).mp hF
  have hterm (τ : Equiv.Perm (Out J)) :
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • blockPermLp ν J 1 τ F = F := by
    rw [h 1 τ]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, smul_smul]
    simp [← Int.cast_mul]
  simp only [outsideAntisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Fintype.card_perm]
  have hn : (Nat.factorial (Fintype.card (Out J)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hn, one_smul]

private theorem inner_outsideAntisymmetrizer (J : Finset ι)
    (F G : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :
    inner ℂ (outsideAntisymmetrizer ν J F) G = inner ℂ F (outsideAntisymmetrizer ν J G) := by
  simp only [outsideAntisymmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [map_natCast, map_intCast, map_inv₀, inner_blockPermLp]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Out J)))
  intro τ
  simp

private lemma outsideAntisymmetrizer_prodLp (J : Finset ι)
    (f : Lp ℂ 2 (insMeasure ν O J)) (g : Lp ℂ 2 (outMeasure ν O J)) :
    outsideAntisymmetrizer ν J (ProductHilbertBasis.prodLp f g) =
      ProductHilbertBasis.prodLp f (antisymmetrizer (Out J) (ν.restrict Oᶜ) g) := by
  have hterm (τ : Equiv.Perm (Out J)) :
      blockPermLp ν J 1 τ (ProductHilbertBasis.prodLp f g) =
        ProductHilbertBasis.prodLp f (permLp (Out J) (ν.restrict Oᶜ) τ g) := by
    apply Lp.ext
    filter_upwards [blockPermLp_ae ν J 1 τ _,
      (blockPerm_preserving ν J 1 τ).quasiMeasurePreserving.ae_eq_comp
        (ProductHilbertBasis.prodLp_ae f g),
      ProductHilbertBasis.prodLp_ae f (permLp (Out J) (ν.restrict Oᶜ) τ g),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp
        (permLp_ae (Out J) (ν.restrict Oᶜ) τ g)] with yz h₁ h₂ h₃ h₄
    rw [h₁, h₃]
    simp only [Function.comp_apply] at h₂ h₄
    rw [h₂, h₄]
    simp
  simp only [outsideAntisymmetrizer, antisymmetrizer, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm, ← ProductHilbertBasis.prodLp_smul_right]
  rw [ProductHilbertBasis.prodLp_smul_right]
  change ((Fintype.card (Equiv.Perm (Out J)) : ℂ))⁻¹ •
      (∑ τ : Equiv.Perm (Out J), ProductHilbertBasis.prodLp f
        (((Equiv.Perm.sign τ : ℤ) : ℂ) • permLp (Out J) (ν.restrict Oᶜ) τ g)) =
    ((Fintype.card (Equiv.Perm (Out J)) : ℂ))⁻¹ •
      (ProductHilbertBasis.prodLpRight f) (∑ τ : Equiv.Perm (Out J),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) • permLp (Out J) (ν.restrict Oᶜ) τ g)
  simp [ProductHilbertBasis.prodLp_smul_right]

private lemma antisymmetrizer_eq_zero_of_mem_orthogonal
    (κ : Type*) [Fintype κ] [DecidableEq κ] {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [SigmaFinite μ] {f : Lp ℂ 2 (Measure.pi fun _ : κ => μ)}
    (hf : f ∈ (asymL2 κ μ)ᗮ) : antisymmetrizer κ μ f = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have hmem := antisymmetrizer_mem κ μ f
  calc
    inner ℂ (antisymmetrizer κ μ f) (antisymmetrizer κ μ f) =
        inner ℂ f (antisymmetrizer κ μ (antisymmetrizer κ μ f)) := inner_antisymmetrizer κ μ _ _
    _ = inner ℂ f (antisymmetrizer κ μ f) := by rw [antisymmetrizer_apply_of_mem κ μ hmem]
    _ = 0 := Submodule.inner_left_of_mem_orthogonal hmem hf

/-- **Antisymmetric product basis of a block.** -/
def asymProductBasis (J : Finset ι) {κ ε : Type*}
    (ψ : HilbertBasis κ ℂ (asymL2 (Ins J) (ν.restrict O)))
    (η : HilbertBasis ε ℂ (asymL2 (Out J) (ν.restrict Oᶜ))) :
    HilbertBasis (κ × ε) ℂ (blockAsym ν O J) := by
  classical
  let v : κ × ε → blockAsym ν O J := fun p =>
    ⟨ProductHilbertBasis.prodLp (ψ p.1 : Lp ℂ 2 (insMeasure ν O J))
      (η p.2 : Lp ℂ 2 (outMeasure ν O J)),
      prodLp_mem_blockAsym ν J (ψ p.1).2 (η p.2).2⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    change inner ℂ (ProductHilbertBasis.prodLp (ψ i : Lp ℂ 2 (insMeasure ν O J))
      (η j : Lp ℂ 2 (outMeasure ν O J)))
      (ProductHilbertBasis.prodLp (ψ i' : Lp ℂ 2 (insMeasure ν O J))
        (η j' : Lp ℂ 2 (outMeasure ν O J))) = _
    rw [inner_prodLpA]
    change inner ℂ (ψ i) (ψ i') * inner ℂ (η j) (η j') = _
    rw [orthonormal_iff_ite.mp ψ.orthonormal, orthonormal_iff_ite.mp η.orthonormal]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, Prod.ext_iff]
  apply HilbertBasis.mkOfOrthogonalEqBot hv
  rw [eq_bot_iff]
  intro F hF
  rw [Submodule.mem_bot]
  obtain ⟨ργ, c, hc⟩ := exists_hilbertBasis ℂ (asymL2 (Ins J) (ν.restrict O))ᗮ
  obtain ⟨ρδ, d, hd⟩ := exists_hilbertBasis ℂ (asymL2 (Out J) (ν.restrict Oᶜ))ᗮ
  let Ψ := sumOrthogonalBasis (asymL2 (Ins J) (ν.restrict O)) ψ c
  let H := sumOrthogonalBasis (asymL2 (Out J) (ν.restrict Oᶜ)) η d
  have hleft (a : Lp ℂ 2 (insMeasure ν O J)) (ha : a ∈ (asymL2 (Ins J) (ν.restrict O))ᗮ)
      (b : Lp ℂ 2 (outMeasure ν O J)) :
      inner ℂ (ProductHilbertBasis.prodLp a b) (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) = 0 := by
    calc
      _ = inner ℂ (insideAntisymmetrizer ν J (ProductHilbertBasis.prodLp a b)) F := by
        rw [inner_insideAntisymmetrizer, insideAntisymmetrizer_apply_of_mem ν J F.2]
      _ = inner ℂ (ProductHilbertBasis.prodLp (antisymmetrizer (Ins J) (ν.restrict O) a) b) F := by
        rw [insideAntisymmetrizer_prodLp]
      _ = 0 := by
        rw [antisymmetrizer_eq_zero_of_mem_orthogonal _ _ ha]
        change inner ℂ ((ProductHilbertBasis.prodLpLeft b) 0) _ = 0
        rw [map_zero, inner_zero_left]
  have hright (a : Lp ℂ 2 (insMeasure ν O J)) (b : Lp ℂ 2 (outMeasure ν O J))
      (hb : b ∈ (asymL2 (Out J) (ν.restrict Oᶜ))ᗮ) :
      inner ℂ (ProductHilbertBasis.prodLp a b) (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) = 0 := by
    calc
      _ = inner ℂ (outsideAntisymmetrizer ν J (ProductHilbertBasis.prodLp a b)) F := by
        rw [inner_outsideAntisymmetrizer, outsideAntisymmetrizer_apply_of_mem ν J F.2]
      _ = inner ℂ (ProductHilbertBasis.prodLp a (antisymmetrizer (Out J) (ν.restrict Oᶜ) b)) F := by
        rw [outsideAntisymmetrizer_prodLp]
      _ = 0 := by
        rw [antisymmetrizer_eq_zero_of_mem_orthogonal _ _ hb]
        change inner ℂ ((ProductHilbertBasis.prodLpRight a) 0) _ = 0
        rw [map_zero, inner_zero_left]
  have hcoeff (q : (κ ⊕ ργ) × (ε ⊕ ρδ)) :
      inner ℂ (ProductHilbertBasis.productHilbertBasis Ψ H q)
        (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) = 0 := by
    rw [ProductHilbertBasis.productHilbertBasis_apply]
    rcases q with ⟨i | i, j | j⟩
    · simp only [Ψ, H, sumOrthogonalBasis_inl]
      exact hF (v (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
    · simp only [Ψ, H, sumOrthogonalBasis_inl, sumOrthogonalBasis_inr]
      exact hright _ _ (d j).2
    · simp only [Ψ, H, sumOrthogonalBasis_inl, sumOrthogonalBasis_inr]
      exact hleft _ (c i).2 _
    · simp only [Ψ, H, sumOrthogonalBasis_inr]
      exact hleft _ (c i).2 _
  apply Subtype.ext
  apply (ProductHilbertBasis.productHilbertBasis Ψ H).repr.injective
  ext q
  calc
    _ = inner ℂ (ProductHilbertBasis.productHilbertBasis Ψ H q)
        (F : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) :=
      HilbertBasis.repr_apply_apply _ _ _
    _ = 0 := hcoeff q
    _ = (ProductHilbertBasis.productHilbertBasis Ψ H).repr 0 q := by simp

theorem asymProductBasis_apply (J : Finset ι) {κ ε : Type*}
    (ψ : HilbertBasis κ ℂ (asymL2 (Ins J) (ν.restrict O)))
    (η : HilbertBasis ε ℂ (asymL2 (Out J) (ν.restrict Oᶜ))) (p : κ × ε) :
    (asymProductBasis ν J ψ η p : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))) =
      ProductHilbertBasis.prodLp (ψ p.1 : Lp ℂ 2 (insMeasure ν O J))
        (η p.2 : Lp ℂ 2 (outMeasure ν O J)) := by
  unfold asymProductBasis
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p)

private def countSet (O : Set α) (n : ℕ) : Set (ι → α) := {x | insideCount O x = n}

private lemma countSet_eq_iUnion (O : Set α) (n : ℕ) :
    countSet (ι := ι) O n = ⋃ J : {J : Finset ι // J.card = n}, block O J := by
  classical
  ext x
  constructor
  · intro hx
    let J : Finset ι := Finset.univ.filter fun i => x i ∈ O
    have hJ : J.card = n := by
      change insideCount O x = n
      exact hx
    have hxJ : x ∈ block O J := by intro i; simp [J]
    exact Set.mem_iUnion.mpr ⟨⟨J, hJ⟩, hxJ⟩
  · intro hx
    obtain ⟨J, hxJ⟩ := Set.mem_iUnion.mp hx
    exact (card_insideCount_eq O hxJ).trans J.2

private lemma measurableSet_countSet (hO : MeasurableSet O) (n : ℕ) :
    MeasurableSet (countSet (ι := ι) O n) := by
  rw [countSet_eq_iUnion]
  exact MeasurableSet.iUnion fun J => measurableSet_blockA hO (J : Finset ι)

private def countCut (hO : MeasurableSet O) (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : ι => ν) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : ι => ν) :=
  (indicatorLpA (countSet O n) (measurableSet_countSet hO n)).toContinuousLinearMap.comp
    (LpToLpRestrictCLM (ι → α) ℂ ℂ (Measure.pi fun _ : ι => ν) 2 (countSet O n))

private lemma countCut_ae (hO : MeasurableSet O) (n : ℕ)
    (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :
    ⇑(countCut ν hO n f) =ᵐ[Measure.pi fun _ : ι => ν] (countSet O n).indicator f := by
  apply (indicatorLpA_ae (countSet O n) (measurableSet_countSet hO n) _).trans
  rw [← ae_eq_restrict_iff_indicator_ae_eq (measurableSet_countSet hO n)]
  exact LpToLpRestrictCLM_coeFn ℂ (countSet O n) f

private lemma countCut_mem_asym (hO : MeasurableSet O) (n : ℕ)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν) :
    countCut ν hO n f ∈ asymL2 ι ν := by
  apply (mem_asymL2 ι ν _).mpr
  intro σ
  have hc := (perm_preserving ι ν σ).quasiMeasurePreserving.ae_eq_comp (countCut_ae ν hO n f)
  filter_upwards [hc, countCut_ae ν hO n f, (mem_asymL2 ι ν f).mp hf σ] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁
  rw [h₁, h₂]
  by_cases hx : x ∈ countSet O n
  · have hxσ : x ∘ σ ∈ countSet O n := by
      change insideCount O (x ∘ σ) = n
      rw [insideCount_comp]
      exact hx
    simpa [Set.indicator_of_mem hx, Set.indicator_of_mem hxσ] using h₃
  · have hxσ : x ∘ σ ∉ countSet O n := by
      intro h
      apply hx
      change insideCount O x = n
      rw [← insideCount_comp O x σ]
      exact h
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxσ]

private lemma countCut_mem_countSector (hO : MeasurableSet O) (n : ℕ)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν) :
    countCut ν hO n f ∈ countSector ν O n := by
  apply (mem_countSector ν n _).mpr
  refine ⟨countCut_mem_asym ν hO n hf, ?_⟩
  filter_upwards [countCut_ae ν hO n f] with x hx hne
  rw [hx] at hne
  by_contra hn
  have hz : (countSet O n).indicator (f : (ι → α) → ℂ) x = 0 :=
    Set.indicator_of_notMem hn _
  exact hne hz

/-- **Antisymmetrized region basis** of antisymmetric `L²`, one representative block
`Jn n` (with `|Jn n| = n`) per inside count. -/
def asymRegionBasis (hO : MeasurableSet O) (Jn : Fin (Fintype.card ι + 1) → Finset ι)
    (hJ : ∀ n, (Jn n).card = n) {κ ε : Fin (Fintype.card ι + 1) → Type*}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (asymL2 (Ins (Jn n)) (ν.restrict O)))
    (η : ∀ n, HilbertBasis (ε n) ℂ (asymL2 (Out (Jn n)) (ν.restrict Oᶜ))) :
    HilbertBasis (Σ n, κ n × ε n) ℂ (asymL2 ι ν) := by
  classical
  let w : (Σ n, κ n × ε n) → Lp ℂ 2 (Measure.pi fun _ : ι => ν) := fun p =>
    (Real.sqrt ((Fintype.card ι).choose p.1) : ℂ) • blockAntisymmetrize ν hO (Jn p.1)
      (ProductHilbertBasis.prodLp (ψ p.1 p.2.1 : Lp ℂ 2 (insMeasure ν O (Jn p.1)))
        (η p.1 p.2.2 : Lp ℂ 2 (outMeasure ν O (Jn p.1))))
  have hw_count (p : Σ n, κ n × ε n) : w p ∈ countSector ν O (Jn p.1).card := by
    exact (countSector ν O (Jn p.1).card).smul_mem _ (blockAntisymmetrize_mem ν hO _ _)
  let u : (Σ n, κ n × ε n) → asymL2 ι ν := fun p =>
    ⟨w p, ((mem_countSector ν _ _).mp (hw_count p)).1⟩
  have hu_unitary (n : Fin (Fintype.card ι + 1)) (p : κ n × ε n) :
      w ⟨n, p⟩ = (((countUnitary ν hO (Jn n)).symm
        (asymProductBasis ν (Jn n) (ψ n) (η n) p) : countSector ν O (Jn n).card) :
          Lp ℂ 2 (Measure.pi fun _ : ι => ν)) := by
    dsimp [w]
    rw [countUnitary_symm_apply, asymProductBasis_apply, hJ n]
    simp
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨n, p⟩ ⟨m, q⟩
    by_cases hnm : n = m
    · subst m
      change inner ℂ (w ⟨n, p⟩) (w ⟨n, q⟩) = _
      rw [hu_unitary, hu_unitary]
      change inner ℂ ((countUnitary ν hO (Jn n)).symm (asymProductBasis ν (Jn n) (ψ n) (η n) p))
        ((countUnitary ν hO (Jn n)).symm (asymProductBasis ν (Jn n) (ψ n) (η n) q)) = _
      rw [((countUnitary ν hO (Jn n)).symm).inner_map_map]
      simpa [Sigma.ext_iff] using orthonormal_iff_ite.mp
        (asymProductBasis ν (Jn n) (ψ n) (η n)).orthonormal p q
    · have hpq : (⟨n, p⟩ : Σ n, κ n × ε n) ≠ ⟨m, q⟩ := by
        intro he
        exact hnm (congrArg Sigma.fst he)
      rw [if_neg hpq]
      change inner ℂ (w ⟨n, p⟩) (w ⟨m, q⟩) = 0
      have hp := ((mem_countSector ν _ _).mp (hw_count ⟨n, p⟩)).2
      have hq := ((mem_countSector ν _ _).mp (hw_count ⟨m, q⟩)).2
      simp only [hJ] at hp hq
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hp, hq] with x hpx hqx
      by_cases hpx0 : w ⟨n, p⟩ x = 0
      · simp [hpx0]
      have hpn := hpx hpx0
      by_cases hqx0 : w ⟨m, q⟩ x = 0
      · simp [hqx0]
      have hqm := hqx hqx0
      exfalso
      apply hnm
      apply Fin.ext
      exact hpn.symm.trans hqm
  apply HilbertBasis.mkOfOrthogonalEqBot hu
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hcut_inner (n : Fin (Fintype.card ι + 1)) (p : κ n × ε n) :
      inner ℂ (w ⟨n, p⟩) (countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))) =
        inner ℂ (w ⟨n, p⟩) (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hv := ((mem_countSector ν _ _).mp (hw_count ⟨n, p⟩)).2
    filter_upwards [hv, countCut_ae ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))] with x hv hx
    by_cases hnx : insideCount O x = n
    · have hxS : x ∈ countSet O n := hnx
      rw [hx, Set.indicator_of_mem hxS]
    · have hz : w ⟨n, p⟩ x = 0 := by
        by_contra hne
        have hc := hv hne
        rw [hJ n] at hc
        exact hnx hc
      simp [hz]
  have hcut_zero (n : Fin (Fintype.card ι + 1)) :
      countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) = 0 := by
    have hmem : countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) ∈
        countSector ν O (Jn n).card := by
      rw [hJ n]
      exact countCut_mem_countSector ν hO n f.2
    apply eq_zero_of_mem_countSector_of_blockRestrict_eq_zero ν hO (Jn n) hmem
    let R : blockAsym ν O (Jn n) :=
      ⟨blockRestrict ν hO (Jn n) (countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))),
        blockRestrict_mem_blockAsym ν hO (Jn n) (countCut_mem_asym ν hO n f.2)⟩
    have hR : R = 0 := by
      apply (asymProductBasis ν (Jn n) (ψ n) (η n)).repr.injective
      ext p
      calc
        _ = inner ℂ (asymProductBasis ν (Jn n) (ψ n) (η n) p) R :=
          HilbertBasis.repr_apply_apply _ _ _
        _ = 0 := by
          have ho : inner ℂ (w ⟨n, p⟩) (countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))) = 0 := by
            rw [hcut_inner]
            exact hf (u ⟨n, p⟩) (Submodule.subset_span ⟨⟨n, p⟩, rfl⟩)
          change inner ℂ ((Real.sqrt ((Fintype.card ι).choose n) : ℂ) •
            blockAntisymmetrize ν hO (Jn n)
              (ProductHilbertBasis.prodLp (ψ n p.1 : Lp ℂ 2 (insMeasure ν O (Jn n)))
                (η n p.2 : Lp ℂ 2 (outMeasure ν O (Jn n))))) _ = 0 at ho
          rw [inner_smul_left, inner_blockAntisymmetrize ν hO (Jn n) _
            (countCut_mem_asym ν hO n f.2)] at ho
          have hle : (Jn n).card ≤ Fintype.card ι := by simpa using Finset.card_le_univ (Jn n)
          have hC : (0 : ℝ) < (Fintype.card ι).choose n := by
            rw [← hJ n]
            exact_mod_cast Nat.choose_pos hle
          have hs : (Real.sqrt ((Fintype.card ι).choose n) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hC)
          rw [Complex.conj_ofReal] at ho
          change inner ℂ (asymProductBasis ν (Jn n) (ψ n) (η n) p :
            Lp ℂ 2 ((insMeasure ν O (Jn n)).prod (outMeasure ν O (Jn n))))
            (R : Lp ℂ 2 ((insMeasure ν O (Jn n)).prod (outMeasure ν O (Jn n)))) = 0
          rw [asymProductBasis_apply]
          exact (mul_eq_zero.mp ho).resolve_left hs
        _ = (asymProductBasis ν (Jn n) (ψ n) (η n)).repr 0 p := by simp
    exact congrArg Subtype.val hR
  apply Subtype.ext
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ n : Fin (Fintype.card ι + 1),
      countCut ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) x = 0 := by
    apply eventually_all.2
    intro n
    rw [hcut_zero n]
    exact Lp.coeFn_zero (α := ι → α) (μ := Measure.pi fun _ : ι => ν) (E := ℂ) (p := 2)
  filter_upwards [eventually_all.2 (fun n : Fin (Fintype.card ι + 1) =>
    countCut_ae ν hO n (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν))), hae] with x hc hz
  let n : Fin (Fintype.card ι + 1) := ⟨insideCount O x, by
    have h := Finset.card_le_univ (Finset.univ.filter fun i => x i ∈ O)
    exact Nat.lt_succ_iff.mpr h⟩
  have hxS : x ∈ countSet O n := rfl
  have hi := (hc n).symm.trans (hz n)
  rw [Set.indicator_of_mem hxS] at hi
  exact hi

theorem asymRegionBasis_apply (hO : MeasurableSet O) (Jn : Fin (Fintype.card ι + 1) → Finset ι)
    (hJ : ∀ n, (Jn n).card = n) {κ ε : Fin (Fintype.card ι + 1) → Type*}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (asymL2 (Ins (Jn n)) (ν.restrict O)))
    (η : ∀ n, HilbertBasis (ε n) ℂ (asymL2 (Out (Jn n)) (ν.restrict Oᶜ)))
    (p : Σ n, κ n × ε n) :
    (asymRegionBasis ν hO Jn hJ ψ η p : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) =
      (Real.sqrt ((Fintype.card ι).choose p.1) : ℂ) • blockAntisymmetrize ν hO (Jn p.1)
        (ProductHilbertBasis.prodLp (ψ p.1 p.2.1 : Lp ℂ 2 (insMeasure ν O (Jn p.1)))
          (η p.1 p.2.2 : Lp ℂ 2 (outMeasure ν O (Jn p.1)))) := by
  unfold asymRegionBasis
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p)

/-- Coefficients of an antisymmetric vector in the antisymmetrized region basis. -/
theorem inner_asymRegionBasis (hO : MeasurableSet O) (Jn : Fin (Fintype.card ι + 1) → Finset ι)
    (hJ : ∀ n, (Jn n).card = n) {κ ε : Fin (Fintype.card ι + 1) → Type*}
    (ψ : ∀ n, HilbertBasis (κ n) ℂ (asymL2 (Ins (Jn n)) (ν.restrict O)))
    (η : ∀ n, HilbertBasis (ε n) ℂ (asymL2 (Out (Jn n)) (ν.restrict Oᶜ)))
    (p : Σ n, κ n × ε n) {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν) :
    inner ℂ (asymRegionBasis ν hO Jn hJ ψ η p : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) f =
      (Real.sqrt ((Fintype.card ι).choose p.1) : ℂ) *
        inner ℂ (ProductHilbertBasis.prodLp (ψ p.1 p.2.1 : Lp ℂ 2 (insMeasure ν O (Jn p.1)))
          (η p.1 p.2.2 : Lp ℂ 2 (outMeasure ν O (Jn p.1)))) (blockRestrict ν hO (Jn p.1) f) := by
  rw [asymRegionBasis_apply, inner_smul_left, inner_blockAntisymmetrize ν hO (Jn p.1) _ hf,
    Complex.conj_ofReal]

end ThermalCrystals.RegionBlocks
