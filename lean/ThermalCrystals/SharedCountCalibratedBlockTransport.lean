import ThermalCrystals.SharedCountCalibratedExteriorMarginal
import ThermalCrystals.RegionBlockAsym

/-!
# Chart coordinates and block coordinates of an antisymmetric vector

The calibrated trial is built placement by placement in the coordinates of a chart
`e : Fin a ⊕ Fin b ≃ Fin N` (`chamberJoin e`), while the antisymmetrized region basis lives
on the representative block `J` of `RegionBlocks` (`blockRestrict`). This file compares the
two for an antisymmetric vector.

* `cutPull`: restrict a function of labelled coordinates to `O^κ'` and relabel the
  coordinates by `ρ : κ' ≃ κ`. It is continuous linear, preserves antisymmetry
  (`cutPull_mem_asymL2`) and has norm the mass on `O^κ'` (`norm_cutPull_sq`).
* `relabelPerm`, `chamberJoin_relabel`: the chart join of relabelled block coordinates is
  the block join composed with one label permutation.
* `fermion_chart_block`: on block coordinates an antisymmetric vector read through the
  chart is, up to the sign of that permutation, its block restriction.
* `inner_cut_block`: the overlap of a product of cut-and-relabelled factors with the block
  restriction, as an integral in chart coordinates.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
namespace BlockTransport
open RegionBlocks

section Cut
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (O : Set α)
variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Relabelling the coordinates sends the product of `ν|O` to the product of `ν` cut to `O^κ'`. -/
theorem cut_preserving (ρ : κ' ≃ κ) :
    MeasurePreserving (fun u : κ → α => u ∘ ρ) (Measure.pi fun _ : κ => ν.restrict O)
      ((Measure.pi fun _ : κ' => ν).restrict (Set.univ.pi fun _ => O)) := by
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_arrowCongr' (fun _ => ν.restrict O) (fun _ => ν.restrict O)
    ρ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

theorem cut_quasi (ρ : κ' ≃ κ) :
    QuasiMeasurePreserving (fun u : κ → α => u ∘ ρ) (Measure.pi fun _ : κ => ν.restrict O)
      (Measure.pi fun _ : κ' => ν) :=
  ⟨(cut_preserving ν O ρ).measurable.aemeasurable, by
    rw [(cut_preserving ν O ρ).map_eq]
    exact Measure.restrict_le_self.absolutelyContinuous⟩

/-- Restrict a function of `κ'`-labelled coordinates to `O^κ'` and relabel by `ρ`. -/
def cutPull (ρ : κ' ≃ κ) :
    Lp ℂ 2 (Measure.pi fun _ : κ' => ν) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : κ => ν.restrict O) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun u : κ → α => u ∘ ρ)
    (cut_preserving ν O ρ)).toContinuousLinearMap.comp
    (LpToLpRestrictCLM (κ' → α) ℂ ℂ (Measure.pi fun _ : κ' => ν) 2 (Set.univ.pi fun _ => O))

theorem cutPull_ae (ρ : κ' ≃ κ) (f : Lp ℂ 2 (Measure.pi fun _ : κ' => ν)) :
    ⇑(cutPull ν O ρ f) =ᵐ[Measure.pi fun _ : κ => ν.restrict O] fun u => f (u ∘ ρ) := by
  have hmp := cut_preserving ν O ρ
  change ⇑(Lp.compMeasurePreserving (fun u : κ → α => u ∘ ρ) hmp
    (LpToLpRestrictCLM (κ' → α) ℂ ℂ (Measure.pi fun _ : κ' => ν) 2
      (Set.univ.pi fun _ => O) f)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (LpToLpRestrictCLM (κ' → α) ℂ ℂ (Measure.pi fun _ : κ' => ν) 2 (Set.univ.pi fun _ => O) f) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (LpToLpRestrictCLM_coeFn ℂ (Set.univ.pi fun _ => O) f)] with u h₁ h₂
  exact h₁.trans h₂

theorem norm_cutPull_sq (ρ : κ' ≃ κ) (f : Lp ℂ 2 (Measure.pi fun _ : κ' => ν)) :
    ‖cutPull ν O ρ f‖ ^ 2 =
      ∫ x in Set.univ.pi fun _ => O, ‖f x‖ ^ 2 ∂(Measure.pi fun _ : κ' => ν) := by
  have hmp := cut_preserving ν O ρ
  change ‖Lp.compMeasurePreserving (fun u : κ → α => u ∘ ρ) hmp
    (LpToLpRestrictCLM (κ' → α) ℂ ℂ (Measure.pi fun _ : κ' => ν) 2
      (Set.univ.pi fun _ => O) f)‖ ^ 2 = _
  rw [Lp.norm_compMeasurePreserving, ← ProductHilbertBasis.integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Set.univ.pi fun _ => O) f] with x hx
  rw [hx]

theorem norm_cutPull_le (ρ : κ' ≃ κ) (f : Lp ℂ 2 (Measure.pi fun _ : κ' => ν)) :
    ‖cutPull ν O ρ f‖ ≤ ‖f‖ := by
  have h : ‖cutPull ν O ρ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_cutPull_sq, ← ProductHilbertBasis.integral_norm_sq]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))
      (ae_of_all _ fun x => sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Cutting and relabelling preserves antisymmetry. -/
theorem cutPull_mem_asymL2 [DecidableEq κ] [DecidableEq κ'] (ρ : κ' ≃ κ)
    {f : Lp ℂ 2 (Measure.pi fun _ : κ' => ν)} (hf : f ∈ asymL2 κ' ν) :
    cutPull ν O ρ f ∈ asymL2 κ (ν.restrict O) := by
  apply (mem_asymL2 κ (ν.restrict O) _).mpr
  intro τ
  let τ' : Equiv.Perm κ' := (ρ.trans τ).trans ρ.symm
  have hsign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := Equiv.Perm.sign_trans_trans_symm τ ρ
  have hτ : QuasiMeasurePreserving (fun u : κ → α => u ∘ τ)
      (Measure.pi fun _ : κ => ν.restrict O) (Measure.pi fun _ : κ => ν.restrict O) :=
    (measurePreserving_arrowCongr' (fun _ => ν.restrict O) (fun _ => ν.restrict O)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)).quasiMeasurePreserving
  have h1 := hτ.ae_eq_comp (cutPull_ae ν O ρ f)
  have h2 := (cut_quasi ν O ρ).ae ((mem_asymL2 κ' ν f).mp hf τ')
  filter_upwards [h1, h2, cutPull_ae ν O ρ f] with u h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁
  have hcomp : (u ∘ τ) ∘ ρ = (u ∘ ρ) ∘ τ' := by
    funext i
    simp [τ']
  rw [h₁, h₃, hcomp, h₂, hsign]

/-- A pointwise antisymmetric `L²` function lies in the antisymmetric subspace. -/
theorem toLp_mem_asymL2 [DecidableEq κ] {φ : (κ → α) → ℂ}
    (hφ : MemLp φ 2 (Measure.pi fun _ : κ => ν))
    (anti : ∀ (σ : Equiv.Perm κ) x, φ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ x) :
    hφ.toLp φ ∈ asymL2 κ ν := by
  apply (mem_asymL2 κ ν _).mpr
  intro σ
  have hσ : QuasiMeasurePreserving (fun u : κ → α => u ∘ σ)
      (Measure.pi fun _ : κ => ν) (Measure.pi fun _ : κ => ν) :=
    (measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)).quasiMeasurePreserving
  filter_upwards [hσ.ae_eq_comp hφ.coeFn_toLp, hφ.coeFn_toLp] with x h₁ h₂
  simp only [Function.comp_apply] at h₁
  rw [h₁, h₂, anti]

/-- An almost everywhere antisymmetric `L²` function lies in the antisymmetric subspace. -/
theorem toLp_mem_asymL2_ae [DecidableEq κ] {φ : (κ → α) → ℂ}
    (hφ : MemLp φ 2 (Measure.pi fun _ : κ => ν))
    (anti : ∀ σ : Equiv.Perm κ, ∀ᵐ x ∂(Measure.pi fun _ : κ => ν),
      φ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * φ x) :
    hφ.toLp φ ∈ asymL2 κ ν := by
  apply (mem_asymL2 κ ν _).mpr
  intro σ
  have hσ : QuasiMeasurePreserving (fun u : κ → α => u ∘ σ)
      (Measure.pi fun _ : κ => ν) (Measure.pi fun _ : κ => ν) :=
    (measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)).quasiMeasurePreserving
  filter_upwards [hσ.ae_eq_comp hφ.coeFn_toLp, hφ.coeFn_toLp, anti σ] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁
  rw [h₁, h₂, h₃]

omit [Fintype κ] [Fintype κ'] in
/-- Relabelling the coordinates is a measurable embedding. -/
theorem cut_embedding (ρ : κ' ≃ κ) : MeasurableEmbedding (fun u : κ → α => u ∘ ρ) :=
  (MeasurableEquiv.arrowCongr' ρ.symm (MeasurableEquiv.refl α)).measurableEmbedding

/-- Almost every point of the product of `ν|O` has all its coordinates in `O`. -/
theorem ae_pi_restrict_mem (hO : MeasurableSet O) :
    ∀ᵐ u ∂(Measure.pi fun _ : κ => ν.restrict O), ∀ i, u i ∈ O := by
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => hO)] with u hu i
  exact hu i (Set.mem_univ i)

end Cut

/-! ### A sum of measures over the fibres of a sigma type -/

section SigmaSum
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

theorem measurableSet_sigma_iff {s : Set (Σ i, X i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def]

theorem measurableEmbedding_sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) where
  injective := sigma_mk_injective
  measurable := fun _ hs => measurableSet_sigma_iff.mp hs i
  measurableSet_image' := by
    intro s hs
    rw [measurableSet_sigma_iff]
    intro j
    by_cases h : j = i
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · rw [Set.preimage_image_sigmaMk_of_ne h]
      exact MeasurableSet.empty

/-- The sum over the index of the fibre measures. -/
def sigmaSum (μ : ∀ i, Measure (X i)) : Measure (Σ i, X i) :=
  Measure.sum fun i => (μ i).map (Sigma.mk i)

theorem lintegral_sigmaSum (μ : ∀ i, Measure (X i)) (f : (Σ i, X i) → ℝ≥0∞) :
    ∫⁻ t, f t ∂sigmaSum μ = ∑' i, ∫⁻ x, f ⟨i, x⟩ ∂μ i := by
  rw [sigmaSum, lintegral_sum_measure]
  exact tsum_congr fun i => (measurableEmbedding_sigmaMk i).lintegral_map f

theorem aestronglyMeasurable_sigmaSum [Countable ι] {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (μ : ∀ i, Measure (X i)) {f : (Σ i, X i) → E}
    (h : ∀ i, AEStronglyMeasurable (fun x => f ⟨i, x⟩) (μ i)) :
    AEStronglyMeasurable f (sigmaSum μ) :=
  aestronglyMeasurable_sum_measure_iff.mpr fun i =>
    (measurableEmbedding_sigmaMk i).aestronglyMeasurable_map_iff.mpr (h i)

variable {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]

/-- The integral over a sigma type of measurable subsets of the fibres. -/
theorem lintegral_sigmaSum_subtype (μ : ∀ i, Measure (Y i)) (s : ∀ i, Set (Y i))
    (hs : ∀ i, MeasurableSet (s i)) (F : ∀ i, Y i → ℝ≥0∞) :
    ∫⁻ t : (Σ i, s i), F t.1 t.2
        ∂sigmaSum (fun i => (μ i).comap (Subtype.val : s i → Y i)) =
      ∑' i, ∫⁻ y in s i, F i y ∂μ i := by
  rw [lintegral_sigmaSum]
  exact tsum_congr fun i => lintegral_subtype_comap (hs i) (F i)

theorem aestronglyMeasurable_sigmaSum_subtype [Countable ι] {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (μ : ∀ i, Measure (Y i)) (s : ∀ i, Set (Y i))
    (hs : ∀ i, MeasurableSet (s i)) {f : (Σ i, s i) → E} (g : ∀ i, Y i → E)
    (hfg : ∀ i (y : s i), f ⟨i, y⟩ = g i y)
    (h : ∀ i, AEStronglyMeasurable (g i) ((μ i).restrict (s i))) :
    AEStronglyMeasurable f (sigmaSum fun i => (μ i).comap (Subtype.val : s i → Y i)) := by
  refine aestronglyMeasurable_sigmaSum _ fun i => ?_
  have h' := h i
  rw [← map_comap_subtype_coe (hs i) (μ i),
    (MeasurableEmbedding.subtype_coe (hs i)).aestronglyMeasurable_map_iff] at h'
  exact h'.congr (ae_of_all _ fun y => (hfg i y).symm)

end SigmaSum

/-! ### The multiplicity of a placement -/

section Stabilizer
variable {N : ℕ}

/-- The number of labels outside a set, for any `Fintype` instance on the subtype. -/
theorem card_not_mem (s : Finset (Fin N)) [Fintype {k : Fin N // k ∉ s}] :
    Fintype.card {k : Fin N // k ∉ s} = N - s.card := by
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]

/-- The stabilizer of a set of labels has `|I|! (N - |I|)!` elements. -/
theorem card_chamberStabilizer (I : Finset (Fin N)) :
    (chamberStabilizer I).card = I.card.factorial * (N - I.card).factorial := by
  classical
  let e : (Equiv.Perm {k : Fin N // k ∈ I} × Equiv.Perm {k : Fin N // k ∉ I}) ≃
      {σ : Equiv.Perm (Fin N) // ∀ k, σ k ∈ I ↔ k ∈ I} :=
    { toFun := fun q => ⟨q.1.subtypeCongr q.2, by
        intro k
        by_cases hk : k ∈ I
        · simp [hk]
        · simp only [Equiv.Perm.subtypeCongr.right_apply _ _ hk, hk, iff_false]
          exact (q.2 ⟨k, hk⟩).property⟩
      invFun := fun π => ⟨π.1.subtypeEquiv (fun k => (π.2 k).symm),
        π.1.subtypeEquiv (fun k => not_congr (π.2 k).symm)⟩
      left_inv := fun q => by
        apply Prod.ext <;> apply Equiv.ext <;> intro i <;> apply Subtype.ext <;>
          simp [Equiv.subtypeEquiv, Equiv.Perm.subtypeCongr.apply, i.property]
      right_inv := fun π => by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        by_cases hi : i ∈ I <;>
          simp [hi, Equiv.subtypeEquiv] }
  rw [chamberStabilizer, ← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, card_not_mem]

/-- The window multiplicity of a chart is the number of placements of its inside labels. -/
theorem windowMultiplicity_eq_choose {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin N) :
    BlobBudget.windowMultiplicity e = (N.choose (insideLabels e).card : ℝ) := by
  have hle : (insideLabels e).card ≤ N := by
    simpa using Finset.card_le_univ (insideLabels e)
  rw [BlobBudget.windowMultiplicity, card_chamberStabilizer, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_choose ℝ hle]
  push_cast
  rfl

end Stabilizer

section Join
variable {N a b : ℕ}

local instance (J : Finset (Fin N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- The label permutation carrying the chart `e` to the block `J` through the relabellings
`ρ` of the inside labels and `σ` of the outside labels. -/
def relabelPerm (e : Fin a ⊕ Fin b ≃ Fin N) (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J)
    (σ : Fin b ≃ Out J) : Equiv.Perm (Fin N) :=
  e.symm.trans ((Equiv.sumCongr ρ σ).trans (Equiv.sumCompl (· ∈ J)))

/-- The chart join of relabelled block coordinates is the block join composed with
`relabelPerm`. -/
theorem chamberJoin_relabel (e : Fin a ⊕ Fin b ≃ Fin N) (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J)
    (σ : Fin b ≃ Out J) (u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2)) :
    chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ) =
      (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Cell × Fin 2)).symm u ∘
        relabelPerm e J ρ σ := by
  funext k
  obtain ⟨j, rfl⟩ := e.surjective k
  have h1 : chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ) (e j) = Sum.elim (u.1 ∘ ρ) (u.2 ∘ σ) j := by
    change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e j) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases j <;> rfl
  rw [h1]
  cases j with
  | inl i => simp [relabelPerm, Equiv.piEquivPiSubtypeProd, (ρ i).property]
  | inr i => simp [relabelPerm, Equiv.piEquivPiSubtypeProd, (σ i).property]

variable (S : Lattice) {O : Set (Cell × Fin 2)}

/-- The block join is quasi-measure-preserving from the block measure to the full product. -/
theorem blockJoin_quasi (O : Set (Cell × Fin 2)) (J : Finset (Fin N)) :
    QuasiMeasurePreserving
      (fun u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) =>
        (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Cell × Fin 2)).symm u)
      ((insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J))
      (fermionConfigMeasure S N) := by
  let μJ : Fin N → Measure (Cell × Fin 2) :=
    fun i => (spaceSpinMeasure S).restrict (if i ∈ J then O else Oᶜ)
  have h := measurePreserving_piEquivPiSubtypeProd μJ (· ∈ J)
  have hIns : (Measure.pi fun i : Ins J => μJ i) = insMeasure (spaceSpinMeasure S) O J := by
    apply congrArg Measure.pi
    funext i
    simp only [μJ, i.property, ↓reduceIte]
  have hOut : (Measure.pi fun i : Out J => μJ i) = outMeasure (spaceSpinMeasure S) O J := by
    apply congrArg Measure.pi
    funext i
    simp only [μJ, i.property, ↓reduceIte]
  rw [hIns, hOut] at h
  have hs := h.symm (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Cell × Fin 2) (· ∈ J))
  refine ⟨hs.measurable.aemeasurable, ?_⟩
  have hmap := hs.map_eq
  change Measure.map (fun u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) =>
    (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Cell × Fin 2)).symm u) _ = _ at hmap
  rw [hmap]
  have hpi : Measure.pi μJ = (fermionConfigMeasure S N).restrict
      (Set.univ.pi fun i => if i ∈ J then O else Oᶜ) :=
    (Measure.restrict_pi_pi (μ := fun _ : Fin N => spaceSpinMeasure S)
      (fun i => if i ∈ J then O else Oᶜ)).symm
  rw [hpi]
  exact Measure.restrict_le_self.absolutelyContinuous

/-- **An antisymmetric vector in chart and in block coordinates.** Read through the chart
`e` at relabelled block coordinates, an antisymmetric vector is the sign of `relabelPerm`
times its block restriction. -/
theorem fermion_chart_block (hO : MeasurableSet O) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J) {f : SpaceSpinL2 S N}
    (hf : f ∈ FermionSpace S N) :
    ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J),
      f (chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ)) =
        ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
          blockRestrict (spaceSpinMeasure S) hO J f u := by
  let π := relabelPerm e J ρ σ
  have hπ : (fun z : SectorConfig N => f (z ∘ π)) =ᵐ[fermionConfigMeasure S N]
      fun z => ((Equiv.Perm.sign π : ℤ) : ℂ) * f z := by
    have he : ⇑(fermionPerm S π f) =ᵐ[fermionConfigMeasure S N]
        ⇑(((Equiv.Perm.sign π : ℤ) : ℂ) • f) := by rw [(mem_fermionSpace f).mp hf π]
    filter_upwards [fermionPerm_apply_ae π f, Lp.coeFn_smul (((Equiv.Perm.sign π : ℤ) : ℂ)) f, he]
      with z hp hs he
    exact (hp.symm.trans he).trans hs
  filter_upwards [(blockJoin_quasi S O J).ae hπ, blockRestrict_ae (spaceSpinMeasure S) hO J f]
    with u h₁ h₂
  rw [chamberJoin_relabel, h₂]
  exact h₁


/-- **Overlap with the block restriction, in chart coordinates.** For cut-and-relabelled
factors `Φ`, `Ψ` and an antisymmetric `f`, the overlap of `Φ ⊗ Ψ` with the block
restriction of `f` is the chart integral of `conj (Φ ⊗ Ψ) · f` over `O^a × (Oᶜ)^b`, up to
the sign of `relabelPerm`. -/
theorem inner_cut_block (hO : MeasurableSet O) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J)
    (Φ : SpaceSpinL2 S a) (Ψ : SpaceSpinL2 S b) {f : SpaceSpinL2 S N}
    (hf : f ∈ FermionSpace S N) :
    inner ℂ (ProductHilbertBasis.prodLp (cutPull (spaceSpinMeasure S) O ρ Φ)
        (cutPull (spaceSpinMeasure S) Oᶜ σ Ψ)) (blockRestrict (spaceSpinMeasure S) hO J f) =
      ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
        ∫ q in (Set.univ.pi fun _ : Fin a => O) ×ˢ (Set.univ.pi fun _ : Fin b => Oᶜ),
          conj (Φ q.1 * Ψ q.2) * f (chamberJoin e q)
          ∂(fermionConfigMeasure S a).prod (fermionConfigMeasure S b) := by
  set s : ℂ := ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) with hs_def
  have hs : s * s = 1 := by
    rw [hs_def, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  let Θ : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) → SectorConfig a × SectorConfig b :=
    Prod.map (fun u => u ∘ ρ) (fun u => u ∘ σ)
  have hΘ : MeasurePreserving Θ
      ((insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J))
      (((fermionConfigMeasure S a).prod (fermionConfigMeasure S b)).restrict
        ((Set.univ.pi fun _ : Fin a => O) ×ˢ (Set.univ.pi fun _ : Fin b => Oᶜ))) := by
    rw [← Measure.prod_restrict]
    exact (cut_preserving (spaceSpinMeasure S) O ρ).prod (cut_preserving (spaceSpinMeasure S) Oᶜ σ)
  have hemb : MeasurableEmbedding Θ :=
    ((MeasurableEquiv.arrowCongr' ρ.symm (MeasurableEquiv.refl (Cell × Fin 2))).prodCongr
      (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (Cell × Fin 2)))).measurableEmbedding
  rw [L2.inner_def, ← hΘ.integral_comp hemb, ← integral_const_mul]
  apply integral_congr_ae
  have h1 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J),
      cutPull (spaceSpinMeasure S) O ρ Φ u.1 = Φ (u.1 ∘ ρ) :=
    Measure.quasiMeasurePreserving_fst.ae (cutPull_ae (spaceSpinMeasure S) O ρ Φ)
  have h2 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J),
      cutPull (spaceSpinMeasure S) Oᶜ σ Ψ u.2 = Ψ (u.2 ∘ σ) :=
    Measure.quasiMeasurePreserving_snd.ae (cutPull_ae (spaceSpinMeasure S) Oᶜ σ Ψ)
  filter_upwards [ProductHilbertBasis.prodLp_ae (cutPull (spaceSpinMeasure S) O ρ Φ)
      (cutPull (spaceSpinMeasure S) Oᶜ σ Ψ), h1, h2, fermion_chart_block S hO e J ρ σ hf]
    with u hp h₁ h₂ h₃
  rw [RCLike.inner_apply', hp, h₁, h₂]
  change _ = s * (conj (Φ (u.1 ∘ ρ) * Ψ (u.2 ∘ σ)) * f (chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ)))
  rw [h₃]
  linear_combination (-(conj (Φ (u.1 ∘ ρ) * Ψ (u.2 ∘ σ)) *
    blockRestrict (spaceSpinMeasure S) hO J f u)) * hs

/-- **An alternating extension of a product against an antisymmetric vector, in block
coordinates.** Let `W` be `c` times the alternating sum over all label permutations of
`φ ⊗ ψ` placed by the chart `e`, with `φ` supported in `O^a` and `ψ` in `(Oᶜ)^b`. Against
an antisymmetric `x` its overlap is `conj c · N! · sign` times the overlap of the cut
product with the block restriction of `x`. -/
theorem inner_extension_block (hO : MeasurableSet O) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J)
    {φ : SectorConfig a → ℂ} {ψ : SectorConfig b → ℂ}
    (hφ : MemLp φ 2 (fermionConfigMeasure S a)) (hψ : MemLp ψ 2 (fermionConfigMeasure S b))
    (hφO : ∀ z, z ∉ Set.univ.pi (fun _ : Fin a => O) → φ z = 0)
    (hψO : ∀ z, z ∉ Set.univ.pi (fun _ : Fin b => Oᶜ) → ψ z = 0) (c : ℂ)
    {W x : SpaceSpinL2 S N}
    (hW : ⇑W =ᵐ[fermionConfigMeasure S N] fun z => c * ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (φ ((chamberJoin e).symm (z ∘ τ)).1 * ψ ((chamberJoin e).symm (z ∘ τ)).2))
    (hx : x ∈ FermionSpace S N) :
    inner ℂ W x = conj c * (Fintype.card (Equiv.Perm (Fin N)) : ℂ) *
      (((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
        inner ℂ (ProductHilbertBasis.prodLp (cutPull (spaceSpinMeasure S) O ρ (hφ.toLp φ))
          (cutPull (spaceSpinMeasure S) Oᶜ σ (hψ.toLp ψ)))
          (blockRestrict (spaceSpinMeasure S) hO J x)) := by
  set s : ℂ := ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) with hs_def
  have hs : s * s = 1 := by
    rw [hs_def, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hG : MemLp (fun q : SectorConfig a × SectorConfig b => φ q.1 * ψ q.2) 2
      ((fermionConfigMeasure S a).prod (fermionConfigMeasure S b)) :=
    ProductHilbertBasis.memLp_mul_prod hφ hψ
  rw [inner_alternating_fermion S e (fun q => φ q.1 * ψ q.2) hG c hW hx,
    inner_cut_block S hO e J ρ σ (hφ.toLp φ) (hψ.toLp ψ) hx, ← mul_assoc s s, hs, one_mul]
  congr 1
  have hset : MeasurableSet ((Set.univ.pi fun _ : Fin a => O) ×ˢ (Set.univ.pi fun _ : Fin b => Oᶜ)) :=
    (MeasurableSet.univ_pi fun _ => hO).prod (MeasurableSet.univ_pi fun _ => hO.compl)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (Set.univ.pi fun _ : Fin a => O) ×ˢ (Set.univ.pi fun _ : Fin b => Oᶜ))]
  · apply integral_congr_ae
    apply ae_restrict_of_ae
    have h1 : ∀ᵐ q ∂(fermionConfigMeasure S a).prod (fermionConfigMeasure S b),
        hφ.toLp φ q.1 = φ q.1 := Measure.quasiMeasurePreserving_fst.ae hφ.coeFn_toLp
    have h2 : ∀ᵐ q ∂(fermionConfigMeasure S a).prod (fermionConfigMeasure S b),
        hψ.toLp ψ q.2 = ψ q.2 := Measure.quasiMeasurePreserving_snd.ae hψ.coeFn_toLp
    filter_upwards [h1, h2] with q h₁ h₂
    rw [h₁, h₂]
  · intro q hq
    have : φ q.1 * ψ q.2 = 0 := by
      by_cases h : q.1 ∈ Set.univ.pi (fun _ : Fin a => O)
      · have h' : q.2 ∉ Set.univ.pi (fun _ : Fin b => Oᶜ) := fun h' => hq ⟨h, h'⟩
        rw [hψO _ h', mul_zero]
      · rw [hφO _ h, zero_mul]
    simp [this]


/-- The alternating extension of a square-integrable function of the chart coordinates is
square integrable. -/
theorem alternating_memLp (e : Fin a ⊕ Fin b ≃ Fin N) {G : SectorConfig a × SectorConfig b → ℂ}
    (hG : MemLp G 2 ((fermionConfigMeasure S a).prod (fermionConfigMeasure S b))) (c : ℂ) :
    MemLp (fun z : SectorConfig N => c * ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * G ((chamberJoin e).symm (z ∘ τ))) 2
      (fermionConfigMeasure S N) := by
  have each (τ : Equiv.Perm (Fin N)) : MemLp (fun z : SectorConfig N =>
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * G ((chamberJoin e).symm (z ∘ τ))) 2
      (fermionConfigMeasure S N) := by
    have hτ : MeasurePreserving (fun z : SectorConfig N => z ∘ τ) (fermionConfigMeasure S N)
        (fermionConfigMeasure S N) :=
      measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
        τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    exact (hG.comp_measurePreserving ((chamberJoin_preserving S e).symm.comp hτ)).const_mul _
  exact (memLp_finsetSum Finset.univ (f := fun (τ : Equiv.Perm (Fin N)) (z : SectorConfig N) =>
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * G ((chamberJoin e).symm (z ∘ τ))) fun τ _ => each τ).const_mul c

/-- **The overlap of a prepared alternating ket with an antisymmetric vector, in block
coordinates.** -/
theorem inner_preparedKet_block (hO : MeasurableSet O) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J)
    {φ : SectorConfig a → ℂ} {ψ : SectorConfig b → ℂ}
    (hφ : MemLp φ 2 (fermionConfigMeasure S a)) (hψ : MemLp ψ 2 (fermionConfigMeasure S b))
    (hφO : ∀ z, z ∉ Set.univ.pi (fun _ : Fin a => O) → φ z = 0)
    (hψO : ∀ z, z ∉ Set.univ.pi (fun _ : Fin b => Oᶜ) → ψ z = 0) (c : ℂ)
    {x : SpaceSpinL2 S N} (hx : x ∈ FermionSpace S N) :
    inner ℂ (preparedKet S (fun z => c * ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (φ ((chamberJoin e).symm (z ∘ τ)).1 * ψ ((chamberJoin e).symm (z ∘ τ)).2))) x =
      conj c * (Fintype.card (Equiv.Perm (Fin N)) : ℂ) *
        (((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
          inner ℂ (ProductHilbertBasis.prodLp (cutPull (spaceSpinMeasure S) O ρ (hφ.toLp φ))
            (cutPull (spaceSpinMeasure S) Oᶜ σ (hψ.toLp ψ)))
            (blockRestrict (spaceSpinMeasure S) hO J x)) := by
  have hm := alternating_memLp S e (ProductHilbertBasis.memLp_mul_prod hφ hψ) c
  refine inner_extension_block S hO e J ρ σ hφ hψ hφO hψO c ?_ hx
  rw [preparedKet_eq_of_ae S hm.coeFn_toLp]
  exact hm.coeFn_toLp

/-- The value of a chart join at an inside or an outside label. -/
theorem chamberJoin_apply (e : Fin a ⊕ Fin b ≃ Fin N) (q : SectorConfig a × SectorConfig b)
    (j : Fin a ⊕ Fin b) : chamberJoin e q (e j) = Sum.elim q.1 q.2 j := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> rfl

/-- Reading relabelled block coordinates through the chart is quasi-measure-preserving. -/
theorem chartBlock_quasi (O : Set (Cell × Fin 2)) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J) :
    QuasiMeasurePreserving
      (fun u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) =>
        chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ))
      ((insMeasure (spaceSpinMeasure S) O J).prod (outMeasure (spaceSpinMeasure S) O J))
      (fermionConfigMeasure S N) := by
  have hπ : MeasurePreserving (fun z : SectorConfig N => z ∘ relabelPerm e J ρ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      (relabelPerm e J ρ σ).symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have he : (fun u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) =>
      chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ)) =
      (fun z : SectorConfig N => z ∘ relabelPerm e J ρ σ) ∘
        (fun u : (Ins J → Cell × Fin 2) × (Out J → Cell × Fin 2) =>
          (Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Cell × Fin 2)).symm u) := by
    funext u
    exact chamberJoin_relabel e J ρ σ u
  rw [he]
  exact hπ.quasiMeasurePreserving.comp (blockJoin_quasi S O J)

/-- An antisymmetric vector of the physical space is antisymmetric in the sense of `RegionBlockAsym`. -/
theorem fermion_mem_asymL2 {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N) :
    f ∈ asymL2 (Fin N) (spaceSpinMeasure S) := by
  apply (mem_asymL2 (Fin N) (spaceSpinMeasure S) f).mpr
  intro π
  have he : ⇑(fermionPerm S π f) =ᵐ[fermionConfigMeasure S N]
      ⇑(((Equiv.Perm.sign π : ℤ) : ℂ) • f) := by rw [(mem_fermionSpace f).mp hf π]
  filter_upwards [fermionPerm_apply_ae π f, Lp.coeFn_smul (((Equiv.Perm.sign π : ℤ) : ℂ)) f, he]
    with z hp hs he
  exact (hp.symm.trans he).trans hs

end Join

end BlockTransport
end ThermalCrystals.PhysicalBoundary
