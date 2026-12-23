module

public import ThermalCrystals.ProductHilbertBasis
public import ThermalCrystals.L2Norm

/-!
# Configurations sorted by the labels in a region

For a region `O`, the configurations are divided into blocks according to the set `J` of labels
with position in `O`. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.RegionBlocks
open ProductHilbertBasis

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

/-- The labels inside `O`. -/
abbrev Ins (J : Finset ι) := {i // i ∈ J}
/-- The labels outside `O`. -/
abbrev Out (J : Finset ι) := {i // i ∉ J}

instance (J : Finset ι) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
instance (J : Finset ι) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- Inside measure of a block: `ν|O` on every inside label. -/
abbrev insMeasure (O : Set α) (J : Finset ι) : Measure (Ins J → α) :=
  Measure.pi fun _ => ν.restrict O
/-- Exterior measure of a block: `ν|Oᶜ` on every outside label. -/
abbrev outMeasure (O : Set α) (J : Finset ι) : Measure (Out J → α) :=
  Measure.pi fun _ => ν.restrict Oᶜ

/-- The block of configurations whose inside labels are exactly `J`. -/
def block (O : Set α) (J : Finset ι) : Set (ι → α) := {x | ∀ i, x i ∈ O ↔ i ∈ J}

abbrev blockEquiv (J : Finset ι) :
    (ι → α) ≃ᵐ ((Ins J → α) × (Out J → α)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∈ J)

omit [Fintype ι] [MeasurableSpace α] in
lemma block_eq_pi (O : Set α) (J : Finset ι) :
    block O J = Set.pi univ (fun i => if i ∈ J then O else Oᶜ) := by
  ext x
  simp only [block, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ J <;> simp [hi]

lemma restrict_block (O : Set α) (J : Finset ι) :
    (Measure.pi fun _ : ι => ν).restrict (block O J) =
      Measure.pi (fun i => ν.restrict (if i ∈ J then O else Oᶜ)) := by
  rw [block_eq_pi, Measure.restrict_pi_pi]

lemma blockMeasurePreserving (O : Set α) (J : Finset ι) :
    MeasurePreserving (blockEquiv (α := α) J)
      ((Measure.pi fun _ : ι => ν).restrict (block O J))
      ((insMeasure ν O J).prod (outMeasure ν O J)) := by
  refine ⟨(blockEquiv (α := α) J).measurable, ?_⟩
  rw [restrict_block]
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

/-- Restriction of a configuration-space function to block `J`, as a function of
(inside coordinates, outside coordinates). -/
def blockRestrict (_ : MeasurableSet O) (J : Finset ι) :
    Lp ℂ 2 (Measure.pi fun _ : ι => ν) →L[ℂ] Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (blockEquiv J).symm
    (blockMeasurePreserving ν O J).symm).toContinuousLinearMap.comp
    (LpToLpRestrictCLM (ι → α) ℂ ℂ (Measure.pi fun _ : ι => ν) 2 (block O J))

theorem blockRestrict_ae (hO : MeasurableSet O) (J : Finset ι) (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :
    ⇑(blockRestrict ν hO J f) =ᵐ[(insMeasure ν O J).prod (outMeasure ν O J)]
      fun yz => f ((Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => α)).symm yz) := by
  let e := blockEquiv (α := α) J
  let hmp := (blockMeasurePreserving ν O J).symm
  change ⇑(Lp.compMeasurePreserving e.symm hmp
    (LpToLpRestrictCLM (ι → α) ℂ ℂ (Measure.pi fun _ : ι => ν) 2 (block O J) f)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (LpToLpRestrictCLM (ι → α) ℂ ℂ (Measure.pi fun _ : ι => ν) 2 (block O J) f) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp
      (LpToLpRestrictCLM_coeFn ℂ (block O J) f)] with yz h₁ h₂
  exact h₁.trans h₂

theorem norm_blockRestrict_sq (hO : MeasurableSet O) (J : Finset ι) (f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)) :
    ‖blockRestrict ν hO J f‖ ^ 2 = ∫ x in block O J, ‖f x‖ ^ 2 ∂(Measure.pi fun _ : ι => ν) := by
  let e := blockEquiv (α := α) J
  let hmp := (blockMeasurePreserving ν O J).symm
  change ‖Lp.compMeasurePreserving e.symm hmp
    (LpToLpRestrictCLM (ι → α) ℂ ℂ (Measure.pi fun _ : ι => ν) 2 (block O J) f)‖ ^ 2 = _
  rw [Lp.norm_compMeasurePreserving, ← integral_norm_sq_Lp]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (block O J) f] with x hx
  rw [hx]

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace α] in
lemma disjoint_block {J K : Finset ι} (h : J ≠ K) :
    Disjoint (block O J) (block O K) := by
  rw [Set.disjoint_left]
  intro x hxJ hxK
  apply h
  ext i
  exact (hxJ i).symm.trans (hxK i)

end ThermalCrystals.RegionBlocks
