module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Maps.Proper.Basic

/-! Measurable selection: a closed relation with nonempty sections and compact values contains the
graph of a measurable function. -/

@[expose] public noncomputable section
open Set MeasureTheory
namespace ThermalCrystals.Crowding

/-- Let `R ⊆ X × Y` be closed with `Y` compact metric, and let every section of `R` be nonempty.
Then there is a measurable `f` with `(x, f x) ∈ R` for all `x`. -/
theorem measurable_compact_selection {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (R : Set (X × Y))
    (hR : IsClosed R) (hne : ∀ x, ∃ y, (x,y) ∈ R) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ R := by
  classical
  obtain ⟨g,hg,honto⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let φ := g ∘ cantorSetHomeomorphNatToBool
  have hφ : Continuous φ := hg.comp cantorSetHomeomorphNatToBool.continuous
  have onto : Function.Surjective φ := honto.comp cantorSetHomeomorphNatToBool.surjective
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let E : Set (X × cantorSet) := (fun t : X × cantorSet => (t.1,φ t.2)) ⁻¹' R
  have closed : IsClosed E := hR.preimage (continuous_fst.prodMk (hφ.comp continuous_snd))
  have fiber (x : X) : ∃ z : cantorSet, (x,z) ∈ E ∧
      ∀ w : cantorSet, (x,w) ∈ E → (z:ℝ) ≤ (w:ℝ) := by
    let B := (fun w : cantorSet => (x,w)) ⁻¹' E
    have hB : IsClosed B := closed.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy⟩ := hne x
    obtain ⟨w,rfl⟩ := onto y
    obtain ⟨z,hz,hmin⟩ := hB.isCompact.exists_isMinOn (show B.Nonempty from ⟨w,hy⟩)
      continuous_subtype_val.continuousOn
    exact ⟨z,hz,fun w hw => hmin hw⟩
  choose z hz hmin using fiber
  have mz : Measurable (fun x => (z x : ℝ)) := by
    apply measurable_of_Iic
    intro b
    let D : Set (X × cantorSet) := E ∩ (fun t : X × cantorSet => (t.2:ℝ)) ⁻¹' Iic b
    have hD : IsClosed D := closed.inter (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd))
    have eqn : (fun x => (z x:ℝ)) ⁻¹' Iic b = Prod.fst '' D := by
      ext x
      constructor
      · intro hb
        exact ⟨(x,z x),⟨hz x,hb⟩,rfl⟩
      · rintro ⟨⟨x,w⟩,⟨hw,hb⟩,rfl⟩
        exact (hmin x w hw).trans hb
    rw [eqn]
    exact (isClosedMap_fst_of_compactSpace D hD).measurableSet
  exact ⟨φ ∘ z,hφ.measurable.comp mz.subtype_mk,hz⟩

end ThermalCrystals.Crowding
