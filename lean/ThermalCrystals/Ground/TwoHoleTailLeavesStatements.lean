import ThermalCrystals.Ground.GenericConormalWeak

/-!
# Mathlib-level leaves for the 2B (`twoHole_conormal_tail_2B_statement`) export

The 2B induction works with `x ↦ L²_y`-valued square-integrable columns
(`Lp (Lp B 2 volume) 2 volume` on `Phys`). The 2B statement reads its words as joint
functions `u : Phys × Phys → B`. These two leaves move between the two forms.

* `JointRepresentative`: every element of `L²(Phys; L²(Phys; B))` has a strongly measurable joint
  representative in `L²(Phys × Phys; B)` whose `x`-slices are its values.
* `ConormalSlice`: an `L²_y`-valued conormal weak derivative in `x` on an open set holds on almost
  every `y`-slice of the joint representatives.
-/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

universe u

/-- **`JointRepresentative`: joint representatives of `L²(Phys; L²(Phys; B))`.** -/
def jointRepresentative_uncurry_statement : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B]
    (q : Lp (Lp B 2 (volume : Measure Phys)) 2 (volume : Measure Phys)),
    ∃ v : Phys × Phys → B, StronglyMeasurable v ∧
      MemLp v 2 (volume : Measure (Phys × Phys)) ∧
      ∀ᵐ x ∂(volume : Measure Phys), ⇑(q x) =ᵐ[volume] fun y => v (x, y)

/-- **`ConormalSlice`: slicing an `L²_y`-valued conormal weak derivative.** If `U, W` are
`L²(Phys; L²(Phys; B))` columns with joint representatives `u, w`, and
`W` is the `V`-conormal weak derivative of `U` on the open set `Ω` (as `L²_y`-valued
functions of `x`), then for almost every `y` the slice `w(·, y)` is the `V`-conormal weak
derivative of `u(·, y)` on `Ω`. -/
def conormalSlice_slice_weakDeriv_statement : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B]
    (V : ColumnEngine.ConormalGenerator) (Ω : Set Phys), IsOpen Ω →
    ∀ (U W : Lp (Lp B 2 (volume : Measure Phys)) 2 (volume : Measure Phys))
      (u w : Phys × Phys → B),
      MemLp u 2 (volume : Measure (Phys × Phys)) →
      MemLp w 2 (volume : Measure (Phys × Phys)) →
      (∀ᵐ x ∂(volume : Measure Phys), ⇑(U x) =ᵐ[volume] fun y => u (x, y)) →
      (∀ᵐ x ∂(volume : Measure Phys), ⇑(W x) =ᵐ[volume] fun y => w (x, y)) →
      V.WeakDerivativeOn Ω (fun x => U x) (fun x => W x) →
      ∀ᵐ y ∂(volume : Measure Phys),
        V.WeakDerivativeOn Ω (fun x => u (x, y)) (fun x => w (x, y))

end ThermalCrystals.Ground
