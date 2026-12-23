module

public import ThermalCrystals.BasicFacts

/-!
# Smooth functions on the cell

Sums and products of smooth functions are smooth. A smooth function on the cell is continuous and
bounded. -/

open Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace ThermalCrystals

/-- Addition of smooth cell functions, in any real normed vector space. -/
theorem isSmoothCell_add {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f g : Cell → β} (hf : IsSmoothCell f) (hg : IsSmoothCell g) :
    IsSmoothCell fun θ => f θ + g θ := by
  unfold IsSmoothCell at *
  exact hf.add hg

/-- Multiplication of smooth cell functions in a real normed algebra. -/
theorem isSmoothCell_mul {β : Type*} [NormedRing β] [NormedAlgebra ℝ β]
    {f g : Cell → β} (hf : IsSmoothCell f) (hg : IsSmoothCell g) :
    IsSmoothCell fun θ => f θ * g θ := by
  unfold IsSmoothCell at *
  exact hf.mul hg

/-- Scalar multiplication of smooth cell functions. -/
theorem isSmoothCell_smul {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {c : Cell → ℝ} {f : Cell → β} (hc : IsSmoothCell c) (hf : IsSmoothCell f) :
    IsSmoothCell fun θ => c θ • f θ := by
  unfold IsSmoothCell at *
  exact hc.smul hf

/-- A smooth function on the cell is continuous, because its lift to `ℝ³` is. -/
theorem continuous_of_isSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : Cell → β} (hf : IsSmoothCell f) : Continuous f := by
  let q : (Fin 3 → ℝ) → Cell := fun y i => (y i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := by
    change IsOpenQuotientMap (Pi.map fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle))
    exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  apply hq.isQuotientMap.continuous_iff.mpr
  exact hf.continuous

/-- A smooth function on the cell is bounded, because the cell is compact. -/
theorem bounded_of_isSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : Cell → β} (hf : IsSmoothCell f) : ∃ M, ∀ θ, ‖f θ‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_isSmoothCell hf).continuousOn
  exact ⟨M, fun θ => hM θ (Set.mem_univ θ)⟩

end ThermalCrystals
