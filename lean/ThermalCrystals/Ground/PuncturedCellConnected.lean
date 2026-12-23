module

public import ThermalCrystals.SupercellGeometry
public import Mathlib.Analysis.Normed.Module.Connected
public import ThermalCrystals.CellCoordinates

/-! # The torus without finitely many points is connected

The complement of finitely many points in the three-dimensional torus is connected. A property that
is open and closed there therefore holds at every point as soon as it holds at one. -/

@[expose] public section

open Set Topology

namespace ThermalCrystals.Ground

private lemma countable_toCell_fiber (c : Cell) :
    (toCell ⁻¹' {c}).Countable := by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (c i)
  let lift : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun n i => a i + n i
  apply (countable_range lift).mono
  intro x hx
  have hxc : toCell x = c := hx
  have hn (i : Fin 3) : ∃ n : ℤ, n • (1 : ℝ) = x i - a i := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub]
    exact sub_eq_zero.mpr ((congrFun hxc i).trans (ha i).symm)
  choose n hn using hn
  refine ⟨n, ?_⟩
  ext i
  simp only [lift]
  have hni : (n i : ℝ) = x i - a i := by simpa using hn i
  linarith

lemma countable_toCell_preimage {F : Set Cell} (hF : F.Finite) :
    (toCell ⁻¹' F).Countable := by
  have heq : toCell ⁻¹' F = ⋃ c ∈ F, toCell ⁻¹' {c} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨toCell x, hx, rfl⟩
    · rintro ⟨c, hc, hxc⟩
      simpa [hxc] using hc
  rw [heq]
  exact hF.countable.biUnion fun c _ => countable_toCell_fiber c

/-- The standard three-torus with finitely many points removed is connected. -/
theorem punctured_cell_isConnected {F : Set Cell} (hF : F.Finite) :
    IsConnected Fᶜ := by
  have hsource : IsConnected (toCell ⁻¹' F)ᶜ :=
    (countable_toCell_preimage hF).isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank]
      simp)
  have hcontinuous : Continuous toCell := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have himage := hsource.image toCell hcontinuous.continuousOn
  have heq : toCell '' (toCell ⁻¹' F)ᶜ = Fᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := toCell_surjective y
      exact ⟨x, hy, rfl⟩
  rwa [heq] at himage

/-- An open-and-closed property on the finitely punctured three-torus propagates
from one point to every point. -/
theorem forall_of_isClopen_of_finite_compl {F : Set Cell} (hF : F.Finite) {P : Cell → Prop}
    (hopen : IsOpen {p : {x : Cell // x ∉ F} | P p.1})
    (hclosed : IsClosed {p : {x : Cell // x ∉ F} | P p.1})
    {x : Cell} (hxF : x ∈ Fᶜ) (hx : P x) {y : Cell} (hyF : y ∈ Fᶜ) : P y := by
  have : ConnectedSpace {x : Cell // x ∉ F} :=
    isConnected_iff_connectedSpace.mp (punctured_cell_isConnected hF)
  have hset : {p : {x : Cell // x ∉ F} | P p.1} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨x, hxF⟩, hx⟩
  have hy : (⟨y, hyF⟩ : {x : Cell // x ∉ F}) ∈ {p | P p.1} := by
    rw [hset]
    exact mem_univ _
  exact hy

end ThermalCrystals.Ground
