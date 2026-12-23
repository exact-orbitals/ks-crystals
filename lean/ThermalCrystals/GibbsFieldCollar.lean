module

public import ThermalCrystals.Uniqueness.CellIntegrals
public import ThermalCrystals.SupercellGeometry

/-! Integrals of a primitive-periodic function over a compact set, compared with its average over
a supercell. -/

@[expose] public noncomputable section
open Set MeasureTheory
namespace ThermalCrystals.Interacting

/-- For a compact set `O` there is a number `K` such that, for every nonnegative
primitive-periodic function and every translate of `O`, the integral over the translate is at most
`K` times the integral per primitive cell. The number `K` does not depend on the supercell. -/
theorem primitive_field_collar (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ l (hl : 1 ≤ l) (F : Cell → ℝ), Measurable F → Integrable F μcell →
      (∀ θ, 0 ≤ F θ) → ∀ b : Cell,
      (∫ v in O, F (Λ.lift id v + b)) ≤
        (K : ℝ) * ((∫ v in supercellRegion Λ l hl, Λ.lift F v) / (l : ℝ)^3) := by
  obtain ⟨s, hs⟩ := Uniqueness.compact_subset_cells Λ hO
  refine ⟨s.card, fun l hl F hm hi hn b => ?_⟩
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let f := fun θ => F (θ + b)
  have hf : Integrable f μcell := (measurePreserving_add_right μcell b).integrable_comp_emb
    (Homeomorph.addRight b).measurableEmbedding |>.2 hi
  have bound := (Uniqueness.integral_lift_cover_le Λ s hs (hm.comp (measurable_id.add measurable_const))
    hf (fun θ => hn (θ+b))).2
  have mean : (∫ θ, f θ ∂μcell) = ∫ θ, F θ ∂μcell := integral_add_right_eq_self F b
  change (∫ v in O, F (Λ.lift id v + b)) ≤ (s.card : ℝ)*Λ.vol*(∫ θ, f θ ∂μcell) at bound
  rw [mean] at bound
  rw [primitive_cover_integral Λ l hl hi]
  have hnz : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  convert bound using 1
  field_simp

end ThermalCrystals.Interacting
