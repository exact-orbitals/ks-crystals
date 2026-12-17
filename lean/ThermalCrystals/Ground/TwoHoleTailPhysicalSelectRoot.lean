import ThermalCrystals.Ground.TwoHoleTailPhysicalCropRows
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders

/-! Select one x-family before choosing the angular regularizer. -/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F Q (Lp K 2 μ) 3}

def PhysicalBasePads (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (top : ℕ) (u : Lp F 2 μ) (Mx : ℝ) : Prop :=
  ∀ (δ : ℝ) (j : ℕ), j ≤ top →
    Pays (fun t => χ j t * angularWeight 0 δ t) (J j).value
      (angularTail 0 (G.kinetic.compLp u)) Mx

/-- The family and all its rows and base payments are for the same
cropped column, for every regularization and every inner rung. -/
def PhysicalSelectedRoot (G : AngularChartDomain F Q (Lp K 2 μ) 3) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (Ncol top : ℕ) (r Z ζ C : ℝ) (act : Phys → Q → Q → ℂ)
    (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 μ) : Prop :=
  ∃ (Cr : ConormalChartColumns G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
    Cr.column [] = (List.range Ncol).foldl (fun w i => (outer i).crop w) u ∧
    (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act) ∧
    (∀ j ≤ top, (s j).Row (Cr.column [])) ∧
    ∀ Mx, PhysicalBasePads G J χ top u Mx → PhysicalBasePads G J χ top (Cr.column []) Mx

theorem physical_select_root [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (Ncol top : ℕ) {r t c Z ζ C : ℝ}
    (act : Phys → Q → Q → ℂ) (outer : ℕ → ConormalInteriorStep G)
    (u : Lp F 2 μ) (finite : HasFiniteConormalGraphs outer u)
    (cuts : PhysicalRootCutoffs top t c χ) (tr : t ≤ r)
    (each : ∀ j ≤ top, ∃ s : ConormalInteriorStep G,
      s.PhysicalReadout (J j) (ball 0 r) s.χ Z ζ C act ∧ s.Row u ∧ ∀ i, (outer i).Nested s) :
    PhysicalSelectedRoot G J χ Ncol top r Z ζ C act outer u := by
  classical
  let s := fun j => (each (min j top) (min_le_right _ _)).choose
  have spec (j : ℕ) (hj : j ≤ top) :
      (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
      (s j).Row u ∧ ∀ i, (outer i).Nested (s j) := by
    have h := (each (min j top) (min_le_right _ _)).choose_spec
    change (s j).PhysicalReadout (J (min j top)) (ball 0 r) (s j).χ Z ζ C act ∧
      (s j).Row u ∧ (∀ i, (outer i).Nested (s j)) at h
    rwa [min_eq_left hj] at h
  obtain ⟨fam, eq⟩ := finite Ncol
  have root : fam.columns.column [] = (List.range Ncol).foldl (fun w i => (outer i).crop w) u := eq
  refine ⟨fam.columns, s, root, fun j hj => (spec j hj).1, ?_, ?_⟩
  · intro j hj
    rw [root]
    have keep := (spec j hj).2.2
    have fold (idxs : List ℕ) (v : Lp F 2 μ) (h : (s j).Row v) :
        (s j).Row (idxs.foldl (fun w i => (outer i).crop w) v) := by
      induction idxs generalizing v with
      | nil => exact h
      | cons i tail ih => exact ih ((outer i).crop v) (row_crop (keep i) v h)
    exact fold _ _ (spec j hj).2.1
  · intro Mx base δ j hj
    obtain ⟨data, law, nested⟩ := spec j hj
    have supp (x : Phys) (hx : χ j ‖x‖ * angularWeight 0 δ ‖x‖ ≠ 0) : x ∈ (s j).U := by
      rw [data.region]
      apply mem_ball_zero_iff.mpr
      have small : ‖x‖ ≤ cuts.radius j :=
        le_of_not_gt fun h => hx (by rw [cuts.vanish j _ h, zero_mul])
      exact small.trans_lt ((cuts.inside j hj).trans_le tr)
    have pay := base δ j hj
    rw [← data.mask] at pay
    rw [root, ← data.mask]
    exact (physical_root_crop_transfer outer (s j) nested (List.range Ncol) u law
      (fun r => χ j r * angularWeight 0 δ r) supp pay).2

end ThermalCrystals.Ground.ColumnEngine
