import ThermalCrystals.Ground.OneHoleJetTailPadShell
import ThermalCrystals.Ground.OneHoleJetIncrementSplitAngular

/-! # Measurability of the tail piece

The increment rep is continuous in the displacement and the column multiplier is a bounded
bilinear map, so the tail piece `x ↦ rep_x · τ(x)` is strongly measurable whenever the
pointwise tail `τ` is. The pointwise tail of the masked chart column is strongly measurable.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open ColumnEngine GateKinetic

variable {S : Lattice} {n : ℕ}

theorem columnMult_add_col (g : Rep n) (v w : ColumnSpace S n) :
    columnMult S g (v + w) = columnMult S g v + columnMult S g w := by
  have h := columnMult_sub_col (S := S) g (v + w) w
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem columnMult_real_smul_col (g : Rep n) (c : ℝ) (v : ColumnSpace S n) :
    columnMult S g (c • v) = c • columnMult S g v := by
  apply Lp.ext
  filter_upwards [columnMult_ae g (c • v), columnMult_ae g v, Lp.coeFn_smul c v,
    Lp.coeFn_smul c (columnMult S g v)] with p h1 h2 h3 h4
  rw [h1, h4, h3, Pi.smul_apply, Pi.smul_apply, h2]
  simp only [Complex.real_smul]
  ring

/-- The column multiplier is a bounded real bilinear map of the rep and the column. -/
theorem isBoundedBilinearMap_columnMult :
    IsBoundedBilinearMap ℝ (fun p : Rep n × ColumnSpace S n => columnMult S p.1 p.2) where
  add_left g h v := columnMult_add_rep g h v
  smul_left c g v := columnMult_smul_rep c g v
  add_right g v w := columnMult_add_col g v w
  smul_right c g v := columnMult_real_smul_col g c v
  bound := ⟨1, one_pos, fun g v => by rw [one_mul]; exact norm_columnMult_le_rep g v⟩

/-- **Strong measurability of a rep-multiplied column.** -/
theorem stronglyMeasurable_columnMult {rep : Phys → Rep n} (hrep : Continuous rep)
    {τ : Phys → ColumnSpace S n} (hτ : StronglyMeasurable τ) :
    StronglyMeasurable fun x => columnMult S (rep x) (τ x) := by
  -- Elaborate the composition without the expected type, so that unification never tries to
  -- split `columnMult S (rep x) (τ x)` as `?g (?f x)` and unfold `columnMult`.
  have h := (isBoundedBilinearMap_columnMult (S := S) (n := n)).continuous.comp_stronglyMeasurable
    (hrep.stronglyMeasurable.prodMk hτ)
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pointwise tail of a strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_pointwiseTail (k : ℕ) {w : Phys → H} (hw : StronglyMeasurable w) :
    StronglyMeasurable (pointwiseTail k w) := by
  have : pointwiseTail k w = fun x => w x - ∑ d ∈ Finset.range k, partialWave d w x := rfl
  rw [this]
  refine hw.sub ?_
  have hs : StronglyMeasurable (∑ d ∈ Finset.range k, partialWave d w) :=
    Finset.stronglyMeasurable_sum _ fun d _ => stronglyMeasurable_partialWave d hw
  convert hs using 1
  funext x
  simp

end ThermalCrystals.Ground
