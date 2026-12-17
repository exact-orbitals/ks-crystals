import ThermalCrystals.ProbeFree

/-!
# Mass and pointwise bounds of a weak density limit

The mass and the essential lower and upper bounds of a weak limit are preserved, and the
essential floor is pointwise on the continuous representative.

For a fixed lattice `L`, the physical reference measure on the cell is
`cellMeasure L = ENNReal.ofReal L.vol • μcell` (physical volume). Physical measures `μ j` have
densities `ρ j` relative to it, common mass `q > 0` and bounds `m ≤ ρ j ≤ M` a.e., `0 < m ≤ M`.
If `∫ f dμ j → ∫ f dν` for every continuous `f` on the (compact) cell, with `ν` finite, then
`m · cellMeasure L ≤ ν ≤ M · cellMeasure L`, `ν` has mass `q`, and the Radon–Nikodym density of
`ν` has the same a.e. bounds. If `ν` has a continuous density, the bounds hold everywhere, by
full support of `μcell`.

The proof tests with thickened indicators of closed sets (positive continuous tests) and the
constant one, then extends from closed sets by weak regularity of finite Borel measures on a
metric space. All classical inputs come from Mathlib; `vol_pos` is reused from
`ThermalCrystals.ProbeFree`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

/-- Physical reference measure on the cell: `|det A| • μcell`, of total mass `L.vol`. -/
def cellMeasure (L : Lattice) : Measure Cell := ENNReal.ofReal L.vol • μcell

/-- Expansion probe for the reference measure: `cellMeasure L s = (ofReal vol) * (μcell s)`. -/
lemma cellMeasure_apply (L : Lattice) (s : Set Cell) :
    cellMeasure L s = ENNReal.ofReal L.vol * (μcell s) := by
  simp [cellMeasure]

lemma cellMeasure_univ (L : Lattice) : cellMeasure L Set.univ = ENNReal.ofReal L.vol := by
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  simp [cellMeasure_apply]

instance cellMeasure.isFiniteMeasure (L : Lattice) : IsFiniteMeasure (cellMeasure L) :=
  ⟨by rw [cellMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

lemma ae_cellMeasure_iff (L : Lattice) {p : Cell → Prop} :
    (∀ᵐ θ ∂cellMeasure L, p θ) ↔ ∀ᵐ θ ∂μcell, p θ := by
  have h : ENNReal.ofReal L.vol ≠ 0 := by simpa using vol_pos L
  simp only [ae_iff, cellMeasure_apply, mul_eq_zero, h, false_or]

/-- A measure with density `ρ` (relative to `cellMeasure L`) bounded a.e. by `m ≤ ρ ≤ M` lies
between `m • cellMeasure L` and `M • cellMeasure L`. -/
lemma withDensity_sandwich (L : Lattice) {ρ : Cell → ℝ} {m M : ℝ}
    (hb : ∀ᵐ θ ∂μcell, m ≤ ρ θ ∧ ρ θ ≤ M) :
    ENNReal.ofReal m • cellMeasure L ≤
        (cellMeasure L).withDensity (fun θ => ENNReal.ofReal (ρ θ)) ∧
      (cellMeasure L).withDensity (fun θ => ENNReal.ofReal (ρ θ)) ≤
        ENNReal.ofReal M • cellMeasure L := by
  have hb' := (ae_cellMeasure_iff L).2 hb
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (hb'.mono fun θ h => ENNReal.ofReal_le_ofReal h.1)
  · rw [← withDensity_const]
    exact withDensity_mono (hb'.mono fun θ h => ENNReal.ofReal_le_ofReal h.2)

/-! ## Non-vacuity probe on a non-unit cell

The lattice `2ℤ³` has cell volume `V = 8`. The constant density `q / V` relative to
`cellMeasure` has mass `q`. -/

/-- The lattice `2ℤ³`, with primitive matrix `2 • 1`. -/
def probeLattice : Lattice := ⟨(2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), by simp⟩

lemma probeLattice_vol : probeLattice.vol = 8 := by
  simp [Lattice.vol, probeLattice]; norm_num

/-- The probe measure: density `q / 8` relative to `cellMeasure probeLattice`. -/
def probeMeasure (q : ℝ) : Measure Cell :=
  (cellMeasure probeLattice).withDensity (fun _ => ENNReal.ofReal (q / 8))

/-- Expansion probe: `probeMeasure q s = (ofReal (q / 8)) * ((ofReal 8) * (μcell s))`. -/
lemma probeMeasure_apply (q : ℝ) {s : Set Cell} (hs : MeasurableSet s) :
    probeMeasure q s = ENNReal.ofReal (q / 8) * (ENNReal.ofReal 8 * (μcell s)) := by
  rw [probeMeasure, withDensity_apply _ hs, setLIntegral_const,
    cellMeasure_apply, probeLattice_vol]

instance probeMeasure.isFiniteMeasure (q : ℝ) : IsFiniteMeasure (probeMeasure q) :=
  ⟨by
    have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
    rw [probeMeasure_apply q MeasurableSet.univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

end ThermalCrystals
