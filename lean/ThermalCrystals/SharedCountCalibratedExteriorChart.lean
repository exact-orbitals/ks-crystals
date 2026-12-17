import ThermalCrystals.SharedCountCalibratedEntropy

/-!
# The exterior and trial side of the calibrated product chart

Fields of `CalibratedProductChart` that concern the trial operator and the
exterior marginal.

* `CalibratedWindow.cap_of_count`: a vector whose support has exactly `n`
  electrons inside the collar sphere and which carries postselected weight
  has `n < 2AK`. Only the accepted-list property of the gate (`w.lists`) and
  the diagonal of the postselected operator enter. The hypothesis is a.e.
  support on a fixed inside count, so it covers both a labelled region block
  `J` (count `|J|`) and its antisymmetrization (which lives on the union of
  the blocks of the same size).
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice}

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- The gate vanishes at every configuration with at least `2AK` electrons in
the collar sphere (first clause of `w.lists`). -/
theorem gate_eq_zero_of_count (x : SectorConfig w.D.N)
    (hn : 2 * (w.D.A * w.D.K) ≤ ((radialCoreLabels (radialCoreBall w.D.S w.D.z w.D.t) x).card : ℝ)) :
    w.D.gate x = 0 := by
  classical
  by_contra hg
  set s := radialCoreLabels (radialCoreBall w.D.S w.D.z w.D.t) x
  let ι : Fin s.card ↪ Fin w.D.N := (s.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ i, (x (ι i)).1 ∈ radialCoreBall w.D.S w.D.z w.D.t := by
    intro i
    have h : ι i ∈ s := s.orderEmbOfFin_mem rfl i
    simp only [s, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have := (w.lists x hg ι hι).1
  linarith

/-- **`cap` for a vector of fixed inside count.** If `u` is supported (a.e.)
on configurations with exactly `n` electrons in the collar sphere and carries
postselected weight, then `n < 2AK`. -/
theorem cap_of_count {n : ℕ} (u : SpaceSpinL2 w.D.S w.D.N)
    (hu : ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, u x ≠ 0 →
      (radialCoreLabels (radialCoreBall w.D.S w.D.z w.D.t) x).card = n)
    (hT : (inner ℂ u (w.D.T u)).re ≠ 0) : (n:ℝ) < 2 * (w.D.A * w.D.K) := by
  by_contra hn
  rw [not_lt] at hn
  apply hT
  have data := w.D.B.radialSelectedOperator_data w.D.gate w.D.gate.continuous.measurable w.D.gate_le w.hp
  rw [show w.D.T = w.D.B.radialSelectedOperator w.D.gate w.D.gate.continuous.measurable w.D.gate_le from rfl,
    data.2.2 u]
  have zero : ∀ m, inner ℂ (w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le m) u = 0 := by
    intro m
    have coeff : ⇑(w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le m)
        =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.gate x:ℂ) * w.D.B.ψ m x :=
      MemLp.coeFn_toLp _
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeff, hu] with x hx hux
    rw [hx]
    by_cases h0 : u x = 0
    · simp [h0]
    · have hc := hux h0
      have hg : w.D.gate x = 0 := w.gate_eq_zero_of_count x (by rw [hc]; exact hn)
      simp [hg]
  simp [zero]

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
