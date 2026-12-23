module

public import ThermalCrystals.CountCalibratedEntropy

/-! # The largest inside count of the postselected state

A vector that is supported on configurations with exactly `n` electrons in the ball and has weight
in the postselected state satisfies `n < 2AK`. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Interacting

variable {Λ : Lattice}

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- The cutoff vanishes at every configuration with at least `2AK` electrons in the ball. -/
theorem cutoff_eq_zero_of_count (x : SectorConfig w.D.N)
    (hn : 2 * (w.D.A * w.D.K) ≤ ((radialCoreLabels (torusBall w.D.S w.D.z w.D.t) x).card : ℝ)) :
    w.D.cutoff x = 0 := by
  classical
  by_contra hg
  set s := radialCoreLabels (torusBall w.D.S w.D.z w.D.t) x
  let ι : Fin s.card ↪ Fin w.D.N := (s.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ i, (x (ι i)).1 ∈ torusBall w.D.S w.D.z w.D.t := by
    intro i
    have h : ι i ∈ s := s.orderEmbOfFin_mem rfl i
    simp only [s, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have := (w.lists x hg ι hι).1
  linarith

/-- If `u` is supported on configurations with exactly `n` electrons in the ball and has weight in
the postselected state, then `n < 2AK`. -/
theorem cap_of_count {n : ℕ} (u : SpaceSpinL2 w.D.S w.D.N)
    (hu : ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, u x ≠ 0 →
      (radialCoreLabels (torusBall w.D.S w.D.z w.D.t) x).card = n)
    (hT : (inner ℂ u (w.D.T u)).re ≠ 0) : (n:ℝ) < 2 * (w.D.A * w.D.K) := by
  by_contra hn
  rw [not_lt] at hn
  apply hT
  have data := w.D.B.radialSelectedOperator_data w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le w.hp
  rw [show w.D.T = w.D.B.radialSelectedOperator w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le from rfl,
    data.2.2 u]
  have zero : ∀ m, inner ℂ (w.D.B.radialTruncatedEigenfunction w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le m) u = 0 := by
    intro m
    have coeff : ⇑(w.D.B.radialTruncatedEigenfunction w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le m)
        =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.cutoff x:ℂ) * w.D.B.ψ m x :=
      MemLp.coeFn_toLp _
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeff, hu] with x hx hux
    rw [hx]
    by_cases h0 : u x = 0
    · simp [h0]
    · have hc := hux h0
      have hg : w.D.cutoff x = 0 := w.cutoff_eq_zero_of_count x (by rw [hc]; exact hn)
      simp [hg]
  simp [zero]

end CalibratedWindow

end ThermalCrystals.Interacting
