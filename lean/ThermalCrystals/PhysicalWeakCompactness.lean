import ThermalCrystals.GibbsCellMass
import ThermalCrystals.GibbsNonvacuity.CoulombKato

/-! # Weak-* compactness and nonvacuity of primitive-cell Gibbs limits

Measures on the compact metrizable primitive cell `Cell` with a common positive finite mass
normalize to probability measures, where sequential weak-* compactness extracts a convergent
subsequence against all continuous real tests and restores the common mass in the limit.

Combining this compactness step with the finite-supercell canonical Coulomb Gibbs construction
(`GibbsNonvacuity.exists_gibbsCell`) and the exact neutral primitive-cell mass identity
(`GibbsCell.mass`) proves nonvacuity of `IsGibbsLimit` for every neutral motif and every
positive inverse temperature, along any prescribed strictly increasing supercell size sequence
and spin-trace sector sequence.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-- Any sequence of Borel measures on `Cell` with a common positive finite total mass
has a strictly monotone subsequence converging against every continuous real test function
on `Cell` to a finite Borel measure of the same total mass. -/
theorem cell_measure_tendsto_subseq (μ : ℕ → Measure Cell) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ j, μ j Set.univ = ENNReal.ofReal c) :
    ∃ (φ : ℕ → ℕ) (ν : Measure Cell) (_ : IsFiniteMeasure ν),
      StrictMono φ ∧ ν Set.univ = ENNReal.ofReal c ∧
      ∀ f : C(Cell, ℝ), Tendsto (fun j => ∫ θ, f θ ∂μ (φ j)) atTop (𝓝 (∫ θ, f θ ∂ν)) := by
  have hprob (j : ℕ) : IsProbabilityMeasure (ENNReal.ofReal c⁻¹ • μ j) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, hmass j, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  let P : ℕ → ProbabilityMeasure Cell := fun j => ⟨ENNReal.ofReal c⁻¹ • μ j, hprob j⟩
  obtain ⟨P₀, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq P
  let ν : Measure Cell := ENNReal.ofReal c • (P₀ : Measure Cell)
  have hν_mass : ν Set.univ = ENNReal.ofReal c := by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_mass]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨φ, ν, hν_fin, hφ, hν_mass, fun f => ?_⟩
  let fb := BoundedContinuousFunction.mkOfCompact f
  have hfb := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fb).const_mul c
  have h_lhs (j : ℕ) :
      c * ∫ θ, fb θ ∂((P (φ j) : ProbabilityMeasure Cell) : Measure Cell) =
        ∫ θ, f θ ∂μ (φ j) := by
    change c * ∫ θ, f θ ∂(ENNReal.ofReal c⁻¹ • μ (φ j)) = ∫ θ, f θ ∂μ (φ j)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have h_rhs : c * ∫ θ, fb θ ∂(P₀ : Measure Cell) = ∫ θ, f θ ∂ν := by
    change c * ∫ θ, f θ ∂(P₀ : Measure Cell) = ∫ θ, f θ ∂(ENNReal.ofReal c • (P₀ : Measure Cell))
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  simpa only [Function.comp_apply, h_lhs, h_rhs] using hfb

/-- Along any strictly increasing sequence of positive supercell sizes and any prescribed
sequence of spin-trace sectors, finite-volume canonical Gibbs states exist and have a
strictly monotone subsequence whose folded primitive-cell measures converge weakly against
all continuous tests to a finite measure on `Cell`. -/
theorem exists_gibbsLimit_of_seq {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (l₀ : ℕ → ℕ) (hl₀ : ∀ j, 1 ≤ l₀ j) (hmono : StrictMono l₀)
    (t : ∀ j, SpinTrace (M.q * (l₀ j) ^ 3)) :
    ∃ (ν : Measure Cell) (_ : IsFiniteMeasure ν) (φ : ℕ → ℕ)
      (B : ∀ j, GibbsCell M β (l₀ (φ j)) (hl₀ (φ j))),
      StrictMono φ ∧ StrictMono (fun j => l₀ (φ j)) ∧
      (∀ j, (B j).trace = t (φ j)) ∧
      ∀ f : C(Cell, ℝ),
        Tendsto (fun j => ∫ θ, f θ ∂(B j).primitiveMeasure) atTop (𝓝 (∫ θ, f θ ∂ν)) := by
  choose B₀ hB₀ using fun j => GibbsNonvacuity.exists_gibbsCell M (l₀ j) (hl₀ j) hβ (t j)
  have hq : 0 < (M.q : ℝ) := Nat.cast_pos.mpr M.q_pos
  have hmass (j : ℕ) : (B₀ j).primitiveMeasure Set.univ = ENNReal.ofReal (M.q : ℝ) := by
    rw [(B₀ j).mass, ENNReal.ofReal_natCast]
  obtain ⟨φ, ν, hν, hφ, _, hweak⟩ :=
    cell_measure_tendsto_subseq (fun j => (B₀ j).primitiveMeasure) hq hmass
  exact ⟨ν, hν, φ, fun j => B₀ (φ j), hφ, hmono.comp hφ, fun j => hB₀ (φ j), hweak⟩

/-- For any strictly increasing sequence of positive supercell sizes and any sequence of
spin-trace sectors, there exists a finite primitive-cell Gibbs limit measure extracted
from states in those sectors. -/
theorem exists_gibbsLimit_with_trace {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (l₀ : ℕ → ℕ) (hl₀ : ∀ j, 1 ≤ l₀ j) (hmono : StrictMono l₀)
    (t : ∀ j, SpinTrace (M.q * (l₀ j) ^ 3)) :
    ∃ (ν : Measure Cell) (_ : IsFiniteMeasure ν), IsGibbsLimit M β ν := by
  obtain ⟨ν, hν, φ, B, _, hmono', _, hweak⟩ := exists_gibbsLimit_of_seq M hβ l₀ hl₀ hmono t
  exact ⟨ν, hν, ⟨fun j => l₀ (φ j), fun j => hl₀ (φ j), B, hmono', hweak⟩⟩

/-- Nonvacuity of `IsGibbsLimit`: for every neutral motif and every positive inverse
temperature `β > 0`, there exists a finite Borel measure on `Cell` arising as a
thermodynamic weak-* limit of finite-supercell canonical Gibbs states. -/
theorem exists_gibbsLimit {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    ∃ (ν : Measure Cell) (_ : IsFiniteMeasure ν), IsGibbsLimit M β ν :=
  exists_gibbsLimit_with_trace M hβ (fun j => j + 1) (fun j => Nat.succ_le_succ (Nat.zero_le j))
    (strictMono_id.add_const 1) (fun _ => SpinTrace.full)

end ThermalCrystals.PhysicalBoundary
