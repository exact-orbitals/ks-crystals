module

public import ThermalCrystals.GibbsCellMass
public import ThermalCrystals.GibbsNonvacuity.CoulombKato

/-!
# Density limits exist

Measures of the same mass on a compact metrizable space have a weakly convergent subsequence.
Gibbs states exist on every supercell, and their folded densities have mass `q`, so every sequence
of supercells has a subsequence along which the densities converge. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Interacting

/-- A sequence of measures of the same positive mass on a compact metrizable space has a
subsequence that converges against every continuous function. -/
theorem measure_tendsto_subseq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ j, μ j Set.univ = ENNReal.ofReal c) :
    ∃ (φ : ℕ → ℕ) (ν : Measure X) (_ : IsFiniteMeasure ν),
      StrictMono φ ∧ ν Set.univ = ENNReal.ofReal c ∧
      ∀ f : C(X, ℝ), Tendsto (fun j => ∫ θ, f θ ∂μ (φ j)) atTop (𝓝 (∫ θ, f θ ∂ν)) := by
  have hprob (j : ℕ) : IsProbabilityMeasure (ENNReal.ofReal c⁻¹ • μ j) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, hmass j, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  let P : ℕ → ProbabilityMeasure X := fun j => ⟨ENNReal.ofReal c⁻¹ • μ j, hprob j⟩
  obtain ⟨P₀, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq P
  let ν : Measure X := ENNReal.ofReal c • (P₀ : Measure X)
  have hν_mass : ν Set.univ = ENNReal.ofReal c := by
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_mass]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨φ, ν, hν_fin, hφ, hν_mass, fun f => ?_⟩
  let fb := BoundedContinuousFunction.mkOfCompact f
  have hfb := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fb).const_mul c
  have h_lhs (j : ℕ) :
      c * ∫ θ, fb θ ∂((P (φ j) : ProbabilityMeasure X) : Measure X) =
        ∫ θ, f θ ∂μ (φ j) := by
    change c * ∫ θ, f θ ∂(ENNReal.ofReal c⁻¹ • μ (φ j)) = ∫ θ, f θ ∂μ (φ j)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have h_rhs : c * ∫ θ, fb θ ∂(P₀ : Measure X) = ∫ θ, f θ ∂ν := by
    change c * ∫ θ, f θ ∂(P₀ : Measure X) = ∫ θ, f θ ∂(ENNReal.ofReal c • (P₀ : Measure X))
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  simpa only [Function.comp_apply, h_lhs, h_rhs] using hfb

/-- **A density limit exists** for every neutral motif, every `β > 0` and every choice of free or
fixed numbers of electrons of each spin. -/
theorem exists_gibbsLimit {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)) : ∃ ν : Measure Cell, IsGibbsLimit M β t ν := by
  choose B trace using fun j : ℕ =>
    GibbsNonvacuity.exists_gibbsCell M (j + 1) (Nat.le_add_left 1 j) hβ (t (j + 1))
  obtain ⟨φ, ν, hν, hφ, -, weak⟩ := measure_tendsto_subseq (fun j => (B j).primitiveMeasure)
    (Nat.cast_pos.mpr M.q_pos) fun j => (B j).mass.trans (ENNReal.ofReal_natCast _).symm
  exact ⟨ν, hν, fun j => φ j + 1, fun j => Nat.le_add_left 1 (φ j), fun j => B (φ j),
    (hφ.add_const 1).tendsto_atTop, fun j => trace (φ j), weak⟩

end ThermalCrystals.Interacting
