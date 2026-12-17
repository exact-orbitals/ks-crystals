import ThermalCrystals.OperatorLayerDecay
import ThermalCrystals.OperatorLayerMass

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.OperatorLayerBounds
open DensityMatrix OperatorLayerDecay OperatorLayerMass

/-- Uniform j^(-5/3) occupation decay on every kinetic sublevel, with j+1 including
the first eigenvalue. The constant is independent of the fibre in the zone. -/
theorem uniform_occupation_decay (L : Lattice) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ K → Antitone γ.n → ∀ j : ℕ,
        γ.n j ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := occupation_decay L
  obtain ⟨A, _, htrace⟩ := trace_le_kinetic L
  refine ⟨C * max (A + 2 * K) 0, mul_nonneg hC (le_max_right _ _), ?_⟩
  intro κ hκ γ hT hK hn j
  have hm : γ.trace + γ.kineticEnergy L κ hT ≤ max (A + 2 * K) 0 := by
    have ht := htrace κ hκ γ hT
    exact (by linarith : γ.trace + γ.kineticEnergy L κ hT ≤ A + 2 * K).trans (le_max_left _ _)
  exact (hdec κ hκ γ hT hn j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hC) (Real.rpow_nonneg (by positivity) _))

/-- Kinetic energy sublevel bounds are preserved by trace-norm convergence. This is
the real finite-energy form of the extended Fatou lower semicontinuity theorem. -/
theorem kinetic_sublevel_limit {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (L : Lattice) (κ : Fin 3 → ℝ) (K : ℝ)
    (hT : ∀ k, (γ k).FiniteKinetic L κ)
    (hK : ∀ k, (γ k).kineticEnergy L κ (hT k) ≤ K)
    (hconv : Tendsto (fun k => (γ k).traceFunctional) atTop (𝓝 η.traceFunctional)) :
    ∃ hTη : η.FiniteKinetic L κ, η.kineticEnergy L κ hTη ≤ K := by
  have hK0 : 0 ≤ K := (ENNReal.toReal_nonneg).trans (hK 0)
  have hE (k : ℕ) : (γ k).kineticENN L κ ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal (hT k).ne]
    exact ENNReal.ofReal_le_ofReal (hK k)
  have hf := kineticENN_liminf hconv L κ
  have hb : liminf (fun k => (γ k).kineticENN L κ) atTop ≤ ENNReal.ofReal K :=
    liminf_le_of_frequently_le (Frequently.of_forall hE)
  have hη := hf.trans hb
  have hTη : η.FiniteKinetic L κ := hη.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hTη, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη
  simpa only [kineticEnergy, ENNReal.toReal_ofReal hK0] using hh

end ThermalCrystals.OperatorLayerBounds
