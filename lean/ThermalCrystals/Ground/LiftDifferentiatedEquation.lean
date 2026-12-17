import ThermalCrystals.Ground.LiftWeightedLocalized

/-! # Differentiating the original energy equation in a lifted coordinate -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The energy equation at the next word follows by testing the preceding equation
backwards. All weak gradients in the premises are preceding levels or source data. -/
theorem differentiate_energy_equation (I : F →L[ℝ] H) (P : F →L[ℝ] V) (w : energyGraph n I)
    (dw : Fin n → energyGraph n I)
    (row : HasHilbertWeakGradientN (energyTransverse I w) (fun j => energyTransverse I (dw j)))
    (kin : ∀ a, HasHilbertWeakGradientN (energyGradient I a w) (fun j => energyGradient I a (dw j)))
    (G : Column n H) (dG : Fin n → Column n H) (g : HasHilbertWeakGradientN G (fun j => dG j))
    (S : Column n V) (dS : Fin n → Column n V) (s : HasHilbertWeakGradientN S (fun j => dS j))
    (equation : ∀ θ : energyGraph n I, inner ℝ w θ = inner ℝ G (energyValue I θ) +
      inner ℝ S (P.compLpL 2 volume (energyTransverse I θ))) (i : Fin n) (θ : energyGraph n I) :
    inner ℝ (dw i) θ = inner ℝ (dG i) (energyValue I θ) +
      inner ℝ (dS i) (P.compLpL 2 volume (energyTransverse I θ)) := by
  let e := EuclideanSpace.single i (1:ℝ)
  have eq (h : ℝ) : inner ℝ (energyDifference I e h w) θ =
      inner ℝ (difference e h G) (energyValue I θ) +
      inner ℝ (difference e h S) (P.compLpL 2 volume (energyTransverse I θ)) := by
    rw [energyDifference_adjoint,equation,energyDifference_value,energyDifference_transverse,difference_fiber,
      difference_adjoint e h G,difference_adjoint e h S]
    ring
  have tr := Filter.Tendsto.inner (𝕜 := ℝ) (difference_tendsto _ _ row i)
    (tendsto_const_nhds (x := energyTransverse I θ))
  have each (a : Fin n) := Filter.Tendsto.inner (𝕜 := ℝ) (difference_tendsto _ _ (kin a) i)
    (tendsto_const_nhds (x := energyGradient I a θ))
  have lhs : Tendsto (fun h : ℝ => inner ℝ (energyDifference I e h w) θ) (𝓝[≠] 0) (𝓝 (inner ℝ (dw i) θ)) := by
    simp only [energy_inner I (dw i) θ,energy_inner I (energyDifference I e _ w) θ,
      energyDifference_transverse,energyDifference_gradient]
    exact tr.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => each a))
  have rhs := (Filter.Tendsto.inner (𝕜 := ℝ) (difference_tendsto G dG g i)
    (tendsto_const_nhds (x := energyValue I θ))).add
      (Filter.Tendsto.inner (𝕜 := ℝ) (difference_tendsto S dS s i)
        (tendsto_const_nhds (x := P.compLpL 2 volume (energyTransverse I θ))))
  exact tendsto_nhds_unique (lhs.congr eq) rhs

end ThermalCrystals.Ground.LiftRegularity
