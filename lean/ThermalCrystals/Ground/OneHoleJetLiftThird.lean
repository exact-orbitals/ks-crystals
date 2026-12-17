import ThermalCrystals.Ground.OneHoleJetLiftMixed

/-! # A third graph by differencing the localized equation twice

The second mixed row at the IMS error weight controls the difference of
its first graph in the full form norm. The ambient forcing is used only
through the L² second derivatives of its weighted localized column.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private recover_physical from ThermalCrystals.Ground.LiftWeightedSuccessor

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integrated spectator IMS cost. The norm is the actual graph norm,
including all Cartesian gradients with their factor one half. -/
theorem oneHole_lift_graph_difference (I : F →L[ℝ] H) (inj : Function.Injective I)
    (v : energyGraph n I) (z : Fin n → energyGraph n I)
    (ev : ∀ j, energyValue I (z j) = energyGradient I j v) (j : Fin n) (h : ℝ) :
    ‖energyDifference I (EuclideanSpace.single j 1) h v‖ ≤ ‖z j‖ := by
  obtain ⟨tr,grad⟩ := physical_derivative_rows I inj v z ev
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (z j),
    energy_inner,energy_inner I (z j)]
  simp only [real_inner_self_eq_norm_sq,energyDifference_transverse,energyDifference_gradient]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (difference_norm_le _ _ tr j h) 2)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (difference_norm_le _ _ (grad i) j h) 2) (by norm_num))

private theorem difference_law_again (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) (G : Column n H)
    (law : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ = inner ℝ G (energyValue I θ)) (e : Space n) (h : ℝ) (t : energyGraph n I) :
    let θ := transverseMask I A K compat (transverseMask I A K compat t)
    inner ℝ (energyDifference I e h w) θ =
      inner ℝ (difference e h G) (energyValue I θ) := by
  intro θ
  rw [energyDifference_adjoint,difference_adjoint,← energyDifference_value]
  simpa only [θ,transverseMask_difference] using
    congrArg Neg.neg (law (energyDifference I e (-h) t))

/-- One derivative is left on the energy test by the squared-mask
successor. Two derivatives of the ambient force remain. The price of the
error weight J is exactly √(2 C) times its second mixed graph norm bound. -/
theorem oneHole_lift_third_graph (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I) (C : ℝ)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (w : energyGraph n I) (G : Column n H) {T : ℝ}
    (src : OneHoleHessian (K.compLpL 2 volume G) T)
    (i : Fin n) (v u : energyGraph n I) (z y : Fin n → energyGraph n I)
    (read : energyValue I v = K.compLpL 2 volume (energyGradient I i w))
    (err : energyValue I u = J.compLpL 2 volume (energyGradient I i w))
    (target : ∀ j, energyValue I (z j) = energyGradient I j v)
    (loss : ∀ j, energyValue I (y j) = energyGradient I j u)
    (law : ∀ (e : Space n) (h : ℝ) (t : energyGraph n I),
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ (energyDifference I e h w) θ = inner ℝ (difference e h G) (energyValue I θ))
    (j k : Fin n) :
    ∃ r : energyGraph n I, energyValue I r = energyGradient I k (z j) ∧
      ‖r‖ ≤ Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * ‖y j‖) := by
  obtain ⟨g,p,weak,weak₂,cap⟩ := src
  let e := EuclideanSpace.single j (1:ℝ)
  have image (L : H →L[ℝ] H) (b : energyGraph n I)
      (obs : energyValue I b = L.compLpL 2 volume (energyGradient I i w)) (h : ℝ) :
      energyValue I (energyDifference I e h b) =
        L.compLpL 2 volume (energyGradient I i (energyDifference I e h w)) := by
    rw [energyDifference_value,obs,energyDifference_gradient,difference_fiber]
  have step (h : ℝ) : ∃ r : energyGraph n I,
      energyValue I r = energyGradient I k (energyDifference I e h v) ∧
      ‖r‖ ≤ Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * ‖y j‖) := by
    have wg := oneHole_difference_weak _ g weak e h
    rw [← difference_fiber] at wg
    obtain ⟨r,hr,bound⟩ := oneHole_lift_second_graph I A K compat J C sym ims
      (energyDifference I e h w) (difference e h G) (fun a => difference e h (g a)) wg i k
      (energyDifference I e h v) (energyDifference I e h u) (image K v read h) (image J u err h)
      (difference_law_again I A K compat _ _ (law e h) (EuclideanSpace.single k 1))
    exact ⟨r,hr,bound.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((difference_norm_le _ _ (weak₂ k) j h).trans (cap k j))
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (oneHole_lift_graph_difference I inj u y loss j h) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)))⟩
  choose r obs bound using step
  apply recover_physical r _ (energyValue I) _ bound
  simp only [obs,energyDifference_gradient]
  exact difference_tendsto _ _ ((physical_derivative_rows I inj v z target).2 k) j

end ThermalCrystals.Ground.LiftRegularity
