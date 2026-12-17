import ThermalCrystals.Ground.OneHoleJetLiftIMS

/-! # A second mixed derivative by differentiating the supported equation

Localize once before taking differences. Translation then preserves the
squared spectator image. The unmasked derivative need never be in the
form domain. The only spectator loss uses the previous gradient in the
IMS error weight.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private recover_physical from ThermalCrystals.Ground.LiftWeightedSuccessor

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I)

private theorem cut_zero (ψ : Cutoff n) : cutColumn ψ (0 : Column n F) = 0 := by
  apply Lp.ext
  filter_upwards [cutColumn_ae ψ (0 : Column n F), Lp.coeFn_zero F 2 volume] with x h e
  rw [h,e]
  simp

/-- Exact differentiated equation at every step. Only the original supported
equation is tested, with the cutoff applied after the backward difference. -/
theorem oneHole_lift_difference_law (D : F → Prop) (range : ∀ f, D (A (A f)))
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (ψ : Cutoff n) (inside : tsupport (⇑ψ) ⊆ U)
    (e : Space n) (h : ℝ) (t : energyGraph n I) :
    let θ := transverseMask I A K compat (transverseMask I A K compat t)
    inner ℝ (energyDifference I e h (cutEnergy I ψ w)) θ =
      inner ℝ (difference e h (cutColumn ψ G - chartError I ψ w)) (energyValue I θ) := by
  intro θ
  let u := energyDifference I e (-h) t
  have test := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
    (cutEnergy I ψ u) (cutEnergy_interior I U ψ inside u)
  have law := localized_energy_equation_at I (ContinuousLinearMap.id ℝ F) ψ w G 0
    (transverseMask I A K compat (transverseMask I A K compat u)) (by
      simpa only [EnergyEquationAt,transverseMask_cutEnergy,inner_zero_left,add_zero] using test)
  rw [energyDifference_adjoint,difference_adjoint,← energyDifference_value]
  simpa only [u,θ,transverseMask_difference,cut_zero,inner_zero_left,add_zero] using
    congrArg Neg.neg law

private theorem quotient_successor (E : H →L[ℝ] H) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖^2)
    (w : energyGraph n I) (G : Column n H)
    (law : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ = inner ℝ G (energyValue I θ)) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z = K.compLpL 2 volume (energyGradient I i w) ∧
      ‖z‖ ≤ Real.sqrt 2 * ‖K.compLpL 2 volume G‖ + ‖E.compLpL 2 volume (energyGradient I i w)‖ := by
  let P := ContinuousLinearMap.id ℝ F
  have zero : HasHilbertWeakGradientN (weightedFlux A P (0 : Column n F))
      (fun _ : Fin n => ⇑(0 : Column n F)) := by
    simp only [weightedFlux,map_zero]
    apply (weakGradient_iff_tests (0 : Column n F) (fun _ => 0)).mpr
    intro φ hd hc v
    simp
  simpa only [norm_zero,add_zero] using weighted_energy_successor_on_squared_mask I P A K E
    compat sym ims w G 0 (fun _ => 0) zero
    (fun t => by simpa only [inner_zero_left,add_zero] using law t) i

private theorem scaled_lift (J : H →L[ℝ] H) (a : ℝ) (f : Column n H) :
    (a • J).compLpL 2 volume f = a • J.compLpL 2 volume f := by
  apply Lp.ext
  filter_upwards [(a • J).coeFn_compLpL f,Lp.coeFn_smul a (J.compLpL 2 volume f),
    J.coeFn_compLpL f] with x h s e
  simp only [h,s,Pi.smul_apply,e,ContinuousLinearMap.smul_apply]

/-- The IMS square at step h is bounded by 2 C times the squared norm of
the first graph at the error weight. This bound has no inverse step size. -/
theorem oneHole_lift_difference_ims (J : H →L[ℝ] H) (C : ℝ)
    (w u : energyGraph n I) (i j : Fin n)
    (read : energyValue I u = J.compLpL 2 volume (energyGradient I i w)) (h : ℝ) :
    ‖(Real.sqrt C • J).compLpL 2 volume (energyGradient I i
      (energyDifference I (EuclideanSpace.single j 1) h w))‖ ≤
        Real.sqrt C * (Real.sqrt 2 * ‖u‖) := by
  rw [scaled_lift,energyDifference_gradient,difference_fiber,← read,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (difference_norm_le _ _ (energyValue_gradient I u) j h).trans
    (((energyGradient I j).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (energyGradient_norm_le I j) (norm_nonneg _)))

/-- Recover the second mixed graph from the differentiated supported
equation, the first graph at the target and error weights, and one
derivative of the actual localized forcing. -/
theorem oneHole_lift_second_graph (J : H →L[ℝ] H) (C : ℝ) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖(Real.sqrt C • J) (I v)‖^2)
    (w : energyGraph n I) (G : Column n H) (dG : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (K.compLpL 2 volume G) (fun j => dG j))
    (i j : Fin n) (v u : energyGraph n I)
    (read : energyValue I v = K.compLpL 2 volume (energyGradient I i w))
    (err : energyValue I u = J.compLpL 2 volume (energyGradient I i w))
    (law : ∀ (h : ℝ) (t : energyGraph n I),
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ (energyDifference I (EuclideanSpace.single j 1) h w) θ =
        inner ℝ (difference (EuclideanSpace.single j 1) h G) (energyValue I θ)) :
    ∃ z : energyGraph n I, energyValue I z = energyGradient I j v ∧
      ‖z‖ ≤ Real.sqrt 2 * ‖dG j‖ + Real.sqrt C * (Real.sqrt 2 * ‖u‖) := by
  let e := EuclideanSpace.single j (1:ℝ)
  have step (h : ℝ) := quotient_successor I A K compat (Real.sqrt C • J) sym ims
    (energyDifference I e h w) (difference e h G) (law h) i
  choose z hz cost using step
  apply recover_physical z _ (energyValue I)
  · intro h
    refine (cost h).trans (add_le_add ?_ (oneHole_lift_difference_ims I J C w u i j err h))
    rw [difference_fiber]
    exact mul_le_mul_of_nonneg_left (difference_norm_le _ _ weak j h) (Real.sqrt_nonneg _)
  · simp only [hz,energyDifference_gradient,difference_fiber,← read]
    exact difference_tendsto _ _ (energyValue_gradient I v) j

end ThermalCrystals.Ground.LiftRegularity
