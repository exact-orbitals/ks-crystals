import ThermalCrystals.Ground.OneHoleJetLiftCoordinatePair
import ThermalCrystals.Ground.OneHoleJetLiftCutSplit

/-! # A weak estimate on the actual projected Hessian

Localize the free projected equation before differencing. The second
weak derivative of the difference is bounded by the difference of the
localized source. No comparison of physical and lifted translations
is made. The final contraction uses the actual third graph.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private quotient_successor scaled_lift from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private id_on_column from ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "IdH" => (ContinuousLinearMap.id ℝ H)

/-- Free resolvent at a single nonzero or zero step. Only the source
difference at this step is required. -/
theorem oneHole_projected_step (w : energyGraph n IdH) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n IdH, InteriorEnergyTest IdH U θ → EnergyEquationAt IdH w θ G 0)
    (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    (p : Fin n → Fin n → Column n H) (rows : OneHoleHessianRows (cutColumn φ (energyValue IdH w)) p)
    (a b : Fin n) (e : Space n) (h : ℝ) :
    ‖difference e h (p a b)‖ ≤ Real.sqrt 2 * (Real.sqrt 2 *
      ‖difference e h (cutColumn φ G - chartError IdH φ w)‖) := by
  let W := cutEnergy IdH φ w
  let E := (0 : ℝ) • IdH
  have compat : (IdH).comp IdH = (IdH).comp IdH := rfl
  have ims (v : H) : ‖IdH v‖^2 ≤ inner ℝ v (IdH (IdH v)) + ‖E (IdH v)‖^2 := by
    simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have sym : (IdH).toLinearMap.IsSymmetric := fun _ _ => rfl
  obtain ⟨z,hz,cost⟩ := quotient_successor IdH IdH IdH compat E sym ims
    (energyDifference IdH e h W) (difference e h (cutColumn φ G - chartError IdH φ w))
    (oneHole_lift_difference_law IdH IdH IdH compat (fun _ => True) (fun _ => trivial)
      w G U (fun t ht _ => base t ht) φ inside e h) a
  obtain ⟨g,weak,grad⟩ := rows
  have s := energyValue_gradient IdH (cutEnergy IdH φ w)
  rw [cutEnergy_value] at s
  have da : energyGradient IdH a W = g a :=
    tendsto_nhds_unique (difference_tendsto _ _ s a) (difference_tendsto _ _ weak a)
  rw [id_on_column,energyDifference_gradient,da] at hz
  have d := energyValue_gradient IdH z
  rw [hz] at d
  have eq : difference e h (p a b) = energyGradient IdH b z :=
    tendsto_nhds_unique (difference_tendsto _ _ (oneHole_difference_weak _ _ (grad a) e h) b)
      (difference_tendsto _ _ d b)
  rw [eq]
  dsimp only [E] at cost
  rw [id_on_column,scaled_lift,zero_smul,norm_zero,add_zero] at cost
  exact ((energyGradient IdH b).le_opNorm z).trans
    (mul_le_mul (energyGradient_norm_le IdH b) cost (norm_nonneg _) (Real.sqrt_nonneg _))

private theorem hessian_unique {f : Column n H}
    {p q : Fin n → Fin n → Column n H}
    (hp : OneHoleHessianRows f p) (hq : OneHoleHessianRows f q) (a b : Fin n) :
    p a b = q a b := by
  obtain ⟨g,u,w⟩ := hp
  obtain ⟨l,v,y⟩ := hq
  have eq := tendsto_nhds_unique (difference_tendsto _ _ u a) (difference_tendsto _ _ v a)
  have s := w a
  rw [eq] at s
  exact tendsto_nhds_unique (difference_tendsto _ _ s b) (difference_tendsto _ _ (y a) b)

/-- Pull back to the interior of the padded Hessian. The signed
cutoff commutator is exactly the one in the fourth test. -/
theorem oneHole_projected_interior (w : energyGraph n IdH) (G : Column n H)
    {R B D T : ℝ} (hR : 0 < R)
    (base : ∀ θ : energyGraph n IdH, InteriorEnergyTest IdH (ball 0 R) θ →
      EnergyEquationAt IdH w θ G 0)
    (ψ φ : Cutoff n) (outer : tsupport (⇑ψ) ⊆ ball 0 R) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (pad : OneHoleHessian (cutColumn ψ (energyValue IdH w)) B)
    (p q : Fin n → Fin n → Column n H)
    (hp : OneHoleHessianRows (cutColumn ψ (energyValue IdH w)) p)
    (hq : OneHoleHessianRows (cutColumn φ (energyValue IdH w)) q)
    (a b k : Fin n) (h : ℝ)
    (pay : ‖difference (EuclideanSpace.single k 1) h (cutColumn φ G - chartError IdH φ w)‖ ≤ T) :
    ‖cutColumn φ (difference (EuclideanSpace.single k 1) h (p a b))‖ ≤
      Real.sqrt 2 * (Real.sqrt 2 * T) + oneHoleSignedCommCost R D B := by
  obtain ⟨s,hs,_,comm⟩ := oneHole_signed_hessian_cut_comm ψ φ (energyValue IdH w)
    hR outer flat cap dcap pad
  let e := EuclideanSpace.single k (1:ℝ)
  have step := (oneHole_projected_step w G (ball 0 R) base φ inside q hq a b e h).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [hessian_unique hp hs a b]
  have out := (norm_sub_le (difference e h (q a b)) (difference e h (q a b) -
    cutColumn φ (difference e h (s a b)))).trans (add_le_add step (comm q hq a b k h))
  rwa [sub_sub_cancel] at out

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

end ThermalCrystals.Ground.LiftRegularity
