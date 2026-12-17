import ThermalCrystals.Ground.LiftWeightedIMS

/-! # One weighted Cartesian derivative from a squared-mask difference-quotient test -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The transverse flux seen by a test carrying one spectator mask.
Here A* is the adjoint in the transverse form Hilbert space. -/
def weightedFlux (A : F →L[ℝ] F) (P : F →L[ℝ] V) (S : Column n V) : Column n F :=
  A.adjoint.compLpL 2 volume (P.adjoint.compLpL 2 volume S)

/-- Transfer the backward quotient to the masked test in the zeroth-order source.
In the transverse pairing the forward quotient acts on the preceding weighted flux. -/
theorem weighted_difference_pair_at (I : F →L[ℝ] H) (P : F →L[ℝ] V) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric) (w : energyGraph n I)
    (G : Column n H) (S : Column n V)
    (v : Space n) (h : ℝ) (θ : energyGraph n I)
    (tested : let η := energyDifference I v (-h) (transverseMask I A K compat θ)
      inner ℝ w η=inner ℝ G (energyValue I η)+inner ℝ S (P.compLpL 2 volume (energyTransverse I η))) :
    inner ℝ (energyDifference I v h w) (transverseMask I A K compat θ) =
      -inner ℝ (K.compLpL 2 volume G) (difference v (-h) (energyValue I θ))+
      inner ℝ (difference v h (weightedFlux A P S)) (energyTransverse I θ) := by
  let t := difference v (-h) (energyTransverse I θ)
  let b := difference v (-h) (energyValue I θ)
  let η := energyDifference I v (-h) (transverseMask I A K compat θ)
  have ht : energyTransverse I η = A.compLpL 2 volume t := by
    rw [show η=energyDifference I v (-h) (transverseMask I A K compat θ) by rfl,
      energyDifference_transverse,transverseMask_transverse,difference_fiber]
  have hb : energyValue I η = K.compLpL 2 volume b := by
    rw [show η=energyDifference I v (-h) (transverseMask I A K compat θ) by rfl,
      energyDifference_value,transverseMask_value,difference_fiber]
  have src : inner ℝ G (energyValue I η)=inner ℝ (K.compLpL 2 volume G) b :=
    (congrArg (inner ℝ G) hb).trans (symmetric_column_pair K sym G b).symm
  have flux : inner ℝ S (P.compLpL 2 volume (energyTransverse I η))=inner ℝ (weightedFlux A P S) t := by
    rw [ht]
    exact (fiber_adjoint_pair P (A.compLpL 2 volume t) S).trans (fiber_adjoint_pair A t (P.adjoint.compLpL 2 volume S))
  have eq := tested.trans (congrArg₂ (·+·) src flux)
  calc
    _ = -inner ℝ w η := energyDifference_adjoint I v h w _
    _ = -(inner ℝ (K.compLpL 2 volume G) b+inner ℝ (weightedFlux A P S) t) := congrArg Neg.neg eq
    _ = _ := by rw [difference_adjoint v h (weightedFlux A P S) (energyTransverse I θ)]; ring

/-- Uniform energy of the masked quotient at every real step. The IMS cost
uses only E applied to the preceding ambient Cartesian derivative. -/
theorem weighted_difference_bound_on_squared_mask (I : F →L[ℝ] H) (P : F →L[ℝ] V) (A : F →L[ℝ] F)
    (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v))+‖E (I v)‖^2)
    (w : energyGraph n I) (G : Column n H) (S : Column n V) (dS : Fin n → Column n F)
    (weak : HasHilbertWeakGradientN (weightedFlux A P S) (fun j => dS j))
    (eqn : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ=inner ℝ G (energyValue I θ)+
      inner ℝ S (P.compLpL 2 volume (energyTransverse I θ))) (i : Fin n) (h : ℝ) :
    ‖transverseMask I A K compat (energyDifference I (EuclideanSpace.single i 1) h w)‖ ≤
      Real.sqrt 2 * ‖K.compLpL 2 volume G‖ + ‖dS i‖ + ‖E.compLpL 2 volume (energyGradient I i w)‖ := by
  let v := EuclideanSpace.single i (1:ℝ)
  let q := energyDifference I v h w
  let θ := transverseMask I A K compat q
  let g := K.compLpL 2 volume G
  let e := E.compLpL 2 volume (energyGradient I i w)
  have sq := squared_mask_energy I A K E compat sym ims q
  have pair := weighted_difference_pair_at I P A K compat sym w G S v h θ (by
    have tested := eqn (energyDifference I v (-h) q)
    dsimp only at tested
    simpa only [transverseMask_difference] using tested)
  change inner ℝ q (transverseMask I A K compat θ)=_ at pair
  change ‖θ‖^2 ≤ inner ℝ q (transverseMask I A K compat θ)+‖E.compLpL 2 volume (energyValue I q)‖^2 at sq
  rw [pair] at sq
  have back : ‖difference v (-h) (energyValue I θ)‖≤Real.sqrt 2*‖θ‖ :=
    (difference_norm_le _ _ (energyValue_gradient I θ) i (-h)).trans
      (((energyGradient I i).le_opNorm θ).trans (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _)))
  have src : -inner ℝ g (difference v (-h) (energyValue I θ)) ≤ ‖g‖*(Real.sqrt 2*‖θ‖) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left back (norm_nonneg _)))
  have flux : inner ℝ (difference v h (weightedFlux A P S)) (energyTransverse I θ)≤‖dS i‖*‖θ‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul (difference_norm_le _ _ weak i h)
      (WithLp.norm_fst_le _ θ.val) (norm_nonneg _) (norm_nonneg _))
  have error : ‖E.compLpL 2 volume (energyValue I q)‖ ≤ ‖e‖ := by
    rw [show q=energyDifference I v h w by rfl,energyDifference_value,difference_fiber]
    exact difference_norm_le _ _ (weakGradient_fiber E _ _ (energyValue_gradient I w)) i h
  change ‖θ‖ ≤ Real.sqrt 2*‖g‖+‖dS i‖+‖e‖
  change ‖θ‖^2 ≤ -inner ℝ g _ + _ + _ at sq
  have small : ‖θ‖^2 ≤ (Real.sqrt 2*‖g‖+‖dS i‖)*‖θ‖+‖e‖^2 := by
    convert sq.trans (add_le_add (add_le_add src flux) (pow_le_pow_left₀ (norm_nonneg _) error 2)) using 1
    ring
  by_contra! bad
  have coeff : 0≤Real.sqrt 2*‖g‖+‖dS i‖ := by positivity
  have larger : ‖e‖<‖θ‖ := by linarith
  nlinarith only [small,mul_pos (sub_pos.mpr bad) (lt_of_le_of_lt (norm_nonneg e) larger),
    mul_nonneg (sub_nonneg.mpr larger.le) (norm_nonneg e)]

/-- A bounded mixed-domain family with strongly convergent physical values
recovers the given value in the closed form domain. -/
private theorem recover_physical {Q U : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] (x : ℝ → Q) (C : ℝ)
    (inc : Q →L[ℝ] U) (target : U) (bound : ∀ h, ‖x h‖≤C)
    (obs : Tendsto (fun h => inc (x h)) (𝓝[≠] 0) (𝓝 target)) :
    ∃ z : Q, inc z=target ∧ ‖z‖≤C := by
  obtain ⟨z,hz,val⟩ := bounded_form_lift x C (F := 𝓝[≠] 0) (.of_forall bound) inc target
    (fun k => ((innerSL ℝ k).continuous.tendsto _).comp obs)
  exact ⟨z,val,hz⟩

/-- Recovery in the complete mixed graph yields the derivative of the weighted
physical column in its full form norm. -/
theorem weighted_energy_successor_on_squared_mask (I : F →L[ℝ] H) (P : F →L[ℝ] V) (A : F →L[ℝ] F)
    (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v))+‖E (I v)‖^2)
    (w : energyGraph n I) (G : Column n H) (S : Column n V) (dS : Fin n → Column n F)
    (weak : HasHilbertWeakGradientN (weightedFlux A P S) (fun j => dS j))
    (eqn : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ=inner ℝ G (energyValue I θ)+
      inner ℝ S (P.compLpL 2 volume (energyTransverse I θ))) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z=K.compLpL 2 volume (energyGradient I i w) ∧
      ‖z‖≤Real.sqrt 2*‖K.compLpL 2 volume G‖+‖dS i‖+‖E.compLpL 2 volume (energyGradient I i w)‖ := by
  let v := EuclideanSpace.single i (1:ℝ)
  let x (h : ℝ) : energyGraph n I := transverseMask I A K compat (energyDifference I v h w)
  apply recover_physical x _ (energyValue I) _
  · exact weighted_difference_bound_on_squared_mask I P A K E compat sym ims w G S dS weak eqn i
  · have iden (h : ℝ) : energyValue I (x h)=K.compLpL 2 volume (difference v h (energyValue I w)) := by
      rw [show x h=transverseMask I A K compat (energyDifference I v h w) by rfl,transverseMask_value,energyDifference_value]
    simp only [iden]
    exact ((K.compLpL 2 volume).continuous.tendsto _).comp (difference_tendsto _ _ (energyValue_gradient I w) i)

end ThermalCrystals.Ground.LiftRegularity
