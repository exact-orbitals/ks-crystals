import ThermalCrystals.Ground.OneHoleJetLiftThirdRows

/-! # Limits in the actual squared-mask test

Keep the signed pairing instead of taking a norm of the differentiated
force. Two strong limits give the pairing with its Hessian. The next
derivative can be put on the third graph, leaving one real step.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private difference_law_again from ThermalCrystals.Ground.OneHoleJetLiftThird
open private scaled_lift from ThermalCrystals.Ground.OneHoleJetLiftSecond

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- This retains the one-sided energy pairing for exactly m further
Cartesian quotients. The error column y has the next count weight. -/
def OneHoleIMSPair (I : F →L[ℝ] H) (C : ℝ) :
    ℕ → energyGraph n I → Column n H → Column n H → Prop
  | 0, v, f, y => ‖v‖^2 ≤ inner ℝ f (energyValue I v) + C * ‖y‖^2
  | m+1, v, f, y => ∀ (i : Fin n) (h : ℝ),
      let e := EuclideanSpace.single i (1:ℝ)
      OneHoleIMSPair I C m (energyDifference I e h v) (difference e h f) (difference e h y)

/-- All finite differences of a squared-mask equation can be tested
against their own masked graph, including those with a zero step. -/
theorem oneHole_ims_pair_of_law (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K J : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) {C : ℝ} (hC : 0 ≤ C)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (m : ℕ) (w : energyGraph n I) (G : Column n H)
    (law : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ = inner ℝ G (energyValue I θ)) :
    OneHoleIMSPair I C m (transverseMask I A K compat w)
      (K.compLpL 2 volume G) (J.compLpL 2 volume (energyValue I w)) := by
  induction m generalizing w G with
  | zero =>
    have sq := squared_mask_energy I A K (Real.sqrt C • J) compat sym ims w
    have test := law w
    dsimp only at test
    rw [test,transverseMask_value,← symmetric_column_pair K sym,scaled_lift,norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hC] at sq
    exact sq
  | succ m ih =>
    intro i h e
    have step := ih (energyDifference I e h w) (difference e h G)
      (difference_law_again I A K compat w G law e h)
    rw [transverseMask_difference,energyDifference_value,difference_fiber,difference_fiber] at step
    exact step

/-- Physical derivative rows give strong convergence in the complete
shifted graph norm, including all ambient gradients. -/
theorem oneHole_graph_difference_tendsto (I : F →L[ℝ] H) (inj : Function.Injective I)
    (v : energyGraph n I) (z : Fin n → energyGraph n I)
    (read : ∀ i, energyValue I (z i) = energyGradient I i v) (i : Fin n) :
    Tendsto (fun h => energyDifference I (EuclideanSpace.single i 1) h v)
      (𝓝[≠] 0) (𝓝 (z i)) := by
  obtain ⟨tr,gr⟩ := physical_derivative_rows I inj v z read
  let e := EuclideanSpace.single i (1:ℝ)
  have mass := tendsto_iff_norm_sub_tendsto_zero.mp (difference_tendsto _ _ tr i)
  have kin (j : Fin n) := tendsto_iff_norm_sub_tendsto_zero.mp (difference_tendsto _ _ (gr j) i)
  have lim : Tendsto (fun h => ‖energyDifference I e h v - z i‖^2) (𝓝[≠] 0) (𝓝 0) := by
    simp only [← real_inner_self_eq_norm_sq,energy_inner,map_sub,energyDifference_transverse,
      energyDifference_gradient]
    have t := (mass.pow 2).add ((tendsto_const_nhds (x := (1/2 : ℝ))).mul
      (tendsto_finsetSum Finset.univ fun j _ => (kin j).pow 2))
    simpa only [real_inner_self_eq_norm_sq,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
      mul_zero,add_zero,e] using t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp lim

private theorem ims_closed (I : F →L[ℝ] H) (C : ℝ) (m : ℕ)
    (v : ℝ → energyGraph n I) (f y : ℝ → Column n H)
    (b : energyGraph n I) (p z : Column n H)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 b)) (hf : Tendsto f (𝓝[≠] 0) (𝓝 p))
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 z))
    (paid : ∀ h, OneHoleIMSPair I C m (v h) (f h) (y h)) :
    OneHoleIMSPair I C m b p z := by
  induction m generalizing v f y b p z with
  | zero =>
    have val := ((energyValue I).continuous.tendsto b).comp hv
    exact le_of_tendsto_of_tendsto' (hv.norm.pow 2) ((hf.inner (𝕜 := ℝ) val).add
      ((tendsto_const_nhds (x := C)).mul (hy.norm.pow 2))) paid
  | succ m ih =>
    intro i t e
    have step (a : ℝ → Column n H) (u : Column n H) (ha : Tendsto a (𝓝[≠] 0) (𝓝 u)) :
        Tendsto (fun h => difference e t (a h)) (𝓝[≠] 0) (𝓝 (difference e t u)) :=
      (tendsto_const_nhds (x := t⁻¹)).smul ((((translate (t • e)).continuous.tendsto u).comp ha).sub ha)
    have g : Tendsto (fun h => energyDifference I e t (v h)) (𝓝[≠] 0)
        (𝓝 (energyDifference I e t b)) :=
      (tendsto_const_nhds (x := t⁻¹)).smul ((((energyTranslate I (t • e)).continuous.tendsto b).comp hv).sub hv)
    exact ih _ _ _ _ _ _ g (step f p hf) (step y z hy) (fun h => paid h i t)

/-- Spend one weak derivative on the source. The number of remaining
test quotients decreases by one. -/
theorem oneHole_ims_pair_derivative (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C : ℝ} {m : ℕ} (v : energyGraph n I) (f y : Column n H)
    (z : Fin n → energyGraph n I) (df dy : Fin n → Column n H)
    (read : ∀ i, energyValue I (z i) = energyGradient I i v)
    (wf : HasHilbertWeakGradientN f (fun i => df i))
    (wy : HasHilbertWeakGradientN y (fun i => dy i))
    (paid : OneHoleIMSPair I C (m+1) v f y) (i : Fin n) :
    OneHoleIMSPair I C m (z i) (df i) (dy i) :=
  ims_closed I C m _ _ _ _ _ _ (oneHole_graph_difference_tendsto I inj v z read i)
    (difference_tendsto _ _ wf i) (difference_tendsto _ _ wy i) (paid i)

private theorem back_limit (I : F →L[ℝ] H) (v : ℝ → energyGraph n I)
    (z : energyGraph n I) (hv : Tendsto v (𝓝[≠] 0) (𝓝 z)) (i : Fin n) :
    Tendsto (fun t => difference (EuclideanSpace.single i 1) (-t) (energyValue I (v t)))
      (𝓝[≠] 0) (𝓝 (energyGradient I i z)) := by
  let e := EuclideanSpace.single i (1:ℝ)
  have negLim : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds),
      by
        filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
        exact neg_ne_zero.mpr ht⟩
  have lim : Tendsto (fun t => ‖energyGradient I i (v t - z)‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def,map_sub] using tendsto_iff_norm_sub_tendsto_zero.mp
      (((energyGradient I i).continuous.tendsto z).comp hv)
  have small : Tendsto (fun t => difference e (-t) (energyValue I (v t - z)))
      (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun t => difference_norm_le _ _ (energyValue_gradient I (v t-z)) i (-t)) lim
  have sum := small.add ((difference_tendsto _ _ (energyValue_gradient I z) i).comp negLim)
  rw [zero_add] at sum
  refine sum.congr ?_
  intro t
  simp only [Function.comp_apply,e,difference,map_sub,smul_sub]
  abel

/-- Transfer the last derivative to the selected test, without assuming
that f has any weak derivative. -/
theorem oneHole_ims_pair_back (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C : ℝ} (v : energyGraph n I) (f y : Column n H)
    (z : Fin n → energyGraph n I) (dy : Fin n → Column n H)
    (read : ∀ i, energyValue I (z i) = energyGradient I i v)
    (wy : HasHilbertWeakGradientN y (fun i => dy i))
    (paid : OneHoleIMSPair I C 1 v f y) (i : Fin n) :
    ‖z i‖^2 ≤ -inner ℝ f (energyGradient I i (z i)) + C * ‖dy i‖^2 := by
  have lim := oneHole_graph_difference_tendsto I inj v z read i
  have pair := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
    (back_limit I _ _ lim i)
  refine le_of_tendsto_of_tendsto' (lim.norm.pow 2) (pair.neg.add
    ((tendsto_const_nhds (x := C)).mul ((difference_tendsto _ _ wy i).norm.pow 2))) ?_
  intro h
  have q := paid i h
  simp only [OneHoleIMSPair,difference_adjoint] at q
  exact q

/-- After two source derivatives the only unbounded-step term is this
signed contraction with a difference of the third graph. -/
theorem oneHole_ims_pair_single (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C : ℝ} (v : energyGraph n I) (f y : Column n H)
    (z : Fin n → energyGraph n I) (dy : Fin n → Column n H)
    (read : ∀ i, energyValue I (z i) = energyGradient I i v)
    (wy : HasHilbertWeakGradientN y (fun i => dy i))
    (paid : OneHoleIMSPair I C 2 v f y) (i k : Fin n) (h : ℝ) :
    let e := EuclideanSpace.single k (1:ℝ)
    let θ := energyDifference I e h (z i)
    ‖θ‖^2 ≤ -inner ℝ (difference e h f) (energyGradient I i θ) +
      C * ‖difference e h (dy i)‖^2 := by
  intro e θ
  refine oneHole_ims_pair_back I inj (C := C) (energyDifference I e h v)
    (difference e h f) (difference e h y) (fun j => energyDifference I e h (z j))
    (fun j => difference e h (dy j)) ?_ (oneHole_difference_weak y dy wy e h) (paid k h) i
  intro j
  rw [energyDifference_value,read,energyDifference_gradient]

end ThermalCrystals.Ground.LiftRegularity
