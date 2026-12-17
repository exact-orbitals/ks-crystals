import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference

/-! # Ordered physical X gain with an already weighted transverse flux -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity
open private orderedGraphDifference_snoc from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The source and the signed lower flux see one copy of the gate.
The graph on the left is the original, unweighted graph. -/
def M1ReceiverEquation (I : F →L[ℝ] H) (A : F →L[ℝ] F) (P : H →L[ℝ] H)
    (cmp : I.comp A = P.comp I) (w : energyGraph n I) (G : Column n H) (S : Column n F) : Prop :=
  ∀ t : energyGraph n I,
    let gate := transverseMask (n := n) I A P cmp
    inner ℝ w (gate (gate t)) =
      inner ℝ G (energyValue I (gate t)) + inner ℝ S (energyTransverse I (gate t))

/-- The cutoff error is kinetic. The differentiated dual column is the
cut lower flux, with no extra action of the multiplier. -/
theorem m1_receiver_cut_equation (I : F →L[ℝ] H) (A : F →L[ℝ] F) (P : H →L[ℝ] H)
    (cmp : I.comp A = P.comp I) (sym : P.toLinearMap.IsSymmetric)
    (χ : Cutoff n) (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (law : ∀ t : energyGraph n I,
      let gate := transverseMask (n := n) I A P cmp
      inner ℝ w (cutEnergy I χ (gate (gate t))) =
        inner ℝ G (energyValue I (cutEnergy I χ (gate t))) +
        inner ℝ S (energyTransverse I (cutEnergy I χ (gate t)))) :
    M1ReceiverEquation I A P cmp (cutEnergy I χ w)
      (cutColumn χ G - P.compLpL 2 volume (chartError I χ w)) (cutColumn χ S) := by
  intro t gate
  have ht := law t
  dsimp only at ht
  dsimp only [gate]
  rw [chart_energy_commutator, ht, cutEnergy_value, cutEnergy_transverse,
    ← cutColumn_symmetric χ G, ← cutColumn_symmetric χ S, inner_sub_left,
    symmetric_column_pair P sym, transverseMask_value I A P cmp (transverseMask I A P cmp t)]
  abel

private theorem m1_shift_equation (I : F →L[ℝ] H) (A : F →L[ℝ] F) (P : H →L[ℝ] H)
    (cmp : I.comp A = P.comp I) (a : List (Fin n)) (h : ℝ)
    (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (law : M1ReceiverEquation I A P cmp w G S) :
    M1ReceiverEquation I A P cmp (orderedGraphDifference I a h w)
      (orderedDifference a h G) (orderedDifference a h S) := by
  induction a generalizing w G S with
  | nil => exact law
  | cons j b ih =>
    rw [orderedGraphDifference, orderedDifference_cons, orderedDifference_cons]
    apply ih
    intro t gate
    dsimp only [gate]
    have hit := law (energyDifference I (EuclideanSpace.single j 1) (-h) t)
    dsimp only at hit
    rw [energyDifference_adjoint, ← transverseMask_difference, ← transverseMask_difference,
      hit, transverseMask_difference, energyDifference_value, energyDifference_transverse,
      difference_adjoint, difference_adjoint, neg_add]

private theorem receiverBoundOfSq {x g s loss : ℝ} (hl : 0 ≤ loss)
    (hgs : 0 ≤ Real.sqrt 2 * g + s)
    (paid : x^2 ≤ g * (Real.sqrt 2 * x) + s * x + loss^2) :
    x ≤ Real.sqrt 2 * g + s + loss := by
  by_contra! big
  have larger : loss < x := by linarith
  have collect : g * (Real.sqrt 2 * x) + s * x = (Real.sqrt 2 * g + s) * x := by ring
  rw [collect] at paid
  nlinarith only [paid, mul_pos (sub_pos.mpr big) (hl.trans_lt larger),
    mul_nonneg hl (sub_nonneg.mpr larger.le)]

private theorem receiverLimitExtract {Q V : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (q : ℝ → Q) (eval : Q →L[ℝ] V) (v : V) (cost : ℝ)
    (bound : ∀ h, ‖q h‖ ≤ cost)
    (lim : Tendsto (fun h => eval (q h)) (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    ∃ z : Q, eval z = v ∧ ‖z‖ ≤ cost := by
  have lifted := bounded_form_lift (F := 𝓝[≠] (0 : ℝ)) q cost
    (.of_forall bound) eval v (fun k => ((innerSL ℝ k).continuous.tendsto v).comp lim)
  exact lifted.imp (fun _ h => ⟨h.2, h.1⟩)

set_option maxHeartbeats 800000 in
private theorem receiverOrderedControls (I : F →L[ℝ] H) (A : F →L[ℝ] F) (P : H →L[ℝ] H)
    (N : H →L[ℝ] Y)
    (cmp : I.comp A = P.comp I) (sym : P.toLinearMap.IsSymmetric)
    (ims : ∀ v, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖N (I v)‖^2)
    (w : energyGraph n I) (b : List (Fin n)) (i : Fin n)
    (G U : List (Fin n) → Column n H) (L : List (Fin n) → Column n Y)
    (S : List (Fin n) → Column n F)
    (law : M1ReceiverEquation I A P cmp w (G []) (S []))
    (value : U [] = P.compLpL 2 volume (energyValue I w))
    (loss : L [] = N.compLpL 2 volume (energyValue I w))
    (g : ∀ a, a.length < b.length → HasHilbertWeakGradientN (G a) (fun j => G (j::a)))
    (u : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (U a) (fun j => U (j::a)))
    (l : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (L a) (fun j => L (j::a)))
    (s : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (S a) (fun j => S (j::a))) :
    let gate := transverseMask (n := n) I A P cmp
    let q (h : ℝ) := orderedGraphDifference I (b.reverse ++ [i]) h w
    (∀ h, ‖gate (q h)‖ ≤ Real.sqrt 2 * ‖G b‖ + ‖S (i::b)‖ + ‖L (i::b)‖) ∧
      Tendsto (fun h => energyValue I (gate (q h))) (𝓝[≠] (0:ℝ)) (𝓝 (U (i::b))) := by
  let a := b.reverse
  let r := a ++ [i]
  let e := EuclideanSpace.single i (1 : ℝ)
  let gate := transverseMask (n := n) I A P cmp
  let q (h : ℝ) := orderedGraphDifference I r h w
  have rv : r.reverse = i::b := by simp [r,a]
  have len {x : List (Fin n)} (hx : x.length < r.length) : x.length ≤ b.length := by
    simpa [r,a] using hx
  have val (h : ℝ) : energyValue I (gate (q h)) = orderedDifference r h (U []) := by
    rw [value, ← orderedDifference_fiber, ← orderedGraphDifference_value]
    exact transverseMask_value I A P cmp _
  have lim : Tendsto (fun h => energyValue I (gate (q h))) (𝓝[≠] (0:ℝ)) (𝓝 (U (i::b))) := by
    simp only [val]
    rw [← rv]
    exact (orderedDifference_of_weak_rows r U (fun _ h => u _ (len h))).2
  have bound (h : ℝ) : ‖gate (q h)‖ ≤ Real.sqrt 2 * ‖G b‖ + ‖S (i::b)‖ + ‖L (i::b)‖ := by
    let θ := gate (q h)
    let p := orderedGraphDifference I a h w
    have last : q h = energyDifference I e h p := orderedGraphDifference_snoc I a i h w
    have moved := m1_shift_equation I A P cmp a h w (G []) (S []) law (energyDifference I e (-h) (q h))
    dsimp only at moved
    rw [transverseMask_difference, transverseMask_difference, energyDifference_value,
      energyDifference_transverse] at moved
    change inner ℝ p (energyDifference I e (-h) (gate θ)) =
      inner ℝ (orderedDifference a h (G [])) (difference e (-h) (energyValue I θ)) +
      inner ℝ (orderedDifference a h (S [])) (difference e (-h) (energyTransverse I θ)) at moved
    have hit : inner ℝ (q h) (gate θ) =
        -inner ℝ (orderedDifference a h (G [])) (difference e (-h) (energyValue I θ)) +
         inner ℝ (orderedDifference r h (S [])) (energyTransverse I θ) := by
      change inner ℝ (q h) (gate θ) = _ + inner ℝ (orderedDifference (a ++ [i]) h (S [])) _
      rw [last, energyDifference_adjoint, moved, neg_add, orderedDifference_snoc, difference_adjoint]
    have sg : ‖orderedDifference a h (G [])‖ ≤ ‖G b‖ := by
      simpa only [a,List.reverse_reverse] using (orderedDifference_of_weak_rows a G
        (fun x hx => g x (by simpa only [a,List.length_reverse] using hx))).1 h
    have ss : ‖orderedDifference r h (S [])‖ ≤ ‖S (i::b)‖ := by
      rw [← rv]
      exact (orderedDifference_of_weak_rows r S (fun _ h => s _ (len h))).1 h
    have sl : ‖N.compLpL 2 volume (energyValue I (q h))‖ ≤ ‖L (i::b)‖ := by
      unfold q
      rw [orderedGraphDifference_value, orderedDifference_fiber, ← loss, ← rv]
      exact (orderedDifference_of_weak_rows r L (fun _ h => l _ (len h))).1 h
    have back : ‖difference e (-h) (energyValue I θ)‖ ≤ Real.sqrt 2 * ‖θ‖ :=
      (difference_norm_le _ _ (energyValue_gradient I θ) i (-h)).trans
        ((energyGradient I i).le_of_opNorm_le (energyGradient_norm_le I i) θ)
    have force : -inner ℝ (orderedDifference a h (G [])) (difference e (-h) (energyValue I θ)) ≤
        ‖G b‖ * (Real.sqrt 2 * ‖θ‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul sg back (norm_nonneg _) (norm_nonneg _)))
    have flux : inner ℝ (orderedDifference r h (S [])) (energyTransverse I θ) ≤ ‖S (i::b)‖ * ‖θ‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul ss (WithLp.norm_fst_le _ θ.val)
        (norm_nonneg _) (norm_nonneg _))
    have sq : ‖θ‖^2 ≤ inner ℝ (q h) (gate θ) + ‖N.compLpL 2 volume (energyValue I (q h))‖^2 :=
      squared_mask_energy I A P N cmp sym ims (q h)
    rw [hit] at sq
    have small := sq.trans (add_le_add (add_le_add force flux) (pow_le_pow_left₀ (norm_nonneg _) sl 2))
    change ‖θ‖ ≤ _
    exact receiverBoundOfSq (norm_nonneg (L (i::b))) (by positivity) small
  exact ⟨bound, lim⟩

set_option maxHeartbeats 800000 in
/-- The final difference sees the ordinary source at b and only the
dual flux and IMS observation at i::b. No positive X form order is
assumed. Both cutoffs have already been applied to the bottom graph. -/
theorem m1_receiver_ordered_gain (I : F →L[ℝ] H) (A : F →L[ℝ] F) (P : H →L[ℝ] H)
    (N : H →L[ℝ] Y)
    (cmp : I.comp A = P.comp I) (sym : P.toLinearMap.IsSymmetric)
    (ims : ∀ v, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖N (I v)‖^2)
    (w : energyGraph n I) (b : List (Fin n)) (i : Fin n)
    (G U : List (Fin n) → Column n H) (L : List (Fin n) → Column n Y)
    (S : List (Fin n) → Column n F)
    (law : M1ReceiverEquation I A P cmp w (G []) (S []))
    (value : U [] = P.compLpL 2 volume (energyValue I w))
    (loss : L [] = N.compLpL 2 volume (energyValue I w))
    (g : ∀ a, a.length < b.length → HasHilbertWeakGradientN (G a) (fun j => G (j::a)))
    (u : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (U a) (fun j => U (j::a)))
    (l : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (L a) (fun j => L (j::a)))
    (s : ∀ a, a.length ≤ b.length → HasHilbertWeakGradientN (S a) (fun j => S (j::a))) :
    ∃ z : energyGraph n I, energyValue I z = U (i::b) ∧
      ‖z‖ ≤ Real.sqrt 2 * ‖G b‖ + ‖S (i::b)‖ + ‖L (i::b)‖ := by
  let gate := transverseMask (n := n) I A P cmp
  let q (h : ℝ) := orderedGraphDifference I (b.reverse ++ [i]) h w
  let cost : ℝ := Real.sqrt 2 * ‖G b‖ + ‖S (i::b)‖ + ‖L (i::b)‖
  have controls := receiverOrderedControls I A P N cmp sym ims w b i G U L S law value loss g u l s
  exact receiverLimitExtract (Q := energyGraph n I) (V := Column n H)
    (fun h => gate (q h)) (energyValue (n := n) I) (U (i::b)) cost controls.1 controls.2

end ThermalCrystals.Ground.LiftRegularity
