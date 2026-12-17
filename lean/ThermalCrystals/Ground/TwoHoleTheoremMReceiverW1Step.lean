import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedDifference

/-! # The second receiver difference with a signed lower form source -/

/-! # The padded first-receiver form seed from an order-zero law -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace F] in
private theorem receiver_commutator_mask_pair (A : F →L[ℝ] F)
    (C : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (cross : ∀ᵐ y ∂volume, ∀ v θ : F, inner ℝ (C y v) (A θ) = inner ℝ (C y (A v)) θ)
    (u v : Column n F) :
    inner ℝ (secondTagFormAction C u) (A.compLpL 2 volume v) =
      inner ℝ (secondTagFormAction C (A.compLpL 2 volume u)) v := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cross, secondTagFormAction_ae C u,
    secondTagFormAction_ae C (A.compLpL 2 volume u),
    A.coeFn_compLpL u, A.coeFn_compLpL v] with y law h1 h2 hu hv
  rw [h1, h2, hu, hv]
  exact law _ _

private theorem receiver_seed_bounded_strong {Q V : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (q : ℝ → Q) (I : Q →L[ℝ] V) (C : ℝ) (v : V)
    (bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖q h‖ ≤ C)
    (lim : Tendsto (fun h : ℝ => I (q h)) (𝓝[≠] 0) (𝓝 v)) :
    ∃ z : Q, I z = v ∧ ‖z‖ ≤ C := by
  obtain ⟨z, hz, he⟩ := bounded_form_lift q C bound I v
    (fun k => ((innerSL ℝ k).continuous.tendsto _).comp lim)
  exact ⟨z, he, hz⟩

set_option maxHeartbeats 1350000 in
private theorem receiver_seed_recover_masked (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) (i : Fin n) (C : ℝ)
    (bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖transverseMask I A K compat
      (energyDifference I (EuclideanSpace.single i (1 : ℝ)) h w)‖ ≤ C) :
    ∃ z : energyGraph n I, energyValue I z = K.compLpL 2 volume (energyGradient I i w) ∧ ‖z‖ ≤ C := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let q (h : ℝ) := transverseMask I A K compat (energyDifference I e h w)
  let c := K.compLpL 2 volume (energyGradient I i w)
  let W : Column n H →L[ℝ] Column n H := K.compLpL 2 volume
  have eq (h : ℝ) : energyValue I (q h) = W (difference e h (energyValue I w)) := by
    change energyValue I (transverseMask I A K compat (energyDifference I e h w)) = _
    rw [transverseMask_value, energyDifference_value]
  have kin : Tendsto (fun h : ℝ => difference e h (energyValue I w)) (𝓝[≠] 0)
      (𝓝 (energyGradient I i w)) := difference_tendsto _ _ (energyValue_gradient I w) i
  have obs : Tendsto (fun h : ℝ => W (difference e h (energyValue I w))) (𝓝[≠] 0) (𝓝 c) :=
    (W.continuous.tendsto (energyGradient I i w)).comp kin
  have strong : Tendsto (fun h : ℝ => energyValue I (q h)) (𝓝[≠] 0) (𝓝 c) :=
    obs.congr (fun h => (eq h).symm)
  exact receiver_seed_bounded_strong q (energyValue I) C c bound strong

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem translated_cost (C : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (e : Space n) (u : Column n F) {L : ℝ} (hL : 0 ≤ L)
    (cap : ∀ᵐ y ∂volume, (translate e u) y ≠ 0 → ‖C y‖ ≤ L) :
    ‖secondTagFormAction C (translate e u)‖ ≤ L * ‖u‖ := by
  rw [← (translate e).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [secondTagFormAction_ae C (translate e u), cap] with y hr hy
  rw [hr]
  by_cases z : (translate e u) y = 0
  · simp [z]
  exact ((C y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hy z) (norm_nonneg _))

private theorem step_price {a r c l : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (sq : a*r^2 ≤ c*r + l^2) : r ≤ (c+l)/a := by
  by_contra! big
  have h : c+l < a*r := by simpa [mul_comm] using (div_lt_iff₀ ha).mp big
  have t : l < r := lt_of_lt_of_le (by linarith : l < a*r) (mul_le_of_le_one_left hr ha₁)
  nlinarith only [sq, mul_pos (sub_pos.mpr h) (hl.trans_lt t), mul_nonneg hl (sub_nonneg.mpr t.le)]

set_option maxHeartbeats 1400000 in
/-- Use the [k] law. G is already gated and S is the already gated
first derivative of the form applied to the zeroth row. Only the
finite difference of S is charged. No candidate [j,k] graph is used. -/
theorem m1_y_step_gain (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    {a b L M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (coerc : ∀ᵐ y ∂volume, ∀ v : F,
      a * ‖v‖ ^ 2 ≤ inner ℝ (B y v) v ∧ inner ℝ (B y v) v ≤ b * ‖v‖ ^ 2)
    (ims : ∀ᵐ y ∂volume, ∀ v : F,
      inner ℝ (B y (A v)) (A v) ≤ inner ℝ (B y v) (A (A v)) + ‖E (I v)‖ ^ 2)
    (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (law : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat t
      secondTagVaryingPair I B w (transverseMask I A K compat θ) =
        inner ℝ G (energyValue I θ) - inner ℝ S (energyTransverse I θ))
    (j : Fin n) :
    let e := EuclideanSpace.single j (1 : ℝ)
    let u := A.compLpL 2 volume (energyTransverse I w)
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      let C := receiverMatrixDifference B e h
      (∀ᵐ y ∂volume, ∀ v θ : F, inner ℝ (C y v) (A θ) = inner ℝ (C y (A v)) θ) ∧
      (∀ᵐ y ∂volume, (translate (h • e) u) y ≠ 0 → ‖C y‖ ≤ L)) →
    (∀ᶠ h : ℝ in 𝓝[≠] 0, ‖difference e h S‖ ≤ M) →
    ∃ z : energyGraph n I, energyValue I z = K.compLpL 2 volume (energyGradient I j w) ∧
      ‖z‖ ≤ (Real.sqrt 2 * ‖G‖ + M + L * ‖u‖ +
        ‖E.compLpL 2 volume (energyGradient I j w)‖) / a := by
  intro e u localB localS
  apply receiver_seed_recover_masked I A K compat w j
  filter_upwards [localB,localS] with h hp hs
  let C := receiverMatrixDifference B e h
  let q := energyDifference I e h w
  let θ := transverseMask I A K compat q
  let τ := transverseMask I A K compat θ
  let f := secondTagFormAction C (translate (h • e) u)
  let p := E.compLpL 2 volume (energyGradient I j w)
  have read : secondTagVaryingPair I B w (energyDifference I e (-h) τ) =
      inner ℝ G (difference e (-h) (energyValue I θ)) -
      inner ℝ S (difference e (-h) (energyTransverse I θ)) := by
    have ht := law (energyDifference I e (-h) q)
    dsimp only at ht
    rw [transverseMask_difference, transverseMask_difference,
      energyDifference_value, energyDifference_transverse] at ht
    exact ht
  have comm : inner ℝ (secondTagFormAction C (translate (h • e) (energyTransverse I w)))
        (energyTransverse I τ) = inner ℝ f (energyTransverse I θ) := by
    rw [show τ = transverseMask I A K compat θ by rfl, transverseMask_transverse,
      receiver_commutator_mask_pair A C hp.1, translate_compLp]
  have eqn := receiver_varyingPair_difference I B e h w τ
  change secondTagVaryingPair I B q τ =
    -secondTagVaryingPair I B w (energyDifference I e (-h) τ) - _ at eqn
  rw [read, comm] at eqn
  have move := difference_adjoint e h S (energyTransverse I θ)
  have sq := (secondTagVaryingPair_compare I B ha₁ hb coerc θ).1.trans
    (secondTagVaryingPair_mask I A K E compat sym B ims q)
  change a * ‖θ‖ ^ 2 ≤ secondTagVaryingPair I B q τ + ‖E.compLpL 2 volume (energyValue I q)‖ ^ 2 at sq
  have back : ‖difference e (-h) (energyValue I θ)‖ ≤ Real.sqrt 2 * ‖θ‖ :=
    (difference_norm_le _ _ (energyValue_gradient I θ) j (-h)).trans
      ((energyGradient I j).le_of_opNorm_le (energyGradient_norm_le I j) θ)
  have src : -inner ℝ G (difference e (-h) (energyValue I θ)) ≤ ‖G‖ * (Real.sqrt 2 * ‖θ‖) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left back (norm_nonneg _)))
  have pay (V : Column n F) {c : ℝ} (hc : ‖V‖ ≤ c) :
      -inner ℝ V (energyTransverse I θ) ≤ c * ‖θ‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hc (WithLp.norm_fst_le _ θ.val) (norm_nonneg _) ((norm_nonneg _).trans hc)))
  have cf : ‖f‖ ≤ L * ‖u‖ := translated_cost C (h • e) u hL hp.2
  have err : ‖E.compLpL 2 volume (energyValue I q)‖ ≤ ‖p‖ := by
    rw [show q = energyDifference I e h w by rfl, energyDifference_value, difference_fiber]
    exact difference_norm_le _ _ (weakGradient_fiber E _ _ (energyValue_gradient I w)) j h
  change ‖θ‖ ≤ (Real.sqrt 2 * ‖G‖ + M + L * ‖u‖ + ‖p‖) / a
  apply step_price ha ha₁ (norm_nonneg _) (by positivity) (norm_nonneg _)
  have rhs := sq.trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) err 2))
  linarith only [rhs, eqn, move, src, pay _ hs, pay f cf]

end ThermalCrystals.Ground.LiftRegularity
