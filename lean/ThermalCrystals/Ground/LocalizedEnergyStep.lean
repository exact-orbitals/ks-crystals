module

public import ThermalCrystals.Ground.QuotientEnergy
public import ThermalCrystals.Ground.LiftColumnCut
public import ThermalCrystals.Ground.LiftGraphTransport

/-!
# The localized energy step

Let `w` solve the variational equation `⟨w, θ⟩ = ⟨G, θ⟩` for all test functions `θ` with compact
support in an open set that vanish in the holes, and let `a` be a list of coordinates of the two
electrons that are held. Let `K` be a hole cutoff. If the iterated derivative `∂ᵃ K w` exists near
the support of a cutoff `χ`, then `χ ∂ᵃ K w` has finite energy: it has one more derivative in
every coordinate. Its energy norm is bounded by a contribution `T` of the source, by `|∇χ| ∂ᵃ K
w`, and by `χ ∂ᵃ E w`, where `E` is the localization error of the energy of the spectators.

The contribution of the source `P = K G` is additive and depends only on `P` near the support of
`χ`. It is `‖χ ∂ᵃ P‖` for a source with all its derivatives, and `√2 ‖ψ ∂ᵇ P‖` if one coordinate
of `a` is moved onto the test function.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-! ## Local agreement -/

/-- Two columns agree almost everywhere on a neighbourhood of `S`. -/
def AgreeNear (S : Set (Euclid n)) (f g : Column n H) : Prop :=
  ∃ V : Set (Euclid n), IsOpen V ∧ S ⊆ V ∧ ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ V → f z = g z

/-- A column that vanishes on `C` has a difference quotient that vanishes where both ends of the
step lie in `C`. -/
private theorem coordinateDifference_zero_on {f : Column n H} {C D : Set (Euclid n)}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ C → f z = 0) (i : Fin n) (h : ℝ)
    (left : D ⊆ C) (right : ∀ z ∈ D, z + h • EuclideanSpace.single i (1:ℝ) ∈ C) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ D → coordinateDifference i h f z = 0 := by
  have shifted := (measurePreserving_add_right (volume : Measure (Euclid n))
    (h • EuclideanSpace.single i (1:ℝ))).quasiMeasurePreserving.ae zero
  rw [coordinateDifference_apply, difference]
  filter_upwards [zero, shifted, translate_ae (h • EuclideanSpace.single i (1:ℝ)) f,
    Lp.coeFn_smul h⁻¹ (translate (h • EuclideanSpace.single i (1:ℝ)) f - f),
    Lp.coeFn_sub (translate (h • EuclideanSpace.single i (1:ℝ)) f) f] with z hz hs ht hc hd hD
  rw [hc, Pi.smul_apply, hd, Pi.sub_apply, ht, hz (left hD), hs (right z hD), sub_zero, smul_zero]

private theorem differenceProduct_zero_on {f : Column n H} {C : Set (Euclid n)}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ C → f z = 0) (a : List (Fin n)) (h : ℝ) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), closedBall z (a.length * |h|) ⊆ C →
      differenceProduct a h f z = 0 := by
  induction a with
  | nil =>
    filter_upwards [zero] with z hz hC
    exact hz (hC (mem_closedBall_self (by simp)))
  | cons i a ih =>
    rw [differenceProduct_cons]
    refine coordinateDifference_zero_on (C := {z | closedBall z (a.length * |h|) ⊆ C})
      (D := {z | closedBall z ((i :: a).length * |h|) ⊆ C}) ih i h ?_ ?_
    · intro z hz
      refine (closedBall_subset_closedBall ?_).trans hz
      gcongr
      simp
    · intro z hz
      refine (closedBall_subset_closedBall' ?_).trans hz
      have shift : ‖h • EuclideanSpace.single i (1:ℝ)‖ = |h| := by simp [norm_smul]
      rw [dist_eq_norm, add_sub_cancel_left, shift, List.length_cons]
      push_cast
      linarith

theorem AgreeNear.mono {S S' : Set (Euclid n)} {f g : Column n H} (h : AgreeNear S f g)
    (sub : S' ⊆ S) : AgreeNear S' f g :=
  let ⟨V, o, s, e⟩ := h
  ⟨V, o, sub.trans s, e⟩

theorem AgreeNear.sub_zero {S : Set (Euclid n)} {f g : Column n H} (h : AgreeNear S f g) :
    ∃ V : Set (Euclid n), IsOpen V ∧ S ⊆ V ∧
      ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ V → (f - g) z = 0 := by
  obtain ⟨V, o, s, e⟩ := h
  refine ⟨V, o, s, ?_⟩
  filter_upwards [e, Lp.coeFn_sub f g] with z hz hd hV
  rw [hd, Pi.sub_apply, hz hV, _root_.sub_self]

/-- For small steps a localized product of difference quotients depends only on the column near the
support of the cutoff. -/
theorem AgreeNear.cut_differenceProduct {χ : Cutoff n} {f g : Column n H}
    (near : AgreeNear (tsupport (⇑χ)) f g) (a : List (Fin n)) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), cutColumn χ (differenceProduct a h f) =
      cutColumn χ (differenceProduct a h g) := by
  obtain ⟨V, o, s, e⟩ := near.sub_zero
  obtain ⟨δ, pos, inside⟩ := χ.hasCompactSupport.exists_cthickening_subset_open o s
  have lim : Tendsto (fun h : ℝ => (a.length:ℝ) * |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).const_mul (a.length:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const pos] with h hh
  have zero : cutColumn χ (differenceProduct a h (f - g)) = 0 := by
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (differenceProduct a h (f - g)),
      differenceProduct_zero_on e a h, Lp.coeFn_zero H 2 (volume : Measure (Euclid n))]
      with z hc hz h0
    rw [hc, h0, Pi.zero_apply]
    by_cases hs : z ∈ tsupport (⇑χ)
    · rw [hz fun y hy => inside (mem_cthickening_of_dist_le y z δ _ hs
        ((mem_closedBall.mp hy).trans hh.le)), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  rw [map_sub, ← tagCutMap_apply, map_sub, tagCutMap_apply, tagCutMap_apply] at zero
  exact sub_eq_zero.mp zero

/-- Localized products of difference quotients converge to the localized derivative. -/
theorem AgreeNear.tendsto_cut {χ : Cutoff n} {f g : Column n H}
    (near : AgreeNear (tsupport (⇑χ)) f g) (a : List (Fin n)) {J : Multiset (Fin n) → Column n H}
    (der : HasDerivativesBelow (a : Multiset (Fin n)) g J) :
    Tendsto (fun h => cutColumn χ (differenceProduct a h f)) (𝓝[≠] 0) (𝓝 (cutColumn χ (J a))) := by
  have lim := ((tagCutMap (H := H) χ).continuous.tendsto (J a)).comp
    (HasDerivativesBelow.tendsto_differenceProduct a der)
  refine Tendsto.congr' ?_ lim
  filter_upwards [near.cut_differenceProduct a] with h hh
  rw [hh, Function.comp_apply, tagCutMap_apply]

/-! ## Cutoffs with values in `[-1, 1]` -/

theorem cutColumn_norm_le_of_small {χ : Cutoff n} (small : ∀ x, |χ x| ≤ 1) (f : Column n H) :
    ‖cutColumn χ f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cutColumn_ae χ f] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (small x)

theorem cutColumn_comm (χ ψ : Cutoff n) (f : Column n H) :
    cutColumn χ (cutColumn ψ f) = cutColumn ψ (cutColumn χ f) := by
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (cutColumn ψ f), cutColumn_ae ψ (cutColumn χ f),
    cutColumn_ae ψ f, cutColumn_ae χ f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

theorem energyValue_norm_le (I : F →L[ℝ] H) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (z : energyGraph n I) : ‖energyValue I z‖ ≤ ‖z‖ := by
  have value : ‖energyValue I z‖ ≤ ‖energyTransverse I z‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [I.coeFn_compLpL (energyTransverse I z)] with x hx
    exact (congrArg norm hx).trans_le (contractive _)
  exact value.trans (WithLp.norm_fst_le _ z.val)

/-- For small steps a difference quotient of a column with a fixed compact support stays in a given
neighbourhood of that support. -/
private theorem cut_difference_of_support {χ ψ : Cutoff n} {U : Set (Euclid n)} (o : IsOpen U)
    (plateau : ∀ x ∈ U, ψ x = 1) (inside : tsupport (⇑χ) ⊆ U) (i : Fin n) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ f : Column n H,
      cutColumn ψ (coordinateDifference i (-h) (cutColumn χ f)) =
        coordinateDifference i (-h) (cutColumn χ f) := by
  obtain ⟨δ, pos, sub⟩ := χ.hasCompactSupport.exists_cthickening_subset_open o inside
  have lim : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const pos] with h hh f
  have zero : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ (tsupport (⇑χ))ᶜ → cutColumn χ f z = 0 := by
    filter_upwards [cutColumn_ae χ f] with z hz hs
    rw [hz, image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have away : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ Uᶜ →
      coordinateDifference i (-h) (cutColumn χ f) z = 0 := by
    refine coordinateDifference_zero_on zero i (-h) (compl_subset_compl.mpr inside) ?_
    intro z hz hs
    refine hz (sub (mem_cthickening_of_dist_le z _ δ _ hs ?_))
    have shift : ‖(-h) • EuclideanSpace.single i (1:ℝ)‖ = |h| := by simp [norm_smul]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, shift]
    exact hh.le
  apply Lp.ext
  filter_upwards [cutColumn_ae ψ (coordinateDifference i (-h) (cutColumn χ f)), away] with z hz ha
  rw [hz]
  by_cases hU : z ∈ U
  · rw [plateau z hU, one_smul]
  · rw [ha hU, smul_zero]

/-! ## Two elementary lemmas -/

private theorem le_of_sq_le_mul_add {x t l e : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (he : 0 ≤ e)
    (h : x ^ 2 ≤ t * (x + l) + (1/2) * l ^ 2 + e ^ 2) : x ≤ t + l + e := by
  nlinarith [mul_nonneg ht hl, mul_nonneg ht he, mul_nonneg hl he]

/-- A family in a Hilbert space with convergent norm bounds and a convergent image under a bounded
injection has a vector above the limit, with the limiting bound. -/
theorem exists_lift_of_tendsto {Q R : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    (ι : Q →L[ℝ] R) (inj : Function.Injective ι) {x : ℝ → Q} {b : ℝ → ℝ} {B : ℝ} {k : R}
    (lim : Tendsto b (𝓝[≠] 0) (𝓝 B)) (bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖x h‖ ≤ b h)
    (value : Tendsto (fun h => ι (x h)) (𝓝[≠] 0) (𝓝 k)) : ∃ y : Q, ι y = k ∧ ‖y‖ ≤ B := by
  have approx : ∀ η > 0, ∃ y : Q, ι y = k ∧ ‖y‖ ≤ B + η := by
    intro η hη
    have cap : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖x h‖ ≤ B + η := by
      filter_upwards [bound, lim.eventually_lt_const (lt_add_of_pos_right _ hη)] with h h₁ h₂
      exact h₁.trans h₂.le
    obtain ⟨y, hy, e⟩ := bounded_form_lift x _ cap ι k
      fun u => ((innerSL ℝ u).continuous.tendsto _).comp value
    exact ⟨y, e, hy⟩
  obtain ⟨y, e, _⟩ := approx 1 one_pos
  refine ⟨y, e, le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨y', e', hy'⟩ := approx η hη
  rwa [inj (e.trans e'.symm)]

/-! ## The contribution of a source -/

section Step

variable (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
  (χ : Cutoff n) (a : List (Fin n)) (w : energyGraph n I)

/-- The localized product of difference quotients `χ K P_h w`. -/
def localizedQuotient (h : ℝ) : energyGraph n I :=
  cutEnergy I χ (transverseMask I A K compat (coordinateEnergyProduct I (commonSteps a h) w))

/-- The norm of `|∇χ| f`. -/
def cutoffLoss (f : Column n H) : ℝ := Real.sqrt (∑ j, ‖cutColumn (cutDeriv j χ) f‖ ^ 2)

theorem cutoffLoss_nonneg (f : Column n H) : 0 ≤ cutoffLoss χ f := Real.sqrt_nonneg _

theorem cutoffLoss_sq (f : Column n H) :
    cutoffLoss χ f ^ 2 = ∑ j, ‖cutColumn (cutDeriv j χ) f‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cutDeriv_norm_le_loss (f : Column n H) (j : Fin n) :
    ‖cutColumn (cutDeriv j χ) f‖ ≤ cutoffLoss χ f :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖cutColumn (cutDeriv j χ) f‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The pairing of the source `P` with the localized difference quotient is at most `T` times its
energy norm, up to the term with the gradient of the cutoff and an error that vanishes with the
step. -/
def SourceCost (P : Column n H) (T : ℝ) : Prop :=
  ∃ t : ℝ → ℝ, (∀ h, 0 ≤ t h) ∧ Tendsto t (𝓝[≠] 0) (𝓝 T) ∧ ∀ᶠ h in 𝓝[≠] (0:ℝ),
    inner ℝ (differenceProduct a h P)
        (cutColumn χ (energyValue I (localizedQuotient I A K compat χ a w h))) ≤
      t h * (‖localizedQuotient I A K compat χ a w h‖ +
        cutoffLoss χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w))))

variable {I A K compat χ a w}

theorem SourceCost.add {P P' : Column n H} {T T' : ℝ} (h : SourceCost I A K compat χ a w P T)
    (h' : SourceCost I A K compat χ a w P' T') :
    SourceCost I A K compat χ a w (P + P') (T + T') := by
  obtain ⟨t, pos, lim, bd⟩ := h
  obtain ⟨t', pos', lim', bd'⟩ := h'
  refine ⟨fun h => t h + t' h, fun h => add_nonneg (pos h) (pos' h), lim.add lim', ?_⟩
  filter_upwards [bd, bd'] with h e e'
  rw [map_add, inner_add_left, add_mul]
  exact add_le_add e e'

theorem SourceCost.mono {P : Column n H} {T T' : ℝ} (h : SourceCost I A K compat χ a w P T)
    (le : T ≤ T') : SourceCost I A K compat χ a w P T' := by
  obtain ⟨t, pos, lim, bd⟩ := h
  refine ⟨fun h => t h + (T' - T), fun h => add_nonneg (pos h) (sub_nonneg.mpr le), ?_, ?_⟩
  · simpa using lim.add_const (T' - T)
  · filter_upwards [bd] with h e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sub_nonneg.mpr le))
      (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

theorem SourceCost.congr {P P' : Column n H} {T : ℝ} (h : SourceCost I A K compat χ a w P T)
    (near : AgreeNear (tsupport (⇑χ)) P' P) : SourceCost I A K compat χ a w P' T := by
  obtain ⟨t, pos, lim, bd⟩ := h
  refine ⟨t, pos, lim, ?_⟩
  filter_upwards [bd, near.cut_differenceProduct a] with h e eq
  rwa [← cutColumn_symmetric, eq, cutColumn_symmetric]

theorem localizedQuotient_value (h : ℝ) :
    energyValue I (localizedQuotient I A K compat χ a w h) =
      cutColumn χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w))) := by
  rw [localizedQuotient, cutEnergy_value, transverseMask_value, coordinateEnergyProduct_value,
    differenceProduct_fibre]

/-- The pairing of a source with the localized test function. -/
private theorem inner_localizedAdjoint (sym : K.toLinearMap.IsSymmetric) (G : Column n H) (h : ℝ) :
    inner ℝ G (energyValue I (localizedAdjointVector I A K compat χ (commonSteps a h) w)) =
      inner ℝ (differenceProduct a h (K.compLpL 2 volume G))
        (cutColumn χ (energyValue I (localizedQuotient I A K compat χ a w h))) := by
  rw [localizedAdjointVector, inner_adjointEnergyProduct_value, localizedQuotient_value]
  simp only [cutEnergy_value, transverseMask_value, coordinateEnergyProduct_value]
  rw [← differenceProduct_fibre K a h G, symmetric_column_pair K sym]
  simp only [cutColumn_compLp, differenceProduct_fibre]

/-- **A source with all the derivatives along `a`** contributes `‖χ ∂ᵃ P‖`. -/
theorem SourceCost.of_derivatives (contractive : ∀ f, ‖I f‖ ≤ ‖f‖) {P g : Column n H}
    {J : Multiset (Fin n) → Column n H} (near : AgreeNear (tsupport (⇑χ)) P g)
    (der : HasDerivativesBelow (a : Multiset (Fin n)) g J) :
    SourceCost I A K compat χ a w P ‖cutColumn χ (J a)‖ := by
  refine ⟨fun h => ‖cutColumn χ (differenceProduct a h P)‖,
    fun _ => norm_nonneg _, (near.tendsto_cut a der).norm, .of_forall fun h => ?_⟩
  rw [← cutColumn_symmetric]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (energyValue_norm_le I contractive _).trans (le_add_of_nonneg_right (cutoffLoss_nonneg _ _))

/-- **A source with one derivative fewer.** One coordinate of `a` is moved from the source onto
the test function, whose derivative the energy norm controls. The source is then measured on the
support of a wider cutoff `ψ`, with the derivatives along the other coordinates `b`. -/
theorem SourceCost.of_moved (small : ∀ x, |χ x| ≤ 1) {ψ : Cutoff n} {U : Set (Euclid n)}
    (open_plateau : IsOpen U) (plateau : ∀ x ∈ U, ψ x = 1) (inside : tsupport (⇑χ) ⊆ U)
    {i : Fin n} {b : List (Fin n)} (perm : a.Perm (i :: b)) {P g : Column n H}
    {J : Multiset (Fin n) → Column n H} (near : AgreeNear (tsupport (⇑ψ)) P g)
    (der : HasDerivativesBelow (b : Multiset (Fin n)) g J) :
    SourceCost I A K compat χ a w P (Real.sqrt 2 * ‖cutColumn ψ (J b)‖) := by
  refine ⟨fun h => Real.sqrt 2 * ‖cutColumn ψ (differenceProduct b h P)‖,
    fun _ => by positivity, (near.tendsto_cut b der).norm.const_mul _, ?_⟩
  filter_upwards [cut_difference_of_support (H := H) open_plateau plateau inside i] with h supported
  set z := localizedQuotient I A K compat χ a w h with hz
  set loss := cutoffLoss χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w)))
  have one_le : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have derivative : ‖coordinateDifference i (-h) (cutColumn χ (energyValue I z))‖ ≤
      Real.sqrt 2 * (‖z‖ + loss) := by
    refine ((HasCoordinateDerivative.of_weakGradient (cutColumn_gradient χ _ _
      (energyValue_gradient I z)) i).norm_difference_le (-h)).trans ((norm_add_le _ _).trans ?_)
    have first : ‖cutColumn (cutDeriv i χ) (energyValue I z)‖ ≤ loss := by
      rw [hz, localizedQuotient_value, cutColumn_comm]
      exact (cutColumn_norm_le_of_small small _).trans (cutDeriv_norm_le_loss χ _ i)
    have second : ‖cutColumn χ (energyGradient I i z)‖ ≤ Real.sqrt 2 * ‖z‖ :=
      (cutColumn_norm_le_of_small small _).trans (((energyGradient I i).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _)))
    nlinarith [cutoffLoss_nonneg χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w)))]
  rw [differenceProduct_perm perm, differenceProduct_cons,
    coordinateDifference_apply, difference_adjoint, ← coordinateDifference_apply,
    ← supported, ← cutColumn_symmetric]
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left derivative (norm_nonneg _)).trans_eq ?_))
  ring

variable (I A K compat χ a w)

/-- For small steps the test function has its support in the open set and vanishes in the holes.
-/
private theorem eventually_admissible {N : H →L[ℝ] H} (fixed : ∀ f, N (K f) = K f)
    {U : Set (Euclid n)} (openU : IsOpen U) (inside : tsupport (⇑χ) ⊆ U) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), let θ := localizedAdjointVector I A K compat χ (commonSteps a h) w
      InteriorEnergyTest I U θ ∧
        ∀ᵐ z ∂(volume : Measure (Euclid n)), N (energyValue I θ z) = energyValue I θ z := by
  obtain ⟨δ, pos, sub⟩ := χ.hasCompactSupport.exists_cthickening_subset_open openU inside
  have lim : Tendsto (fun h : ℝ => (a.length:ℝ) * |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).const_mul (a.length:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const pos] with h hh
  have total : ((commonSteps a h).map fun s => ‖s.shift‖).sum = a.length * |h| := by
    simp [commonSteps, Function.comp_def, CoordinateStep.shift, norm_smul]
  exact localizedAdjointVector_spec I A K N compat fixed χ (commonSteps a h) w
    (D := U) (margin := δ) (total.trans_le hh.le) fun x hx y hy =>
      sub (mem_cthickening_of_dist_le y x δ _ hx (mem_closedBall.mp hy))

/-- The estimate at a fixed step. -/
private theorem localizedQuotient_norm_le (E : H →L[ℝ] Y) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖E (I f)‖ ^ 2) (h : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (source : inner ℝ w (localizedAdjointVector I A K compat χ (commonSteps a h) w) ≤
      t * (‖localizedQuotient I A K compat χ a w h‖ +
        cutoffLoss χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w))))) :
    ‖localizedQuotient I A K compat χ a w h‖ ≤
      t + cutoffLoss χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w))) +
        ‖cutColumn χ (differenceProduct a h (E.compLpL 2 volume (energyValue I w)))‖ := by
  have energy := quotient_energy_le I A K E compat sym ims χ (commonSteps a h) w
  rw [coordinateEnergyProduct_value, differenceProduct_fibre, differenceProduct_fibre,
    ← cutoffLoss_sq] at energy
  exact le_of_sq_le_mul_add ht (cutoffLoss_nonneg χ _) (norm_nonneg _)
    (energy.trans (add_le_add_left (add_le_add_left source _) _))

attribute [local instance] GraphTransport.graphInner in
/-- **The localized energy step.** If `w` solves the equation with source `G` for the test
functions with support in `U` that vanish in the holes, then `χ ∂ᵃ K w` has finite energy, with
the norm bounded by the contribution of the source and the two localization errors. -/
theorem localized_energy_step (E : H →L[ℝ] Y) (N : H →L[ℝ] H) (inj : Function.Injective I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖E (I f)‖ ^ 2)
    (fixed : ∀ f, N (K f) = K f) {G : Column n H} {U : Set (Euclid n)} (openU : IsOpen U)
    (inside : tsupport (⇑χ) ⊆ U)
    (law : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ z ∂(volume : Measure (Euclid n)), N (energyValue I θ z) = energyValue I θ z) →
      inner ℝ w θ = inner ℝ G (energyValue I θ))
    {T : ℝ} (cost : SourceCost I A K compat χ a w (K.compLpL 2 volume G) T)
    {f : Column n H} {J : Multiset (Fin n) → Column n H}
    (near : AgreeNear (tsupport (⇑χ)) (K.compLpL 2 volume (energyValue I w)) f)
    (der : HasDerivativesBelow (a : Multiset (Fin n)) f J)
    {e : Column n Y} {L : Multiset (Fin n) → Column n Y}
    (near' : AgreeNear (tsupport (⇑χ)) (E.compLpL 2 volume (energyValue I w)) e)
    (der' : HasDerivativesBelow (a : Multiset (Fin n)) e L) :
    ∃ z : energyGraph n I, energyValue I z = cutColumn χ (J a) ∧
      ‖z‖ ≤ T + cutoffLoss χ (J a) + ‖cutColumn χ (L a)‖ := by
  obtain ⟨t, nonneg, tlim, source⟩ := cost
  have value : Tendsto (fun h => energyValue I (localizedQuotient I A K compat χ a w h))
      (𝓝[≠] 0) (𝓝 (cutColumn χ (J a))) := by
    simpa only [localizedQuotient_value] using near.tendsto_cut a der
  have lossLim : Tendsto (fun h => cutoffLoss χ (differenceProduct a h
      (K.compLpL 2 volume (energyValue I w)))) (𝓝[≠] 0) (𝓝 (cutoffLoss χ (J a))) := by
    refine (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun j _ => ?_)
    exact ((near.mono (tsupport_fderiv_apply_subset ℝ _)).tendsto_cut
      (χ := cutDeriv j χ) a der).norm.pow 2
  have bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖localizedQuotient I A K compat χ a w h‖ ≤
      t h + cutoffLoss χ (differenceProduct a h (K.compLpL 2 volume (energyValue I w))) +
        ‖cutColumn χ (differenceProduct a h (E.compLpL 2 volume (energyValue I w)))‖ := by
    filter_upwards [source, eventually_admissible I A K compat χ a w fixed openU inside] with h hp
        hi
    exact localizedQuotient_norm_le I A K compat χ a w E sym ims h (nonneg h)
      ((law _ hi.1 hi.2).trans_le ((inner_localizedAdjoint sym G h).trans_le hp))
  have lim : Tendsto (fun h => t h + cutoffLoss χ (differenceProduct a h
      (K.compLpL 2 volume (energyValue I w))) + ‖cutColumn χ (differenceProduct a h
      (E.compLpL 2 volume (energyValue I w)))‖) (𝓝[≠] 0)
      (𝓝 (T + cutoffLoss χ (J a) + ‖cutColumn χ (L a)‖)) :=
    (tlim.add lossLim).add (near'.tendsto_cut a der').norm
  exact exists_lift_of_tendsto (energyValue I) (energyValue_injective I inj) lim bound value

end Step

end ThermalCrystals.Ground.LiftRegularity
