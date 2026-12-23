module

public import ThermalCrystals.Ground.TwoHoleJetNorm
public import ThermalCrystals.Ground.LocalSobolevJet
public import ThermalCrystals.Ground.SobolevTraceEmbedding
public import ThermalCrystals.Ground.HilbertSobolevCutoff

/-!
# Bound of a function in `H²` of a ball

In `ℝ³` a function in `H²` of a ball, with values in a Hilbert space, is bounded almost everywhere
on the ball of half the radius by a constant times its norm. The function is multiplied by a smooth
cutoff that is one on the smaller ball, and the embedding of `H²` on the whole space is
applied to the product.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground

namespace LocalJetHolder

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The product of a function that is square integrable on a set with a continuous function whose
compact support lies in the set is integrable. -/
theorem integrable_test_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {U : Set E} (hU : MeasurableSet U) {f : E → H} (hf : MemLp f 2 (volume.restrict U))
    {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable (fun x => g x • f x) := by
  have hi : MemLp (U.indicator f) 2 volume := (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 hf
  apply ((hi.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hc).congr
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
  · simp only [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]

/-- The product of a function in `L²(U)` with a continuous function whose compact support lies in
`U` is in `L²`. -/
theorem loc_mul_memLp {U : Set (Euclid n)} (hU : MeasurableSet U) {a : Euclid n → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ U) {u : Euclid n → H}
    (hu : MemLp u 2 (volume.restrict U)) : MemLp (fun x => a x • u x) 2 volume := by
  have hi : MemLp (U.indicator u) 2 volume := (memLp_indicator_iff_restrict hU.nullMeasurableSet).2 hu
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ha
  have heq : (fun x => a x • u x) = fun x => a x • U.indicator u x := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  rw [heq]
  refine hi.of_le_mul (c := C) (f := fun x => a x • U.indicator u x)
    (ha.aestronglyMeasurable.smul hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The product rule for a function that is weakly differentiable on an open set `U` and a smooth
function with compact support in `U`. The product is weakly differentiable on the whole space. -/
theorem local_smul_weak {U : Set (Euclid n)} (hU : MeasurableSet U) {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ j, MemLp (g j) 2 (volume.restrict U))
    (hw : ∀ φ : Euclid n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ v : Euclid n, ∫ x, fderiv ℝ φ x v • f x = -∫ x, φ x • ∑ j, v j • g j x)
    {χ : Euclid n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    HasHilbertWeakGradientN (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hcφ v
  let d := fun (a : Euclid n → ℝ) (x : Euclid n) => fderiv ℝ a x v
  have hd (a : Euclid n → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hw (fun x => φ x * χ x) (hφ.mul hχ) hcφ.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := χ)).trans hs) v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := integrable_test_smul hU hf
    ((hd φ hφ).mul hχ.continuous) (hcφ.fderiv_apply ℝ v).mul_right
    ((tsupport_mul_subset_right (f := d φ) (g := χ)).trans hs)
  have hiB : Integrable B := integrable_test_smul hU hf
    (hφ.continuous.mul (hd χ hχ)) (hc.fderiv_apply ℝ v).mul_left
    ((tsupport_mul_subset_right (f := φ) (g := d χ)).trans
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A,B,d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hs' (x : Euclid n) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B,C,d, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [fderiv_eq_sum_axes]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  simp_rw [hs']
  rw [hl]
  have hsum : MemLp (fun x => ∑ j, v j • g j x) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun j _ => (hg j).const_smul (v j)
  have hiC : Integrable C := integrable_test_smul hU hsum
    (hφ.continuous.mul hχ.continuous) hcφ.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := χ)).trans hs)
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

/-! ## The cutoff -/

/-- There is a smooth cutoff supported in the ball of radius `s` that is one on the closed ball of
radius `s / 2`. -/
theorem exists_local_cutoff (n : ℕ) (s : ℝ) (hs : 0 < s) : ∃ χ : Euclid n → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ ball (0 : Euclid n) s ∧ ∀ x, ‖x‖ ≤ s / 2 → χ x = 1 := by
  have hd : 0 < 5 * s ^ 2 / 16 := by positivity
  let χ : Euclid n → ℝ := fun x => Real.smoothTransition ((9 * s ^ 2 / 16 - ‖x‖ ^ 2) / (5 * s ^ 2 / 16))
  have hz : ∀ x : Euclid n, 3 * s / 4 ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hd.le
    have : (3 * s / 4) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    nlinarith
  have hsub : tsupport χ ⊆ closedBall (0 : Euclid n) (3 * s / 4) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hxn
    rw [mem_closedBall, dist_zero_right, not_le] at hxn
    exact hx (hz x hxn.le)
  refine ⟨χ, ?_, ?_, hsub.trans (closedBall_subset_ball (by linarith)), ?_⟩
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport χ).trans hsub)
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hd]
    have : ‖x‖ ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith

/-! ## The derivatives of the product with a cutoff -/

/-- The derivatives of order at most two of `χ • J []` by the product rule, and zero for longer
words. The word `[i, j]` stands for the derivative in direction `i` of the derivative in direction
`j`. -/
def cutJet {n : ℕ} (χ : Euclid n → ℝ) (J : List (Fin n) → Euclid n → H) : List (Fin n) → Euclid n → H
  | [] => fun x => χ x • J [] x
  | [j] => fun x => hardyCartesianDerivative χ [j] x • J [] x + χ x • J [j] x
  | [i, j] => fun x =>
      (hardyCartesianDerivative χ [i, j] x • J [] x + hardyCartesianDerivative χ [j] x • J [i] x) +
      (hardyCartesianDerivative χ [i] x • J [j] x + χ x • J [i, j] x)
  | _ :: _ :: _ :: _ => fun _ => 0

private theorem tsupport_hcd_subset {n : ℕ} {χ : Euclid n → ℝ} (w : List (Fin n)) :
    tsupport (hardyCartesianDerivative χ w) ⊆ tsupport χ := by
  induction w with
  | nil => exact subset_rfl
  | cons j w ih => exact (tsupport_fderiv_apply_subset ℝ _).trans ih

/-- The product of a function in `H²` of a ball with a cutoff supported inside the ball is in `H²`
of the whole space. -/
theorem cutJet_isJet {n : ℕ} {s : ℝ} {J : List (Fin n) → Euclid n → H}
    (hJ : IsHilbertSobolevJetOn (ball (0 : Euclid n) s) 2 J) {χ : Euclid n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball (0 : Euclid n) s) :
    IsHilbertSobolevJet 2 (cutJet χ J) := by
  have hm : MeasurableSet (ball (0 : Euclid n) s) := measurableSet_ball
  have hsm (w : List (Fin n)) : ContDiff ℝ ∞ (hardyCartesianDerivative χ w) :=
    hardyCartesianDerivative_smooth hχ w
  have hcp (w : List (Fin n)) : HasCompactSupport (hardyCartesianDerivative χ w) :=
    hardyCartesianDerivative_compact hc w
  have hts (w : List (Fin n)) : tsupport (hardyCartesianDerivative χ w) ⊆ ball (0 : Euclid n) s :=
    (tsupport_hcd_subset w).trans hs
  -- products
  have P (w : List (Fin n)) (u : List (Fin n)) (hu : u.length ≤ 2) :
      MemLp (fun x => hardyCartesianDerivative χ w x • J u x) 2 volume :=
    loc_mul_memLp hm (hsm w).continuous (hcp w) (hts w) (hJ.memLp u hu)
  constructor
  · intro w hw
    rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, w⟩⟩⟩
    · exact P [] [] (by simp)
    · exact (P [i] [] (by simp)).add (P [] [i] (by simp))
    · exact ((P [i, j] [] (by simp)).add (P [j] [i] (by simp))).add
        ((P [i] [j] (by simp)).add (P [] [i, j] (by simp)))
    · simp at hw
  · intro w hw
    rcases w with _ | ⟨j, _ | ⟨i, w⟩⟩
    · exact local_smul_weak hm (hJ.memLp [] (by simp)) (fun j => hJ.memLp [j] (by simp))
        (hJ.weak [] (by simp)) hχ hc hs
    · have wu := local_smul_weak hm (hJ.memLp [] (by simp)) (fun i => hJ.memLp [i] (by simp))
        (hJ.weak [] (by simp)) (hsm [j]) (hcp [j]) (hts [j])
      have wv := local_smul_weak hm (hJ.memLp [j] (by simp)) (fun i => hJ.memLp [i, j] (by simp))
        (hJ.weak [j] (by simp)) hχ hc hs
      refine HasHilbertWeakGradientN_add (P [j] [] (by simp)) (P [] [j] (by simp)) (fun i => ?_) (fun i => ?_) wu wv
      · exact (P [i, j] [] (by simp)).add (P [j] [i] (by simp))
      · exact (P [i] [j] (by simp)).add (P [] [i, j] (by simp))
    · simp at hw

/-! ## Bounds of the product with a cutoff -/

omit [InnerProductSpace ℝ H] in
private theorem sq_add_le {p q : H} : ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have := norm_add_le p q
  nlinarith [norm_nonneg p, norm_nonneg q, sq_nonneg (‖p‖ - ‖q‖), norm_nonneg (p + q)]

omit [InnerProductSpace ℝ H] in
private theorem sq_add4_le {p q r t : H} :
    ‖(p + q) + (r + t)‖ ^ 2 ≤ 4 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖t‖ ^ 2) := by
  have h1 := sq_add_le (p := p + q) (q := r + t)
  have h2 := sq_add_le (p := p) (q := q)
  have h3 := sq_add_le (p := r) (q := t)
  nlinarith

/-- Pointwise bound of one term of the product rule. -/
private theorem term_sq_le {U : Set (Euclid n)} {a : Euclid n → ℝ} {M : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ M) (hz : ∀ x, x ∉ U → a x = 0) (f : Euclid n → H) (x : Euclid n) :
    ‖a x • f x‖ ^ 2 ≤ M ^ 2 * U.indicator (fun y => ‖f y‖ ^ 2) x := by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha x) 2) (by positivity)
  · rw [hz x hx]
    simpa using mul_nonneg (sq_nonneg M) (Set.indicator_nonneg (fun y _ => sq_nonneg ‖f y‖) x)

/-- The `L²` norms of the product and of its second derivatives are bounded by the `H²` norm on
the ball. -/
theorem cutJet_energy {n : ℕ} {s : ℝ} {J : List (Fin n) → Euclid n → H}
    (hJ : IsHilbertSobolevJetOn (ball (0 : Euclid n) s) 2 J) {χ : Euclid n → ℝ}
    (hs : tsupport χ ⊆ ball (0 : Euclid n) s) {M : ℝ}
    (h0 : ∀ x, ‖χ x‖ ≤ M) (h1 : ∀ j x, ‖hardyCartesianDerivative χ [j] x‖ ≤ M)
    (h2 : ∀ i j x, ‖hardyCartesianDerivative χ [i, j] x‖ ≤ M) :
    hardyJetIntegral (cutJet χ J) 0 [] + hardyJetIntegral (cutJet χ J) 2 [] ≤
      (M ^ 2 * (4 * ((n : ℝ) + 1) ^ 2 + 1)) * localJetNormSq (ball (0 : Euclid n) s) J 2 := by
  have hm : MeasurableSet (ball (0 : Euclid n) s) := measurableSet_ball
  have hz (w : List (Fin n)) (x : Euclid n) (hx : x ∉ ball (0 : Euclid n) s) :
      hardyCartesianDerivative χ w x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx ((tsupport_hcd_subset w |>.trans hs) h))
  have hz0 (x : Euclid n) (hx : x ∉ ball (0 : Euclid n) s) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  let g : List (Fin n) → Euclid n → ℝ := fun u => (ball (0 : Euclid n) s).indicator (fun y => ‖J u y‖ ^ 2)
  have hg0 (u) (x) : 0 ≤ g u x := Set.indicator_nonneg (fun y _ => sq_nonneg _) x
  have hgi (u : List (Fin n)) (hu : u.length ≤ 2) : Integrable (g u) :=
    (integrable_indicator_iff hm).2 ((hJ.memLp u hu).integrable_norm_pow (by norm_num))
  have hgint (u : List (Fin n)) : ∫ x, g u x = ∫ x in ball (0 : Euclid n) s, ‖J u x‖ ^ 2 :=
    integral_indicator hm
  have hL (u : List (Fin n)) : 0 ≤ ∫ x in ball (0 : Euclid n) s, ‖J u x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have tb (a : Euclid n → ℝ) (ha : ∀ x, ‖a x‖ ≤ M) (hza : ∀ x, x ∉ ball (0 : Euclid n) s → a x = 0)
      (u : List (Fin n)) (x : Euclid n) : ‖a x • J u x‖ ^ 2 ≤ M ^ 2 * g u x :=
    term_sq_le ha hza (J u) x
  have K1 (x : Euclid n) : ‖cutJet χ J [] x‖ ^ 2 ≤ M ^ 2 * g [] x := tb χ h0 hz0 [] x
  have K2 (i j : Fin n) (x : Euclid n) : ‖cutJet χ J [i, j] x‖ ^ 2 ≤
      4 * (M ^ 2 * g [] x + M ^ 2 * g [i] x + M ^ 2 * g [j] x + M ^ 2 * g [i, j] x) := by
    have e1 := tb (hardyCartesianDerivative χ [i, j]) (h2 i j) (hz _) [] x
    have e2 := tb (hardyCartesianDerivative χ [j]) (h1 j) (hz _) [i] x
    have e3 := tb (hardyCartesianDerivative χ [i]) (h1 i) (hz _) [j] x
    have e4 := tb χ h0 hz0 [i, j] x
    exact sq_add4_le.trans (by linarith)
  -- order 0
  have I0 : hardyJetIntegral (cutJet χ J) 0 [] ≤ M ^ 2 * ∫ x in ball (0 : Euclid n) s, ‖J [] x‖ ^ 2 := by
    show ∫ x, ‖cutJet χ J [] x‖ ^ 2 ≤ _
    rw [← hgint, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      ((hgi [] (by simp)).const_mul _) (ae_of_all _ K1)
  -- order 2
  have I2 (i j : Fin n) : ∫ x, ‖cutJet χ J [i, j] x‖ ^ 2 ≤ 4 * M ^ 2 *
      ((∫ x in ball (0 : Euclid n) s, ‖J [] x‖ ^ 2) + (∫ x in ball (0 : Euclid n) s, ‖J [i] x‖ ^ 2) +
        (∫ x in ball (0 : Euclid n) s, ‖J [j] x‖ ^ 2) + ∫ x in ball (0 : Euclid n) s, ‖J [i, j] x‖ ^ 2) := by
    rw [← hgint, ← hgint, ← hgint, ← hgint]
    have hA : Integrable (fun x => M ^ 2 * g [] x) := (hgi [] (by simp)).const_mul _
    have hB : Integrable (fun x => M ^ 2 * g [i] x) := (hgi [i] (by simp)).const_mul _
    have hC : Integrable (fun x => M ^ 2 * g [j] x) := (hgi [j] (by simp)).const_mul _
    have hD : Integrable (fun x => M ^ 2 * g [i, j] x) := (hgi [i, j] (by simp)).const_mul _
    have hAB : Integrable (fun x => M ^ 2 * g [] x + M ^ 2 * g [i] x) := hA.add hB
    have hABC : Integrable (fun x => M ^ 2 * g [] x + M ^ 2 * g [i] x + M ^ 2 * g [j] x) :=
      hAB.add hC
    have hABCD : Integrable (fun x => M ^ 2 * g [] x + M ^ 2 * g [i] x + M ^ 2 * g [j] x +
        M ^ 2 * g [i, j] x) := hABC.add hD
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hABCD.const_mul 4)
      (ae_of_all _ (K2 i j))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add hABC hD, integral_add hAB hC, integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have e2 : hardyJetIntegral (cutJet χ J) 2 [] =
      ∑ a, ∑ b, ∫ x, ‖cutJet χ J [b, a] x‖ ^ 2 := rfl
  set ℓ0 := ∫ x in ball (0 : Euclid n) s, ‖J [] x‖ ^ 2 with hℓ0
  set S1 := ∑ j, ∫ x in ball (0 : Euclid n) s, ‖J [j] x‖ ^ 2 with hS1
  set L2 := ∑ a, ∑ b, ∫ x in ball (0 : Euclid n) s, ‖J [b, a] x‖ ^ 2 with hL2
  have eN : localJetNormSq (ball (0 : Euclid n) s) J 2 = ℓ0 + S1 + L2 := by
    simp only [localJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      localJetIntegral]
    rfl
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun j _ => hL _
  have hL2nn : 0 ≤ L2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hL _
  have hℓ0nn : 0 ≤ ℓ0 := hL _
  have step : ∑ a, ∑ b, ∫ x, ‖cutJet χ J [b, a] x‖ ^ 2 ≤
      ∑ a : Fin n, ∑ b : Fin n, 4 * M ^ 2 * (ℓ0 + (∫ x in ball (0 : Euclid n) s, ‖J [b] x‖ ^ 2) +
        (∫ x in ball (0 : Euclid n) s, ‖J [a] x‖ ^ 2) + ∫ x in ball (0 : Euclid n) s, ‖J [b, a] x‖ ^ 2) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => I2 b a
  have hexp : ∑ a : Fin n, ∑ b : Fin n, 4 * M ^ 2 * (ℓ0 +
        (∫ x in ball (0 : Euclid n) s, ‖J [b] x‖ ^ 2) + (∫ x in ball (0 : Euclid n) s, ‖J [a] x‖ ^ 2) +
        ∫ x in ball (0 : Euclid n) s, ‖J [b, a] x‖ ^ 2) =
      4 * M ^ 2 * ((n : ℝ) ^ 2 * ℓ0 + 2 * n * S1 + L2) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hS1, ← hL2]
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  rw [e2, eN]
  have key : ((n : ℝ) ^ 2 * ℓ0 + 2 * n * S1 + L2) ≤ ((n : ℝ) + 1) ^ 2 * (ℓ0 + S1 + L2) := by
    nlinarith [mul_nonneg hn hℓ0nn, mul_nonneg hn hS1nn, hℓ0nn, hS1nn, hL2nn]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 4 * M ^ 2)
  nlinarith [mul_nonneg hM2 hℓ0nn, mul_nonneg hM2 hS1nn, mul_nonneg hM2 hL2nn]

/-- Bounds of a cutoff and its first two derivatives. -/
theorem exists_cutoff_bounds {n : ℕ} {χ : Euclid n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖χ x‖ ≤ M) ∧ (∀ j x, ‖hardyCartesianDerivative χ [j] x‖ ≤ M) ∧
      (∀ i j x, ‖hardyCartesianDerivative χ [i, j] x‖ ≤ M) := by
  have hb : ∀ w : List (Fin n), ∃ B : ℝ, ∀ x, ‖hardyCartesianDerivative χ w x‖ ≤ B := fun w =>
    (hardyCartesianDerivative_compact hc w).exists_bound_of_continuous
      (hardyCartesianDerivative_smooth hχ w).continuous
  choose B hB using hb
  refine ⟨|B []| + ∑ j, |B [j]| + ∑ i, ∑ j, |B [i, j]|, by positivity, ?_, ?_, ?_⟩
  · intro x
    have h1 : ‖χ x‖ ≤ |B []| := (hB [] x).trans (le_abs_self _)
    have h2 : 0 ≤ ∑ j, |B [j]| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ i, ∑ j, |B [i, j]| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · intro j x
    have h1 : ‖hardyCartesianDerivative χ [j] x‖ ≤ |B [j]| := (hB [j] x).trans (le_abs_self _)
    have h2 : |B [j]| ≤ ∑ j, |B [j]| :=
      Finset.single_le_sum (f := fun j => |B [j]|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : 0 ≤ ∑ i, ∑ j, |B [i, j]| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [abs_nonneg (B [])]
  · intro i j x
    have h1 : ‖hardyCartesianDerivative χ [i, j] x‖ ≤ |B [i, j]| := (hB [i, j] x).trans (le_abs_self _)
    have h2 : |B [i, j]| ≤ ∑ j, |B [i, j]| :=
      Finset.single_le_sum (f := fun j => |B [i, j]|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j, |B [i, j]| ≤ ∑ i, ∑ j, |B [i, j]| :=
      Finset.single_le_sum (f := fun i => ∑ j, |B [i, j]|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 : 0 ≤ ∑ j, |B [j]| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [abs_nonneg (B [])]

end LocalJetHolder

/-- **Bound of a function in `H²` of a ball in `ℝ³`** with values in a Hilbert space, on the ball of
half the radius. -/
theorem local_sobolev_bound :
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
        [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 J →
        ∀ᵐ y ∂(volume.restrict (ball (0 : Phys) (s / 2))),
          ‖J [] y‖ ^ 2 ≤ C * localJetNormSq (ball (0 : Phys) s) J 2 := by
  intro s hs
  obtain ⟨χ, hχ, hc, hsub, hone⟩ := LocalJetHolder.exists_local_cutoff 3 s hs
  obtain ⟨M, hM, h0, h1, h2⟩ := LocalJetHolder.exists_cutoff_bounds hχ hc
  obtain ⟨Ce, hCe, he⟩ := jet_embedding 3 2 (by norm_num)
  let Q : ℝ := M ^ 2 * (4 * (((3 : ℕ) : ℝ) + 1) ^ 2 + 1)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨Ce * Q, by positivity, ?_⟩
  intro H _ _ _ _ _ J hJ
  have hjet := LocalJetHolder.cutJet_isJet hJ hχ hc hsub
  have hen := LocalJetHolder.cutJet_energy hJ hsub h0 h1 h2
  obtain ⟨-, hae, hsup⟩ := he H (LocalJetHolder.cutJet χ J) hjet
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with x hx hxm
  have hχx : χ x = 1 := hone x (mem_ball_zero_iff.mp hxm).le
  have hJx : hilbertRep (LocalJetHolder.cutJet χ J []) x = J [] x := by
    rw [hx]
    simp [LocalJetHolder.cutJet, hχx]
  have h := hsup 1 one_pos x
  simp only [one_pow, div_one, one_mul] at h
  rw [← hJx, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hen hCe)

end ThermalCrystals.Ground
