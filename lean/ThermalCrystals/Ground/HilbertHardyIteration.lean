import ThermalCrystals.Ground.HilbertHardyCutoffs
import ThermalCrystals.Ground.HilbertSobolevJet

/-! # Iterated Euclidean Hardy inequality and Cartesian weak Sobolev jets -/

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared-norm Hardy constant, including order zero. -/
def hardyIterationConstant (n p : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range p, ENNReal.ofReal ((2 / ((n:ℝ)-2*((j:ℝ)+1))) ^ 2)

private theorem weighted_gradient_split {n : ℕ} {G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∀ j, Measurable (G j)) (hp : ∀ j x, 0 ≤ G j x) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, G j x) * ‖x‖^s)) =
      ∑ j, ∫⁻ x, ENNReal.ofReal (G j x * ‖x‖^s) := by
  rw [← lintegral_finsetSum (f := fun i x => ENNReal.ofReal (G i x * ‖x‖^s)) Finset.univ (fun i _ => ENNReal.measurable_ofReal.comp
    ((hm i).mul (measurable_norm.pow_const s)))]
  refine lintegral_congr fun x => ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => mul_nonneg (hp i x) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Iterating the one-step inequality on smooth functions requires only the highest-order
Cartesian seminorm on the right. -/
theorem hilbert_hardy_iterate_smooth {m p : ℕ} (hdim : 2*p < m+1)
    (J : List (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)) → H) (w : List (Fin (m+1)))
    (hd : ∀ z, ContDiff ℝ 1 (J z))
    (hmL : ∀ z : List (Fin (m+1)), z.length < w.length + p → MemLp (J z) 2 volume)
    (hj : ∀ z j x, fderiv ℝ (J z) x (EuclideanSpace.single j (1:ℝ)) = J (j::z) x) :
    ∫⁻ x, ENNReal.ofReal (‖J w x‖ ^ 2 * ‖x‖ ^ (-(2*(p:ℝ)))) ≤
      hardyIterationConstant (m+1) p * hardyJetEnergy J p w := by
  induction p generalizing w with
  | zero => simp [hardyJetEnergy, hardyIterationConstant]
  | succ p ih =>
    have hm : (2:ℝ)*p + 2 < (m:ℝ)+1 := by exact_mod_cast (by omega : 2*p+2 < m+1)
    have h := HardyCutoff.smooth_step_L2 m (p:ℝ) (Nat.cast_nonneg _) (by linarith) (hd w) (hmL w (by omega))
    change _ ≤ _ * ∫⁻ x, ENNReal.ofReal ((∑ j, ‖fderiv ℝ (J w) x (EuclideanSpace.single j (1:ℝ))‖^2) * _) at h
    simp_rw [hj] at h
    rw [weighted_gradient_split (G := fun j x => ‖J (j::w) x‖^2)
      (fun j => ((hd _).continuous.norm.pow 2).measurable) (fun j x => sq_nonneg _)] at h
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ih (by omega) (j::w) (fun z hz => hmL z (by simp only [List.length_cons] at hz; omega)))
    rw [← Finset.mul_sum] at hsum
    have ha : - (2 * ((p+1:ℕ):ℝ)) = - (2*(p:ℝ)+2) := by push_cast; ring
    rw [ha]
    refine h.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    simp only [hardyJetEnergy, hardyIterationConstant, Finset.prod_range_succ]
    have he : (m:ℝ)-2*p-1 = ((m+1:ℕ):ℝ)-2*((p:ℝ)+1) := by push_cast; ring
    rw [he]
    ac_rfl


/-- The smooth Cartesian jet in the same coordinate order as the weak Sobolev jet. -/
def hardyCartesianDerivative (f : EuclideanSpace ℝ (Fin n) → H) :
    List (Fin n) → EuclideanSpace ℝ (Fin n) → H
  | [] => f
  | j :: w => fun x => fderiv ℝ (hardyCartesianDerivative f w) x (EuclideanSpace.single j (1:ℝ))

theorem hardyCartesianDerivative_smooth {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin n)) : ContDiff ℝ ∞ (hardyCartesianDerivative f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hardyCartesianDerivative_compact {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : HasCompactSupport f) (w : List (Fin n)) : HasCompactSupport (hardyCartesianDerivative f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.fderiv_apply ℝ _

/-- For a smooth even function the first derivative at zero is identically zero. -/
theorem hardyCartesianDerivative_even_zero {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : DifferentiableAt ℝ f 0) (he : ∀ x, f (-x) = f x) (j : Fin n) :
    hardyCartesianDerivative f [j] 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hmap : (fun x : E => f (-x)) = f := funext he
  have hn : HasFDerivAt (fun x : E => -x) (-ContinuousLinearMap.id ℝ E) 0 := (hasFDerivAt_id 0).neg
  have h := (show HasFDerivAt f (fderiv ℝ f 0) (- (0 : E)) by simpa using hf.hasFDerivAt).comp 0 hn
  have h' : HasFDerivAt f ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ E)) 0 := by
    simpa only [Function.comp_def, hmap] using h
  have hh := congrArg (fun A : E →L[ℝ] H => A (EuclideanSpace.single j (1:ℝ))) h'.fderiv
  have hv : fderiv ℝ f 0 (EuclideanSpace.single j (1:ℝ)) =
      -(fderiv ℝ f 0 (EuclideanSpace.single j (1:ℝ))) := by simpa using hh
  have htwo : (2:ℝ) • fderiv ℝ f 0 (EuclideanSpace.single j (1:ℝ)) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hv.symm
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The extra Hardy step for the Cartesian gradient in dimension 2k+3. It suffices that every
first Cartesian derivative vanishes at the origin, as happens for smooth even functions. -/
theorem hilbert_hardy_gradient_top_smooth (k : ℕ)
    {f : EuclideanSpace ℝ (Fin (2*k+3)) → H} (hf : ContDiff ℝ ∞ f)
    (hm : ∀ z : List (Fin (2*k+3)), z.length < k+3 → MemLp (hardyCartesianDerivative f z) 2 volume)
    (h0 : ∀ j, hardyCartesianDerivative f [j] 0 = 0) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, ‖hardyCartesianDerivative f [j] x‖^2) *
      ‖x‖ ^ (-(2*((k:ℝ)+2))))) ≤
      (4 * hardyIterationConstant (2*k+3) (k+1)) * hardyJetEnergy (hardyCartesianDerivative f) (k+3) [] := by
  let J := hardyCartesianDerivative f
  have hd (z) : ContDiff ℝ 1 (J z) := (hardyCartesianDerivative_smooth hf z).of_le (by simp)
  have hj (w) (i) (x) : fderiv ℝ (J w) x (EuclideanSpace.single i (1:ℝ)) = J (i::w) x := rfl
  rw [weighted_gradient_split (G := fun j x => ‖hardyCartesianDerivative f [j] x‖^2)
    (fun j => ((hd [j]).continuous.norm.pow 2).measurable) (fun j x => sq_nonneg _)]
  change _ ≤ _ * ∑ j, hardyJetEnergy J (k+2) [j]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hilbert_hardy_vanishing_step (2*k+2) (hd [j]) (h0 j)
  have hleft : -(((2*k+2:ℕ):ℝ)+2) = -(2*((k:ℝ)+2)) := by push_cast; ring
  have hright : -((2*k+2:ℕ):ℝ) = -(2*((k+1:ℕ):ℝ)) := by push_cast; ring
  rw [hleft, hright] at h
  simp_rw [hj] at h
  rw [weighted_gradient_split (G := fun l x => ‖J (l::[j]) x‖^2)
    (fun l => ((hd _).continuous.norm.pow 2).measurable) (fun l x => sq_nonneg _)] at h
  have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    hilbert_hardy_iterate_smooth (p := k+1) (m := 2*k+2) (by omega) J (l::[j]) hd (fun z hz => hm z (by simp only [List.length_cons, List.length_nil] at hz; omega)) hj
  rw [← Finset.mul_sum] at hh
  exact h.trans ((mul_le_mul_right hh 4).trans_eq (by rw [mul_assoc]; rfl))

end ThermalCrystals.Ground
