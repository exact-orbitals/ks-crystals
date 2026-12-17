import ThermalCrystals.Ground.LiftWeightedIMS

/-! # Ordered X differences from an ambient jet -/

noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def axis (j : Fin n) : Space n := EuclideanSpace.single j 1

private def differenceMap (e : Space n) (h : ℝ) : Column n H →L[ℝ] Column n H :=
  h⁻¹ • ((translate (H := H) (h • e)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _)

/-- A list records the order in which the differences are taken.
Thus the Sobolev row has the reversed word. -/
def orderedDifference (a : List (Fin n)) (h : ℝ) : Column n H →L[ℝ] Column n H :=
  match a with
  | [] => ContinuousLinearMap.id ℝ _
  | j :: b => (orderedDifference b h).comp (differenceMap (axis j) h)

theorem orderedDifference_cons (j : Fin n) (b : List (Fin n)) (h : ℝ) (v : Column n H) :
    orderedDifference (j :: b) h v = orderedDifference b h (difference (EuclideanSpace.single j 1) h v) := rfl

private theorem difference_translate (e a : Space n) (h : ℝ) (u : Column n H) :
    difference e h (translate a u) = translate a (difference e h u) := by
  simp only [difference, map_smul, map_sub, translate_add, add_comm (h • e) a]

private theorem orderedDifference_translate (b : List (Fin n)) (h : ℝ) (a : Space n)
    (u : Column n H) : orderedDifference b h (translate a u) = translate a (orderedDifference b h u) := by
  induction b generalizing u with
  | nil => rfl
  | cons j b ih =>
    rw [orderedDifference_cons, difference_translate, ih, orderedDifference_cons]

private def translateAverage (e : Space n) (h : ℝ) (u : Column n H) :=
  h⁻¹ • ∫ t in (0 : ℝ)..h, translate (t • e) u

private theorem orbit_continuous (e : Space n) (u : Column n H) :
    Continuous (fun t : ℝ => translate (t • e) u) :=
  (translate_continuous u).comp (continuous_id.smul continuous_const)

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem translateAverage_sub (e : Space n) (h : ℝ) (u v : Column n H) :
    translateAverage e h (u - v) = translateAverage e h u - translateAverage e h v := by
  unfold translateAverage
  simp only [map_sub]
  rw [intervalIntegral.integral_sub ((orbit_continuous e u).intervalIntegrable _ _)
    ((orbit_continuous e v).intervalIntegrable _ _), smul_sub]

omit [CompleteSpace H] in
private theorem translateAverage_norm_le (e : Space n) (h : ℝ) (u : Column n H) :
    ‖translateAverage e h u‖ ≤ ‖u‖ := by
  by_cases hh : h = 0
  · simp [translateAverage, hh]
  rw [translateAverage, norm_smul, Real.norm_eq_abs, abs_inv]
  apply (inv_mul_le_iff₀ (abs_pos.mpr hh)).2
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := h) (f := fun t => translate (t • e) u)
    (fun t _ => ((translate (t • e)).norm_map u).le)
  simpa [mul_comm] using bound

private theorem translateAverage_tendsto (e : Space n) (u : Column n H) :
    Tendsto (fun h => translateAverage e h u) (𝓝[≠] 0) (𝓝 u) := by
  let v (t : ℝ) := translate (t • e) u
  have cv : Continuous v := orbit_continuous e u
  have hp := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 0)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have hv : Tendsto (fun h => slope (fun b => ∫ t in (0 : ℝ)..b, v t) 0 h) (𝓝[≠] 0) (𝓝 (v 0)) :=
    hp.tendsto_slope
  simpa only [slope_def_module, sub_zero, intervalIntegral.integral_same, translateAverage,
    v, zero_smul, translate_zero] using hv

private theorem orderedDifference_average (b : List (Fin n)) (e : Space n)
    (h : ℝ) (u : Column n H) :
    orderedDifference b h (translateAverage e h u) =
      translateAverage e h (orderedDifference b h u) := by
  simp only [translateAverage, map_smul]
  rw [← (orderedDifference b h).intervalIntegral_comp_comm ((orbit_continuous e u).intervalIntegrable _ _)]
  simp only [orderedDifference_translate]

private theorem difference_average (j : Fin n) (h : ℝ) (u : Column n H)
    (g : Fin n → Column n H) (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    difference (axis j) h u = translateAverage (axis j) h (g j) := by
  simp only [axis, translateAverage, difference, translate_sub_eq_integral u g weak j h]

private theorem translateAverage_tendsto_of_tendsto (e : Space n)
    (v : ℝ → Column n H) (u : Column n H)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 u)) :
    Tendsto (fun h => translateAverage e h (v h)) (𝓝[≠] 0) (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ : Tendsto (fun h => ‖v h - u‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv
  have h₂ : Tendsto (fun h => ‖translateAverage e h u - u‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (translateAverage_tendsto e u)
  have bound (h : ℝ) : ‖translateAverage e h (v h) - u‖ ≤
      ‖v h - u‖ + ‖translateAverage e h u - u‖ := by
    let x := translateAverage e h (v h)
    let y := translateAverage e h u
    have eq : translateAverage e h (v h - u) = x - y := translateAverage_sub e h (v h) u
    have cap : ‖x - y‖ ≤ ‖v h - u‖ :=
      (congrArg (fun z : Column n H => ‖z‖) eq.symm).le.trans (translateAverage_norm_le e h (v h - u))
    exact (norm_sub_le_norm_sub_add_norm_sub x y u).trans (add_le_add cap (show ‖y - u‖ ≤ ‖y - u‖ from le_rfl))
  have hi : Tendsto (fun h => ‖v h - u‖ + ‖translateAverage e h u - u‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add] using h₁.add h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
    hi (fun _ => norm_nonneg _) bound

/-- A finite word of differences has no step-size loss and converges in
ambient (L²). No mixed-energy row of positive order is used. -/
theorem orderedDifference_of_weak_rows (a : List (Fin n))
    (J : List (Fin n) → Column n H)
    (weak : ∀ b, b.length < a.length → HasHilbertWeakGradientN (J b) (fun i => J (i :: b))) :
    (∀ h, ‖orderedDifference a h (J [])‖ ≤ ‖J a.reverse‖) ∧
    Tendsto (fun h => orderedDifference a h (J [])) (𝓝[≠] 0) (𝓝 (J a.reverse)) := by
  induction a generalizing J with
  | nil => exact ⟨fun _ => le_rfl, tendsto_const_nhds⟩
  | cons j a ih =>
    let J' := fun b => J (b ++ [j])
    have w' : ∀ b, b.length < a.length → HasHilbertWeakGradientN (J' b) (fun i => J' (i :: b)) := by
      intro b hb
      exact weak (b ++ [j]) (by simpa using hb)
    obtain ⟨cap, lim⟩ := ih J' w'
    have w0 := weak [] (by simp)
    have id (h : ℝ) : orderedDifference (j :: a) h (J []) =
        translateAverage (axis j) h (orderedDifference a h (J' [])) := by
      rw [orderedDifference_cons]
      change orderedDifference a h (difference (axis j) h (J [])) = _
      rw [difference_average j h (J []) _ w0, orderedDifference_average]
      rfl
    constructor
    · intro h
      rw [id, List.reverse_cons]
      exact (translateAverage_norm_le _ _ _).trans (cap h)
    · simp only [id, List.reverse_cons]
      exact translateAverage_tendsto_of_tendsto _ _ _ lim

end ThermalCrystals.Ground.LiftRegularity
