module

public import ThermalCrystals.Ground.AngularProjection
public import ThermalCrystals.Ground.AngularSections
public import ThermalCrystals.Ground.AngularChartTest

/-! # Locality of the angular tail on a ball

The degree-`d` partial wave at `x` reads the function only on the sphere of radius `‖x‖`.
So on a ball `‖x‖ < R` the angular tail of an `L²` function depends only on the function
on that ball.

* `partialWave_indicator_ball`: cutting the function off outside the ball does not change
  its partial waves inside the ball (pointwise, for every `x`).
* `angularTail_ae_eq_pointwiseTail`: if an `L²` function agrees a.e. on the ball with a
  function `w`, its angular tail agrees a.e. on the ball with the pointwise tail
  `w x − ∑_{d<k} P_d w x`.
* `angularTail_ae_eq_on_ball`: two `L²` functions that agree a.e. on the ball have angular
  tails that agree a.e. on the ball.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground

open ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pointwise angular tail: the function minus its partial waves below degree `k`. -/
def pointwiseTail (k : ℕ) (w : Phys → H) (x : Phys) : H :=
  w x - ∑ d ∈ Finset.range k, partialWave d w x

omit [CompleteSpace H] in
/-- Inside the ball, the partial waves of a function equal those of its cutoff to the ball. -/
theorem partialWave_indicator_ball (d : ℕ) (w : Phys → H) {R : ℝ} {x : Phys} (hx : ‖x‖ < R) :
    partialWave d ((ball (0 : Phys) R).indicator w) x = partialWave d w x := by
  unfold partialWave angCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hω : ‖(ω : Phys)‖ = 1 := norm_eq_of_mem_sphere ω
  have hmem : ‖x‖ • (ω : Phys) ∈ ball (0 : Phys) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hω,
      mul_one]
    exact hx
  simp only [indicator_of_mem hmem]

omit [CompleteSpace H] in
/-- Inside the ball, the pointwise tail equals that of the cutoff to the ball. -/
theorem pointwiseTail_indicator_ball (k : ℕ) (w : Phys → H) {R : ℝ} {x : Phys}
    (hx : ‖x‖ < R) :
    pointwiseTail k ((ball (0 : Phys) R).indicator w) x = pointwiseTail k w x := by
  unfold pointwiseTail
  have hmem : x ∈ ball (0 : Phys) R := mem_ball_zero_iff.mpr hx
  rw [indicator_of_mem hmem]
  congr 1
  exact Finset.sum_congr rfl fun d _ => partialWave_indicator_ball d w hx

omit [CompleteSpace H] in
/-- Pointwise tails of a.e. equal functions are a.e. equal. -/
theorem pointwiseTail_congr_ae (k : ℕ) {w v : Phys → H} (h : w =ᵐ[volume] v) :
    pointwiseTail k w =ᵐ[volume] pointwiseTail k v := by
  have hd : ∀ d ∈ Finset.range k, partialWave d w =ᵐ[volume] partialWave d v :=
    fun d _ => partialWave_congr_ae d h
  have hsum : (fun x => ∑ d ∈ Finset.range k, partialWave d w x) =ᵐ[volume]
      fun x => ∑ d ∈ Finset.range k, partialWave d v x := by
    have := (ae_ball_iff (Finset.range k).countable_toSet).2 hd
    filter_upwards [this] with x hx
    exact Finset.sum_congr rfl fun d hd => hx d hd
  filter_upwards [h, hsum] with x h1 h2
  simp only [pointwiseTail, h1, h2]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The representative of a finite sum in `L²` is a.e. the sum of the representatives. -/
theorem Lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Lp H 2 (volume : Measure Phys)) :
    ⇑(∑ i ∈ s, f i) =ᵐ[volume] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- The angular tail of an `L²` function is a.e. its pointwise tail. -/
theorem angularTail_ae_eq_pointwiseTail_self (k : ℕ) (U : Lp H 2 (volume : Measure Phys)) :
    angularTail k U =ᵐ[volume] pointwiseTail k U := by
  have hsum := Lp.coeFn_sub U (∑ d ∈ Finset.range k, angularProj d U)
  have hfin : ⇑(∑ d ∈ Finset.range k, angularProj d U) =ᵐ[volume]
      fun x => ∑ d ∈ Finset.range k, partialWave d U x := by
    have hs := Lp_coeFn_finset_sum (Finset.range k) (fun d => angularProj d U)
    have hd : ∀ d ∈ Finset.range k, (angularProj d U : Phys → H) =ᵐ[volume] partialWave d U :=
      fun d _ => coeFn_angularProj d U
    have := (ae_ball_iff (Finset.range k).countable_toSet).2 hd
    filter_upwards [hs, this] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun d hd => h2 d hd
  have happ : angularTail k U = U - ∑ d ∈ Finset.range k, angularProj d U := by
    simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  rw [happ]
  filter_upwards [hsum, hfin] with x h1 h2
  rw [h1, Pi.sub_apply, h2]
  rfl

/-- **Tail locality.** If an `L²` function agrees a.e. on the ball `‖x‖ < R` with `w`, its
angular tail agrees a.e. on the ball with the pointwise tail of `w`. -/
theorem angularTail_ae_eq_pointwiseTail (k : ℕ) (U : Lp H 2 (volume : Measure Phys))
    (w : Phys → H) {R : ℝ} (h : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → U x = w x) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → angularTail k U x = pointwiseTail k w x := by
  have hind : (ball (0 : Phys) R).indicator (U : Phys → H) =ᵐ[volume]
      (ball (0 : Phys) R).indicator w := by
    filter_upwards [h] with x hx
    by_cases hm : x ∈ ball (0 : Phys) R
    · rw [indicator_of_mem hm, indicator_of_mem hm, hx (mem_ball_zero_iff.mp hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
  filter_upwards [angularTail_ae_eq_pointwiseTail_self k U, pointwiseTail_congr_ae k hind]
    with x h1 h2 hx
  rw [h1, ← pointwiseTail_indicator_ball k (U : Phys → H) hx, h2,
    pointwiseTail_indicator_ball k w hx]

/-- Two `L²` functions that agree a.e. on a ball have angular tails that agree a.e. there. -/
theorem angularTail_ae_eq_on_ball (k : ℕ) (U V : Lp H 2 (volume : Measure Phys)) {R : ℝ}
    (h : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → U x = V x) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → angularTail k U x = angularTail k V x := by
  filter_upwards [angularTail_ae_eq_pointwiseTail k U V h,
    angularTail_ae_eq_pointwiseTail_self k V] with x h1 h2 hx
  rw [h1 hx, h2]

section Commute

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A continuous linear map passes through the partial waves at a radius where the sphere
slice is integrable. -/
theorem partialWave_comp_clm (d : ℕ) (L : H →L[ℂ] K) (w : Phys → H) {x : Phys}
    (hint : Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure) :
    partialWave d (fun y => L (w y)) x = L (partialWave d w x) := by
  unfold partialWave angCoeff
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.map_smul_of_tower, ← L.integral_comp_comm (integrable_Yk_smul ⟨d, i⟩ hint)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [L.map_smul_of_tower]

/-- A continuous linear map passes through the pointwise tail at a radius where the sphere
slice is integrable. -/
theorem pointwiseTail_comp_clm (k : ℕ) (L : H →L[ℂ] K) (w : Phys → H) {x : Phys}
    (hint : Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure) :
    pointwiseTail k (fun y => L (w y)) x = L (pointwiseTail k w x) := by
  unfold pointwiseTail
  rw [map_sub, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => partialWave_comp_clm d L w hint

end Commute

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- On a ball where a strongly measurable function is square integrable, almost every sphere
slice inside the ball is integrable. -/
theorem ae_integrable_slice_of_ball {w : Phys → H} (hw : StronglyMeasurable w) {R : ℝ}
    (hfin : (∫⁻ x in ball (0 : Phys) R, ‖w x‖ₑ ^ 2) < ⊤) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure := by
  set w' := (ball (0 : Phys) R).indicator w with hw'
  have hm : StronglyMeasurable w' := hw.indicator measurableSet_ball
  have hfin' : (∫⁻ x, ‖w' x‖ₑ ^ 2) < ⊤ := by
    have : (fun x => ‖w' x‖ₑ ^ 2) = (ball (0 : Phys) R).indicator (fun x => ‖w x‖ₑ ^ 2) := by
      funext x
      by_cases hx : x ∈ ball (0 : Phys) R
      · simp [hw', indicator_of_mem hx]
      · simp [hw', indicator_of_notMem hx]
    rw [this, lintegral_indicator measurableSet_ball]
    exact hfin
  have hr := ae_memLp_sphereSlice hm hfin'
  filter_upwards [ae_of_ae_radius hr] with x hx hxR
  refine (hx.integrable one_le_two).congr (ae_of_all _ fun ω => ?_)
  have hω : ‖(ω : Phys)‖ = 1 := norm_eq_of_mem_sphere ω
  have hmem : ‖x‖ • (ω : Phys) ∈ ball (0 : Phys) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hω,
      mul_one]
    exact hxR
  simp only [hw', indicator_of_mem hmem]

omit [CompleteSpace H] in
/-- If an `L²` function is a nonzero multiple of `w` a.e. on the ball, then almost every
sphere slice of `w` inside the ball is integrable. -/
theorem ae_integrable_slice_of_ae_eq_Lp (U : Lp H 2 (volume : Measure Phys)) (w : Phys → H)
    {c : ℂ} (hc : c ≠ 0) {R : ℝ}
    (hU : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → U x = c • w x) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure := by
  have hsl := ae_memLp_sphereSlice (Lp.stronglyMeasurable U)
    ((memLp_two_iff_lintegral (Lp.stronglyMeasurable U).aestronglyMeasurable).1 (Lp.memLp U))
  have hsp := ae_sphere_of_ae hU
  have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => w (r • (ω : Phys))) sphMeasure := by
    filter_upwards [hsl, hsp, ae_restrict_mem measurableSet_Ioi] with r h1 h2 hr0 hrR
    have hint : Integrable (fun ω : sphere (0 : Phys) 1 => c⁻¹ • U (r • (ω : Phys)))
        sphMeasure := (h1.integrable one_le_two).smul c⁻¹
    refine hint.congr (h2.mono fun ω hω => ?_)
    have hn : ‖r • (ω : Phys)‖ < R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_eq_of_mem_sphere ω, mul_one]
      exact hrR
    simp only [hω hn, smul_smul, inv_mul_cancel₀ hc, one_smul]
  filter_upwards [ae_of_ae_radius hr] with x hx hxR
  exact hx hxR

/-- **From the localized pad tail to the pointwise tail.** Let the root `V` agree after `J`
with `U` on the ball, let `U = c • w` there, let the cutoff be `1` on the ball and let the
sphere slices of `w` be integrable. Then the localized tail of `V` is `c • J` of the pointwise
tail of `w`, a.e. on the ball. -/
theorem localizedTail_ae_eq_pointwiseTail (k : ℕ) (U V : Lp H 2 (volume : Measure Phys))
    (J : H →L[ℂ] H) (γ : ℝ → ℝ) (w : Phys → H) (c : ℂ) {R : ℝ}
    (hroot : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → J (V x) = J (U x))
    (hU : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → U x = c • w x)
    (hγ : ∀ r, r < R → γ r = 1)
    (hslice : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      localizedTail k V J γ x = c • J (pointwiseTail k w x) := by
  have hJV : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R → J.compLp V x = J.compLp U x := by
    filter_upwards [J.coeFn_compLp V, J.coeFn_compLp U, hroot] with x h1 h2 h3 hx
    rw [h1, h2, h3 hx]
  have hJU : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      J.compLp U x = (fun y => (c • J) (w y)) x := by
    filter_upwards [J.coeFn_compLp U, hU] with x h1 h2 hx
    rw [h1, h2 hx, smul_apply, map_smul]
  have hcomm : J.compLp (angularTail k V) = angularTail k (J.compLp V) :=
    (angularTail_compLp_between k J V).symm
  filter_upwards [angularTail_ae_eq_on_ball k (J.compLp V) (J.compLp U) hJV,
    angularTail_ae_eq_pointwiseTail k (J.compLp U) _ hJU, hslice] with x h1 h2 h3 hx
  simp only [localizedTail, hγ ‖x‖ hx, Complex.ofReal_one, one_smul, hcomm]
  rw [h1 hx, h2 hx, pointwiseTail_comp_clm k (c • J) w (h3 hx)]
  rfl

end ThermalCrystals.Ground
