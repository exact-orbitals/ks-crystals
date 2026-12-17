import ThermalCrystals.QuotientBallCutoff

/-! Superlevel energy on concentric balls with the physical radius and source prefactors. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open CoulombSystems

private theorem integral_le_level_volume {s : Set Phys} (hs : NullMeasurableSet s volume)
    (hfin : volume s ≠ ⊤) {f : Phys → ℝ} {A : ℝ} (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ᵐ x ∂volume, f x ≤ s.indicator (fun _ => A) x) :
    (∫ x, f x) ≤ volume.real s * A := by
  have hi : Integrable (s.indicator (fun _ => A)) volume :=
    (integrable_indicator_iff₀ hs).mpr (integrableOn_const hfin)
  simpa only [integral_indicator₀ hs,setIntegral_const,smul_eq_mul] using
    integral_mono_of_nonneg (Filter.Eventually.of_forall hn) hi hb

/-- The energy within the inner superlevel, controlled by the volume of the
outer superlevel. Both radii, source terms and ellipticity factors are explicit. -/
theorem ballLevelEnergy_inner_superlevel {c : Phys} {r R ell Λ K M k : ℝ}
    {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hk : k ≤ M) (h : ∀ i, HasWeakPartialOn U (D i) (ball c R) i)
    (hE : BallLevelEnergy c R U D ell Λ K)
    (hM : ∀ᵐ x ∂volume.restrict (ball c R), U x ≤ M) :
    (∫ x in ball c r, if k < U x then ‖derivativeField D x‖^2 else 0) ≤
      volume.real (ball c R ∩ {x | k < U x}) / ell *
      (4*Λ*(M-k)^2*(cutoffGradientConst/(R-r))^2 + 2*K*(M-k)) := by
  classical
  let B := ball c R
  let q := radialCutoff c r R
  let w := B.indicator (fun x => U x-k)
  let z := fun x => max (w x) 0
  let G := derivativeField (fun i => B.indicator (D i))
  let E := {x | 0 < w x}
  let g := cutoffGradientConst/(R-r)
  let S := fun x => if 0 < w x then q x^2*‖G x‖^2 else 0
  have hq := radialCutoff_spec c hr hrR
  have H := hE k q hq.1
  change ell*(∫ x, S x) ≤ 4*Λ*(∫ x, z x^2*‖gradient q x‖^2) + 2*K*(∫ x, q x^2*z x) at H
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw : MemLp w 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    ((h 0).1.sub (memLp_const k))
  have hEm : NullMeasurableSet E volume :=
    nullMeasurableSet_lt (aemeasurable_const (b := (0:ℝ))) hw.aestronglyMeasurable.aemeasurable
  have hset : E = B ∩ {x | k < U x} := by
    ext x
    by_cases hx : x ∈ B <;> simp [E,w,hx,sub_pos]
  have hfin : volume E ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne
    (measure_mono (hset.subset.trans inter_subset_left))
  have hG : MemLp G 2 volume := field_mem (fun i =>
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (h i).2.1)
  have hi : Integrable S volume := by
    have hqb := hq.1.1.continuous.memLp_top_of_hasCompactSupport hq.1.2.1 volume
    have Hq : MemLp (fun x => q x*‖G x‖) 2 volume := hqb.fun_mul hG.norm
    have hs := Hq.integrable_sq.indicator₀ hEm
    convert hs using 1
    funext x; by_cases hx : 0 < w x <;> simp [S,indicator,E,hx,mul_pow]
  have hleft : (∫ x in ball c r, if k < U x then ‖derivativeField D x‖^2 else 0) ≤ ∫ x, S x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono_of_nonneg ?_ hi ?_
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hb : x ∈ ball c r <;> simp [hb,indicator]; split <;> positivity
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ ball c r
      · have hxB : x ∈ B := (ball_subset_ball hrR.le) hx
        have hq1 : q x = 1 := hq.2.2.1 _ (ball_subset_closedBall hx)
        have hGx : G x = derivativeField D x := by simp [G,derivativeField,hxB]
        simp [S,hx,w,hxB,hq1,hGx,sub_pos]
      · simp only [indicator_of_notMem hx,S]
        split <;> positivity
  have hz : ∀ᵐ x ∂volume, z x ≤ M-k := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hM] with x hx
    by_cases hb : x ∈ B
    · exact max_le (by simpa only [w,indicator_of_mem hb] using sub_le_sub_right (hx hb) k)
        (sub_nonneg.mpr hk)
    · simpa [z,w,hb] using sub_nonneg.mpr hk
  have hgrad : (∫ x, z x^2*‖gradient q x‖^2) ≤ volume.real E*((M-k)^2*g^2) := by
    apply integral_le_level_volume hEm hfin (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    filter_upwards [hz] with x hx
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) hx 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hq.2.2.2.2 x) 2) (sq_nonneg _) (sq_nonneg _)
    · have hw0 : w x ≤ 0 := le_of_not_gt he
      simp [z,max_eq_right hw0,he]
  have hsource : (∫ x, q x^2*z x) ≤ volume.real E*(M-k) := by
    apply integral_le_level_volume hEm hfin (fun _ => mul_nonneg (sq_nonneg _) (le_max_right _ _))
    filter_upwards [hz] with x hx
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      have hq2 : q x^2 ≤ 1 := (pow_le_pow_left₀ (hq.2.1 x).1 (hq.2.1 x).2 2).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_right hq2 (le_max_right _ _)).trans (by simpa only [one_mul] using hx)
    · have hw0 : w x ≤ 0 := le_of_not_gt he
      simp [max_eq_right hw0,he]
  rw [← hset]
  apply (mul_le_mul_iff_right₀ hell).mp
  have H' := (mul_le_mul_of_nonneg_left hleft hell.le).trans <| H.trans
    (add_le_add (mul_le_mul_of_nonneg_left hgrad (by positivity))
      (mul_le_mul_of_nonneg_left hsource (by positivity)))
  apply H'.trans_eq
  dsimp [g]; field_simp

/-- The full outer-ball volume bound for variable concentric radii. -/
theorem ballLevelEnergy_inner {c : Phys} {r R ell Λ K M k : ℝ}
    {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hk : k ≤ M) (h : ∀ i, HasWeakPartialOn U (D i) (ball c R) i)
    (hE : BallLevelEnergy c R U D ell Λ K)
    (hM : ∀ᵐ x ∂volume.restrict (ball c R), U x ≤ M) :
    (∫ x in ball c r, if k < U x then ‖derivativeField D x‖^2 else 0) ≤ volume.real (ball c R)/ell *
      (4*Λ*(M-k)^2*(cutoffGradientConst/(R-r))^2 + 2*K*(M-k)) := by
  apply (ballLevelEnergy_inner_superlevel hr hrR hell hΛ hK hk h hE hM).trans
  have ht : 0 ≤ M-k := sub_nonneg.mpr hk
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (measureReal_mono inter_subset_left measure_ball_lt_top.ne) hell.le)
    (by positivity)

/-- The inner-ball energy written as an integral over the actual superlevel set. -/
theorem ballLevelEnergy_superlevel_set {c : Phys} {r R ell Λ K M k : ℝ}
    {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hrR : r < R) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hk : k ≤ M) (h : ∀ i, HasWeakPartialOn U (D i) (ball c R) i)
    (hE : BallLevelEnergy c R U D ell Λ K)
    (hM : ∀ᵐ x ∂volume.restrict (ball c R), U x ≤ M) :
    (∫ x in ball c r ∩ {x | k < U x}, ‖derivativeField D x‖^2) ≤ volume.real (ball c R)/ell *
      (4*Λ*(M-k)^2*(cutoffGradientConst/(R-r))^2 + 2*K*(M-k)) := by
  have hU := (h 0).1.aestronglyMeasurable.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)
  have hm := nullMeasurableSet_lt (aemeasurable_const (b := k)) hU.aemeasurable
  have he : (∫ x in ball c r, if k < U x then ‖derivativeField D x‖^2 else 0) =
      ∫ x in ball c r ∩ {x | k < U x}, ‖derivativeField D x‖^2 := by
    classical
    change (∫ x in ball c r, {x | k < U x}.indicator (fun y => ‖derivativeField D y‖^2) x) = _
    rw [integral_indicator₀ hm,Measure.restrict_restrict₀ hm,Set.inter_comm]
  rw [← he]
  exact ballLevelEnergy_inner hr hrR hell hΛ hK hk h hE hM

/-- Radius-doubling estimate for dyadic superlevel arguments. -/
theorem ballLevelEnergy_double {c : Phys} {r ell Λ K M k : ℝ}
    {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hk : k ≤ M)
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c (2*r)) i)
    (hE : BallLevelEnergy c (2*r) U D ell Λ K)
    (hM : ∀ᵐ x ∂volume.restrict (ball c (2*r)), U x ≤ M) :
    (∫ x in ball c r ∩ {x | k < U x}, ‖derivativeField D x‖^2) ≤
      volume.real (ball c (2*r))/ell *
      (4*cutoffGradientConst^2*Λ*(M-k)^2/r^2 + 2*K*(M-k)) := by
  apply (ballLevelEnergy_superlevel_set hr (by linarith : r < 2*r) hell hΛ hK hk h hE hM).trans_eq
  rw [show 2*r-r=r by ring]
  ring

end ThermalCrystals.Interior
