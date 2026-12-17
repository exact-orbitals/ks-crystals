import ThermalCrystals.Ground.CornerParentDefs

/-!
# The corner parent: elementary bounds

* `cornerParent_source_isBigO` (node S2d.3): the source of `W` beyond `ρ` is
  `O(T⁶)·(1/r + 1/s)`, AX's weighted remainder with `h = 6`. Its regular part is `O(T⁵)`, and
  `T⁵ ≤ T⁶·(1/r + 1/s)`; the pole term is `O(s⁶/r)`.
* `cornerParent_subtraction_isBigO`: `F·D_v + S = O(T⁴)` near the origin.
* continuity, X-radiality and oddness of `F·D_v + S`, and its axis value.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

variable {k : ℕ}

private theorem fst_le_radius (z : Chart k) : ‖z.1‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.1‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.2‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

private theorem snd_le_radius (z : Chart k) : ‖z.2‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.2‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.1‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

private theorem radius_le_two (z : Chart k) : radius z ≤ 2 * ‖z‖ := by
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_self_le_mul_self (norm_nonneg z.1) h1,
    mul_self_le_mul_self (norm_nonneg z.2) h2, norm_nonneg z]

private theorem monomial_le (z : Chart k) (a b : ℕ) :
    ‖z.1‖^a * ‖z.2‖^b ≤ radius z^(a+b) := by
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (fst_le_radius z) a)
    (pow_le_pow_left₀ (norm_nonneg _) (snd_le_radius z) b) (by positivity)
    (pow_nonneg (radius_nonneg z) a)

/-- `T⁵ ≤ T⁶ (1/r + 1/s)` everywhere (both sides vanish at the origin). -/
theorem cornerParent_pow_five_le (z : Chart k) : radius z ^ 5 ≤ radius z ^ 6 * poles z := by
  have hT := radius_nonneg z
  rcases eq_or_lt_of_le hT with h | h
  · rw [← h]; simp
  have key : (radius z)⁻¹ ≤ poles z := by
    by_cases hr : ‖z.1‖ = 0
    · have hs : ‖z.2‖ = radius z := by
        simp [radius, hr, Real.sqrt_sq (norm_nonneg _)]
      have : pole 1 z.2 = (radius z)⁻¹ := by simp [pole, hs]
      unfold poles
      rw [this]
      linarith [pole_nonneg (2*k+1) z.1]
    · have hrpos : 0 < ‖z.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
      have : (radius z)⁻¹ ≤ pole (2*k+1) z.1 := inv_anti₀ hrpos (fst_le_radius z)
      unfold poles
      linarith [pole_nonneg 1 z.2]
  calc radius z ^ 5 = radius z ^ 6 * (radius z)⁻¹ := by field_simp
    _ ≤ radius z ^ 6 * poles z := by gcongr

private theorem rpow_six (z : Chart k) : radius z ^ (6:ℝ) = radius z ^ 6 := by
  exact_mod_cast Real.rpow_natCast (radius z) 6

private theorem rpow_four (z : Chart k) : radius z ^ (4:ℝ) = radius z ^ 4 := by
  exact_mod_cast Real.rpow_natCast (radius z) 4

/-- A function bounded near the origin by a monomial `C rᵃ sᵇ` of degree five is
`O(T⁶)·poles`. -/
private theorem bigO_of_monomial {f : Chart k → ℂ} {C : ℝ} (hC : 0 ≤ C) (a b : ℕ)
    (hab : a + b = 5) (h : ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ C * (‖z.1‖^a * ‖z.2‖^b)) :
    f =O[𝓝 0] fun z => radius z ^ (6:ℝ) * poles z := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (radius_nonneg z) _) (poles_nonneg z)),
    rpow_six]
  calc ‖f z‖ ≤ C * (‖z.1‖^a * ‖z.2‖^b) := hz
    _ ≤ C * radius z ^ 5 := by gcongr; simpa [hab] using monomial_le z a b
    _ ≤ C * (radius z ^ 6 * poles z) := by gcongr; exact cornerParent_pow_five_le z

/-- Near the origin `r ≤ 1`, `s ≤ 1` and `|ζ| s ≤ 1`. -/
private theorem eventually_small (ζ : ℝ) :
    ∀ᶠ z : Chart k in 𝓝 0, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ |ζ| * ‖z.2‖ ≤ 1 ∧ radius z ≤ 1 := by
  have hδ : (0:ℝ) < min (1/2) (1/(|ζ|+1)) := lt_min (by norm_num) (by positivity)
  filter_upwards [ball_mem_nhds (0 : Chart k) hδ] with z hz
  have hz' : ‖z‖ < min (1/2) (1/(|ζ|+1)) := by simpa using hz
  have h1 : ‖z‖ < 1/2 := hz'.trans_le (min_le_left _ _)
  have h2 : ‖z‖ < 1/(|ζ|+1) := hz'.trans_le (min_le_right _ _)
  have hx := (norm_fst_le z).trans h1.le
  have hy := norm_snd_le z
  refine ⟨by linarith, by linarith, ?_, by linarith [radius_le_two z]⟩
  have hy2 : ‖z.2‖ * (|ζ|+1) ≤ 1 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < |ζ|+1)).mp (hy.trans_lt h2)
    linarith
  nlinarith [norm_nonneg z.2]

private theorem exp_bounds {ζ s : ℝ} (hs : 0 ≤ s) (h : |ζ| * s ≤ 1) :
    |dipoleFactor ζ s - 1 + ζ*s/2| ≤ ζ^2*s^2/4 ∧ |dipoleFactor ζ s - 1| ≤ |ζ| *s ∧
      |dipoleFactor ζ s| ≤ 2 := by
  have hx : |(-ζ*s/2)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hs]; norm_num; linarith
  have e1 := Real.abs_exp_sub_one_sub_id_le hx
  have e2 := Real.abs_exp_sub_one_le hx
  have hxa : |(-ζ*s/2)| = |ζ| *s/2 := by rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hs]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold dipoleFactor
    convert e1 using 2 <;> ring
  · unfold dipoleFactor
    rw [hxa] at e2; linarith
  · unfold dipoleFactor
    rw [hxa] at e2
    have := abs_sub_abs_le_abs_sub (Real.exp (-ζ*s/2)) 1
    rw [abs_one] at this
    linarith

private theorem inv_mul_self_mul_le {t x : ℝ} (hx : 0 ≤ x) : |t⁻¹ * t * x| ≤ x := by
  rcases eq_or_ne t 0 with h | h
  · simp [h, hx]
  · rw [inv_mul_cancel₀ h, one_mul, abs_of_nonneg hx]

private theorem inv_mul_self_le {t : ℝ} : |t⁻¹ * t| ≤ 1 := by
  simpa using inv_mul_self_mul_le (t := t) zero_le_one

private theorem term_norm (K p q : ℝ) (w : ℂ) : ‖(K * p * q) • w‖ = |K| * |p| * |q| * ‖w‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]

/-- **Node S2d.3.** The source of `W` beyond `ρ` is `O(T⁶)·(1/r + 1/s)` near the origin
(AX's weighted remainder with `h = 6`), for all real `Z`, `ζ`. -/
theorem cornerParent_source_isBigO (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    cornerParent_source k Z ζ α u =O[𝓝 0] fun z => radius z ^ (6:ℝ) * poles z := by
  set n := 2*k+1+2
  set κ : ℝ := Z/((k:ℝ)+2)
  set c := leading n
  set A := quartic n
  set B := quintic n Z κ
  set V := cornerParent_dipole (α-u)
  set U := cornerParent_dipole u
  have hV (y : Dim 1) : ‖V y‖ ≤ ‖V‖ * ‖y‖ := V.le_opNorm y
  have hU (y : Dim 1) : ‖U y‖ ≤ ‖U‖ * ‖y‖ := U.le_opNorm y
  have split : cornerParent_source k Z ζ α u = fun z =>
      (c*‖z.1‖^2*(dipoleFactor ζ ‖z.2‖-1+ζ*‖z.2‖/2)) • V z.2 +
      (-(c*κ)*‖z.1‖^3*(dipoleFactor ζ ‖z.2‖-1)) • V z.2 +
      (Z*B*‖z.1‖^4*dipoleFactor ζ ‖z.2‖) • V z.2 +
      (ζ^2/8*A*‖z.1‖^4*dipoleFactor ζ ‖z.2‖) • V z.2 +
      (ζ^2/8*B*‖z.1‖^5*dipoleFactor ζ ‖z.2‖) • V z.2 +
      (Z*ζ*c/18*(‖z.1‖⁻¹*‖z.1‖*‖z.1‖)*‖z.2‖^3) • U z.2 +
      (-(Z*ζ)/360*‖z.1‖⁻¹*‖z.2‖^5) • U z.2 +
      (ζ^2*c/18*‖z.1‖^2*(‖z.2‖⁻¹*‖z.2‖*‖z.2‖^2)) • U z.2 +
      (-(ζ^2)/360*(‖z.2‖⁻¹*‖z.2‖)*‖z.2‖^4) • U z.2 := by
    funext z
    simp only [cornerParent_source, radialFactor, correction]
    module
  have ev := eventually_small (k := k) ζ
  rw [split]
  refine (((((((((bigO_of_monomial (C := |c| * (ζ^2/4) * ‖V‖) (by positivity) 2 3 rfl ?_).add
    (bigO_of_monomial (C := |-(c*κ)| * |ζ| * ‖V‖) (by positivity) 3 2 rfl ?_)).add
    (bigO_of_monomial (C := |Z*B| * 2 * ‖V‖) (by positivity) 4 1 rfl ?_)).add
    (bigO_of_monomial (C := |ζ^2/8*A| * 2 * ‖V‖) (by positivity) 4 1 rfl ?_)).add
    (bigO_of_monomial (C := |ζ^2/8*B| * 2 * ‖V‖) (by positivity) 4 1 rfl ?_)).add
    (bigO_of_monomial (C := |Z*ζ*c/18| * ‖U‖) (by positivity) 1 4 rfl ?_)).add ?_).add
    (bigO_of_monomial (C := |ζ^2*c/18| * ‖U‖) (by positivity) 2 3 rfl ?_)).add
    (bigO_of_monomial (C := |-(ζ^2)/360| * ‖U‖) (by positivity) 0 5 rfl ?_))
  rotate_left 6
  · -- the weighted pole term
    refine Asymptotics.IsBigO.of_bound (|-(Z*ζ)/360| * ‖U‖) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (radius_nonneg z) _) (poles_nonneg z)),
      rpow_six, term_norm]
    have hs6 : ‖z.2‖^6 ≤ radius z^6 := pow_le_pow_left₀ (norm_nonneg _) (snd_le_radius z) 6
    have hpx : ‖z.1‖⁻¹ ≤ poles z := by
      have := pole_nonneg 1 z.2
      unfold poles; unfold pole at this ⊢; linarith
    calc _ ≤ |-(Z*ζ)/360| * ‖z.1‖⁻¹ * ‖z.2‖^5 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact (abs_of_nonneg (by positivity)).le
          · exact hU _
      _ = |-(Z*ζ)/360| * ‖U‖ * (‖z.2‖^6 * ‖z.1‖⁻¹) := by ring
      _ ≤ |-(Z*ζ)/360| * ‖U‖ * (radius z ^ 6 * poles z) := by gcongr
  all_goals
    filter_upwards [ev] with z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    obtain ⟨E1, E2, E3⟩ := exp_bounds (norm_nonneg z.2) h3
    have r0 := norm_nonneg z.1
    have s0 := norm_nonneg z.2
    rw [term_norm]
  · calc _ ≤ |ζ^2*c/18| * ‖z.1‖^2 * ‖z.2‖^2 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact inv_mul_self_mul_le (by positivity)
          · exact hU _
      _ = _ := by ring
  · calc _ ≤ |-(ζ^2)/360| * 1 * ‖z.2‖^4 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact inv_mul_self_le
          · exact (abs_of_nonneg (by positivity)).le
          · exact hU _
      _ = _ := by ring
  · calc _ ≤ |c| * ‖z.1‖^2 * (ζ^2*‖z.2‖^2/4) * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |-(c*κ)| * ‖z.1‖^3 * (|ζ| *‖z.2‖) * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |Z*B| * ‖z.1‖^4 * 2 * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |ζ^2/8*A| * ‖z.1‖^4 * 2 * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |ζ^2/8*B| * ‖z.1‖^4 * 2 * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (pow_nonneg r0 5)).trans_le (pow_le_pow_of_le_one r0 h1 (by norm_num))
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |Z*ζ*c/18| * ‖z.1‖ * ‖z.2‖^3 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact inv_mul_self_mul_le r0
          · exact (abs_of_nonneg (by positivity)).le
          · exact hU _
      _ = _ := by ring


/-- `F·D_v + S` is continuous on the whole chart. -/
theorem cornerParent_subtraction_continuous (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    Continuous (cornerParent_subtraction k Z ζ α u) := by
  unfold cornerParent_subtraction vectorSubtraction radialFactor dipoleFactor correction
  fun_prop

/-- `F·D_v + S` depends on `X` only through `r = ‖X‖`. -/
theorem cornerParent_subtraction_tagRadial (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (Ω : Set (Chart k)) :
    TagRadialOn (cornerParent_subtraction k Z ζ α u) Ω := by
  intro x x' y _ h
  simp only [cornerParent_subtraction, vectorSubtraction, h]

/-- `F·D_v + S` is odd under `(X, y) ↦ (−X, −y)`. -/
theorem cornerParent_subtraction_neg (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (z : Chart k) :
    cornerParent_subtraction k Z ζ α u (-z) = -cornerParent_subtraction k Z ζ α u z := by
  simp only [cornerParent_subtraction, vectorSubtraction, Prod.fst_neg, Prod.snd_neg, norm_neg,
    map_neg, smul_neg, neg_add]

/-- On the axis `X = 0`, `F·D_v + S = −ζ (u·y) s⁵/360` (`FactorizedCorner.vector_axis`). -/
theorem cornerParent_subtraction_axis (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (y : Dim 1) :
    cornerParent_subtraction k Z ζ α u (0, y) = -((ζ*‖y‖^5/360) • cornerParent_dipole u y) := by
  rw [← vector_axis (n := 2*k+1+2) Z (Z/((k:ℝ)+2)) ζ (cornerParent_dipole (α-u))
    (cornerParent_dipole u) y, neg_neg]
  rfl

/-- A function bounded near the origin by a monomial `C rᵃ sᵇ` of degree at least four is
`O(T⁴)`. -/
private theorem bigO_four_of_monomial {f : Chart k → ℂ} {C : ℝ} (hC : 0 ≤ C) (a b : ℕ)
    (hab : 4 ≤ a + b)
    (h : ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ C * (‖z.1‖^a * ‖z.2‖^b)) :
    f =O[𝓝 0] fun z => radius z ^ (4:ℝ) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h, eventually_small (k := k) 0] with z hz hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _), rpow_four]
  calc ‖f z‖ ≤ C * (‖z.1‖^a * ‖z.2‖^b) := hz
    _ ≤ C * radius z ^ (a+b) := by gcongr; exact monomial_le z a b
    _ ≤ C * radius z ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (radius_nonneg z) hs.2.2.2 hab) hC

/-- `F·D_v + S = O(T⁴)` near the origin (it is in fact `O(T⁵)`). -/
theorem cornerParent_subtraction_isBigO (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    cornerParent_subtraction k Z ζ α u =O[𝓝 0] fun z => radius z ^ (4:ℝ) := by
  set n := 2*k+1+2
  set κ : ℝ := Z/((k:ℝ)+2)
  set c := leading n
  set A := quartic n
  set B := quintic n Z κ
  set V := cornerParent_dipole (α-u)
  set U := cornerParent_dipole u
  have hV (y : Dim 1) : ‖V y‖ ≤ ‖V‖ * ‖y‖ := V.le_opNorm y
  have hU (y : Dim 1) : ‖U y‖ ≤ ‖U‖ * ‖y‖ := U.le_opNorm y
  have split : cornerParent_subtraction k Z ζ α u = fun z =>
      (A*‖z.1‖^4*dipoleFactor ζ ‖z.2‖) • V z.2 + (B*‖z.1‖^5*dipoleFactor ζ ‖z.2‖) • V z.2 +
      (ζ*c/18*‖z.1‖^2*‖z.2‖^3) • U z.2 + (-ζ/360*‖z.2‖^5*1) • U z.2 := by
    funext z
    simp only [cornerParent_subtraction, vectorSubtraction, radialFactor, correction]
    module
  rw [split]
  refine (((bigO_four_of_monomial (C := |A| * 2 * ‖V‖) (by positivity) 4 1 (by norm_num) ?_).add
    (bigO_four_of_monomial (C := |B| * 2 * ‖V‖) (by positivity) 5 1 (by norm_num) ?_)).add
    (bigO_four_of_monomial (C := |ζ*c/18| * ‖U‖) (by positivity) 2 4 (by norm_num) ?_)).add
    (bigO_four_of_monomial (C := |-ζ/360| * ‖U‖) (by positivity) 0 6 (by norm_num) ?_)
  all_goals
    filter_upwards [eventually_small (k := k) ζ] with z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    obtain ⟨E1, E2, E3⟩ := exp_bounds (norm_nonneg z.2) h3
    have r0 := norm_nonneg z.1
    have s0 := norm_nonneg z.2
    rw [term_norm]
  · calc _ ≤ |A| * ‖z.1‖^4 * 2 * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |B| * ‖z.1‖^5 * 2 * (‖V‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact hV _
      _ = _ := by ring
  · calc _ ≤ |ζ*c/18| * ‖z.1‖^2 * ‖z.2‖^3 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · exact (abs_of_nonneg (by positivity)).le
          · exact hU _
      _ = _ := by ring
  · calc _ ≤ |-ζ/360| * ‖z.2‖^5 * 1 * (‖U‖ * ‖z.2‖) := by
          gcongr
          · exact (abs_of_nonneg (by positivity)).le
          · simp
          · exact hU _
      _ = _ := by ring

/-- The source of `W` beyond `ρ` is measurable. -/
theorem cornerParent_source_measurable (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    Measurable (cornerParent_source k Z ζ α u) := by
  unfold cornerParent_source dipoleFactor radialFactor correction
  fun_prop

end ThermalCrystals.Ground
