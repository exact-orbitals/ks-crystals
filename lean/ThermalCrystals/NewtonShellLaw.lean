import ThermalCrystals.GreenSmearing

/-!
# Newton's shell law, proved from Mathlib

This file proves the premise `ThermalCrystals.NewtonEnclosedMassLaw`
(`GreenSmearing.lean`) without hypothesis: `ThermalCrystals.newtonEnclosedMassLaw`.

Route (Newton's theorem, Lieb–Loss, *Analysis*, 2nd ed., Theorem 9.7, proved here directly):

* `lintegral_axis_radius`: for `F : ℝ × ℝ → ℝ≥0∞` measurable,
  `∫⁻ y, F (y₀, ‖y‖) = 2π ∫⁻_{r>0} ∫⁻_{u ∈ (-r,r)} r F(u, r)`. Proof: split
  `ℝ³ = ℝ × ℝ²`, planar polar coordinates (`lintegral_comp_polarCoord_symm`), the
  substitution `r = √(u² + ρ²)`, and Tonelli on the cone `|u| < r`.
* `lintegral_chord_coulomb`: `∫_{-r}^{r} (s² - 2su + r²)^{-1/2} du = 2r / max s r`,
  including the pole-crossing chord `r = s`.
* `integral_newton_shell`: for a nonnegative measurable radial `ρ` and `x ≠ 0`,
  `∫ ρ(y)/‖x - y‖ dy = ∫ ρ(y)/max ‖x‖ ‖y‖ dy` (rotate `x` onto the first axis).
* `hasDerivAt_shell_potential`: `d/dt ∫ ρ(y)/max t ‖y‖ dy = -m(r)/r²` at `t = r > 0`,
  by Lipschitz differentiation under the integral; the sphere `‖y‖ = r` is null.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Convolution

noncomputable section

namespace ThermalCrystals.NewtonShell

/-- Planar polar coordinates for a function of the squared radius. -/
theorem lintegral_plane_radial (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p : ℝ × ℝ, G (p.1 ^ 2 + p.2 ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * G (ρ ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod]
  · have h : ∀ p : ℝ × ℝ, (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      intro p
      simp only [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    simp_rw [h, smul_eq_mul, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioo]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sub_neg_eq_add, ← two_mul]
    congr 1 with ρ
    ring
  · refine Measurable.aemeasurable ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hG.comp (((measurable_fst.mul measurable_snd.cos).pow_const 2).add
        ((measurable_fst.mul measurable_snd.sin).pow_const 2)))

/-- Along a ray in the plane orthogonal to the axis, pass from the planar radius `ρ`
to the spatial radius `r = √(u² + ρ²)`. -/
theorem lintegral_Ioi_sqrt (u : ℝ) (K : ℝ → ℝ≥0∞) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * K (Real.sqrt (u ^ 2 + ρ ^ 2))) =
      ∫⁻ r in Ioi |u|, ENNReal.ofReal r * K r := by
  set f : ℝ → ℝ := fun ρ => Real.sqrt (u ^ 2 + ρ ^ 2)
  have hpos : ∀ ρ : ℝ, 0 < ρ → 0 < u ^ 2 + ρ ^ 2 := fun ρ hρ => by positivity
  have himage : f '' Ioi 0 = Ioi |u| := by
    ext r
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      change |u| < Real.sqrt (u ^ 2 + ρ ^ 2)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by have : 0 < ρ := hρ; nlinarith)
    · intro hr
      have hr : |u| < r := hr
      have hr0 : 0 ≤ r := (abs_nonneg u).trans hr.le
      have hlt : u ^ 2 < r ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hr (abs_nonneg u) two_ne_zero
      refine ⟨Real.sqrt (r ^ 2 - u ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
      change Real.sqrt (u ^ 2 + Real.sqrt (r ^ 2 - u ^ 2) ^ 2) = r
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq hr0]
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (ρ / Real.sqrt (u ^ 2 + ρ ^ 2)) (Ioi 0) ρ := by
    intro ρ hρ
    have h1 : HasDerivAt (fun ρ : ℝ => u ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_add (u ^ 2)
    have h2 := h1.sqrt (hpos ρ hρ).ne'
    convert h2.hasDerivWithinAt using 1
    have : Real.sqrt (u ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos ρ hρ)).ne'
    field_simp
  have hinj : InjOn f (Ioi 0) := by
    intro a ha b hb hab
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    have := congrArg (· ^ 2) hab
    simp only [f, Real.sq_sqrt (hpos a ha).le, Real.sq_sqrt (hpos b hb).le] at this
    nlinarith
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ : 0 < ρ := hρ
  have hs := Real.sqrt_pos.mpr (hpos ρ hρ)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (div_pos hρ hs),
    div_mul_cancel₀ _ hs.ne']

/-- Fubini on the cone `|u| < r`. -/
theorem lintegral_cone_swap (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u : ℝ, ∫⁻ r in Ioi |u|, H (u, r)) = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-r) r, H (u, r) := by
  set S : Set (ℝ × ℝ) := {p | |p.1| < p.2}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.abs) measurable_snd
  set Φ := S.indicator H
  have hΦ : Measurable Φ := hH.indicator hS
  have h1 : ∀ u : ℝ, (∫⁻ r in Ioi |u|, H (u, r)) = ∫⁻ r, Φ (u, r) := by
    intro u
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  have h2 : ∀ r : ℝ, (∫⁻ u, Φ (u, r)) =
      (Ioi (0 : ℝ)).indicator (fun r => ∫⁻ u in Ioo (-r) r, H (u, r)) r := by
    intro r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), ← lintegral_indicator measurableSet_Ioo]
      congr 1 with u
      simp only [Φ, S, Set.indicator, mem_Ioo, mem_ofPred_eq, abs_lt]
      congr
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      simp only [Φ, S, Set.indicator, mem_ofPred_eq]
      exact ite_eq_right_iff.mpr fun h => absurd ((abs_nonneg u).trans_lt h) hr
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun u r => Φ (u, r)) hΦ.aemeasurable]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Ioi]

/-- The Cartesian volume integral of a function of the axial coordinate and the radius,
reduced to the radial variable and the axial chord `(-r, r)`. -/
theorem lintegral_axis_radius (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : Phys, F (y 0, ‖y‖)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-r) r, ENNReal.ofReal r * F (u, r) := by
  let E : Phys ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))
  have hE : MeasurePreserving E volume volume := by
    refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q => F (q.1, Real.sqrt (q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)))
  have hg : Measurable g := by
    refine hF.comp (measurable_fst.prodMk ?_)
    fun_prop
  have hEy : ∀ y : Phys, g (E y) = F (y 0, ‖y‖) := by
    intro y
    have hy : E y = (y 0, (y 1, y 2)) := rfl
    simp only [g, hy, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      add_assoc]
  simp_rw [← hEy]
  rw [hE.lintegral_comp_emb E.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod _ hg.aemeasurable]
  have hin : ∀ u : ℝ, (∫⁻ w : ℝ × ℝ, g (u, w)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi |u|, ENNReal.ofReal r * F (u, r) := by
    intro u
    have := lintegral_plane_radial (fun t => F (u, Real.sqrt (u ^ 2 + t)))
      (hF.comp (measurable_const.prodMk (by fun_prop)))
    simp only [g]
    rw [this, lintegral_Ioi_sqrt u (fun r => F (u, r))]
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_cone_swap (fun p => ENNReal.ofReal p.2 * F p)
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul hF)]

/-- Explicit normalized angular integral in Newton's shell calculation, for positive
separation and radius; at equality the pole is an integrable endpoint singularity.
The same integral as `ThermalCrystals.CoulombBlobComparison.angular_coulomb_integral`. -/
theorem angular_coulomb_integral {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    (1 / 2) * (∫ t in (-1 : ℝ)..1,
      (d ^ 2 + a ^ 2 - (2 * d * a) * t) ^ (-1 / 2 : ℝ)) = 1 / max d a := by
  have hc : 2 * d * a ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_sub_mul (fun u : ℝ => u ^ (-1 / 2 : ℝ)) hc
    (d ^ 2 + a ^ 2)]
  rw [show d ^ 2 + a ^ 2 - (2 * d * a) * 1 = (d - a) ^ 2 by ring,
    show d ^ 2 + a ^ 2 - (2 * d * a) * (-1) = (d + a) ^ 2 by ring]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, smul_eq_mul]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_pos (add_pos hd ha)]
  rcases le_total d a with hda | had
  · rw [max_eq_right hda, abs_of_nonpos (sub_nonpos.mpr hda)]
    field_simp [hd.ne', ha.ne']
    ring
  · rw [max_eq_left had, abs_of_nonneg (sub_nonneg.mpr had)]
    field_simp [hd.ne', ha.ne']
    ring

/-- The Coulomb kernel along the axial chord of the sphere of radius `r`. -/
theorem lintegral_chord_coulomb {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫⁻ u in Ioo (-r) r, ENNReal.ofReal ((s ^ 2 - 2 * s * u + r ^ 2) ^ (-1 / 2 : ℝ))) =
      ENNReal.ofReal (2 * r / max s r) := by
  set k : ℝ → ℝ := fun u => (s ^ 2 - 2 * s * u + r ^ 2) ^ (-1 / 2 : ℝ)
  have hk : ∀ t, k (r * t) = (s ^ 2 + r ^ 2 - (2 * s * r) * t) ^ (-1 / 2 : ℝ) := by
    intro t; simp only [k]; ring_nf
  have hval : (∫ u in (-r)..r, k u) = 2 * r / max s r := by
    have h := intervalIntegral.integral_comp_mul_left k (c := r) hr.ne' (a := -1) (b := 1)
    simp only [hk, mul_neg, mul_one] at h
    have h2 := angular_coulomb_integral hs hr
    rw [h, smul_eq_mul] at h2
    have hm : 0 < max s r := lt_max_of_lt_left hs
    field_simp at h2 ⊢
    linarith
  have hint : IntervalIntegrable k volume (-r) r := by
    by_contra h
    rw [intervalIntegral.integral_undef h] at hval
    have : 0 < 2 * r / max s r := div_pos (by linarith) (lt_max_of_lt_left hs)
    linarith
  have hnn : ∀ u ∈ Ioc (-r) r, 0 ≤ k u := fun u hu =>
    Real.rpow_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hu.2 hs.le, sq_nonneg (s - r)]) _
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hval, intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith)).mp hint) ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall hnn))]

/-- Newton's theorem on the axis, as an identity of Lebesgue integrals: for a nonnegative
radial profile `g`, the Coulomb potential at the point `s e₀` (with
`‖s e₀ - y‖² = s² - 2 s y₀ + ‖y‖²`) equals the shell formula. -/
theorem lintegral_newton_axis {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ g r)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Phys, ENNReal.ofReal (g ‖y‖ * (s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ))) =
      ∫⁻ y : Phys, ENNReal.ofReal (g ‖y‖ / max s ‖y‖) := by
  have h1 := lintegral_axis_radius
    (fun p => ENNReal.ofReal (g p.2 * (s ^ 2 - 2 * s * p.1 + p.2 ^ 2) ^ (-1 / 2 : ℝ)))
    (by fun_prop)
  have h2 := lintegral_axis_radius (fun p => ENNReal.ofReal (g p.2 / max s p.2)) (by fun_prop)
  simp only at h1 h2
  rw [h1, h2]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  simp_rw [ENNReal.ofReal_mul (hg0 r), ← mul_assoc]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_chord_coulomb hs hr, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (mul_nonneg hr.le (hg0 r)),
    ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (mul_nonneg hr.le (div_nonneg (hg0 r) (hs.le.trans (le_max_left _ _))))]
  congr 1
  ring

/-- The squared distance from a point of the axis. -/
theorem norm_axis_sub_sq (s : ℝ) (y : Phys) :
    ‖s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - y‖ ^ 2 =
      s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

/-- The distance from a point of the axis. -/
theorem norm_axis_sub (s : ℝ) (y : Phys) :
    ‖s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - y‖ =
      Real.sqrt (s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2) := by
  rw [← norm_axis_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Newton's theorem** (Lieb–Loss, *Analysis*, Theorem 9.7) for a nonnegative measurable
radial density on `ℝ³`: its Coulomb potential at `x ≠ 0` is the shell formula. -/
theorem integral_newton_shell {ρ : Phys → ℝ} (hmeas : Measurable ρ) (hnn : ∀ y, 0 ≤ ρ y)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) {x : Phys} (hx : x ≠ 0) :
    (∫ y, ρ y / ‖x - y‖) = ∫ y, ρ y / max ‖x‖ ‖y‖ := by
  set s := ‖x‖ with hs_def
  have hs : 0 < s := norm_pos_iff.mpr hx
  set e₀ : Phys := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set g : ℝ → ℝ := fun r => ρ (r • e₀)
  have hg : Measurable g := hmeas.comp (measurable_id.smul_const e₀)
  have hρg : ∀ y, ρ y = g ‖y‖ := fun y =>
    hrad _ _ (by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_norm])
  obtain ⟨R, hR⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq
    (x := s • e₀) (y := x) (by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hs])
  have hrot : (∫ y, ρ y / ‖x - y‖) = ∫ y, ρ y / ‖s • e₀ - y‖ := by
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
    congr 1 with y
    rw [← hR, ← map_sub, R.norm_map, hρg (R y), R.norm_map, ← hρg]
  rw [hrot]
  have hL : ∀ y : Phys, ρ y / ‖s • e₀ - y‖ =
      g ‖y‖ * (s ^ 2 - 2 * s * y 0 + ‖y‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    intro y
    rw [norm_axis_sub, hρg, div_eq_mul_inv, Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg (by rw [← norm_axis_sub_sq]; positivity)]
  have hRr : ∀ y : Phys, ρ y / max s ‖y‖ = g ‖y‖ / max s ‖y‖ := fun y => by rw [hρg]
  simp_rw [hL, hRr]
  rw [integral_eq_lintegral_of_nonneg_ae, integral_eq_lintegral_of_nonneg_ae,
    lintegral_newton_axis hg (fun r => hnn _) hs]
  · exact Eventually.of_forall fun y => div_nonneg (hnn _) (hs.le.trans (le_max_left _ _))
  · exact ((hg.comp measurable_norm).div (measurable_const.max measurable_norm)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => mul_nonneg (hnn _)
      (Real.rpow_nonneg (by rw [← norm_axis_sub_sq]; positivity) _)
  · fun_prop

/-- The radial derivative of the shell formula is minus the enclosed mass over `r²`. -/
theorem hasDerivAt_shell_potential {ρ : Phys → ℝ} (hc : Continuous ρ) (hnn : ∀ y, 0 ≤ ρ y)
    (hint : Integrable ρ volume) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => ∫ y, ρ y / max t ‖y‖) (-(greenEnclosedMass ρ r) / r ^ 2) r := by
  set F' : Phys → ℝ := (closedBall (0 : Phys) r).indicator fun y => -ρ y / r ^ 2
  have hlip : ∀ y : Phys, LipschitzOnWith (Real.nnabs (ρ y * (4 / r ^ 2)))
      (fun t => ρ y / max t ‖y‖) (Ioi (r / 2)) := by
    intro y
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    have ht : r / 2 < t := ht
    have ht' : r / 2 < t' := ht'
    have hA : r / 2 < max t ‖y‖ := ht.trans_le (le_max_left _ _)
    have hB : r / 2 < max t' ‖y‖ := ht'.trans_le (le_max_left _ _)
    have hr2 : 0 < r / 2 := by linarith
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hnn y) (by positivity)), Real.dist_eq,
      Real.dist_eq, div_sub_div _ _ (hr2.trans hA).ne' (hr2.trans hB).ne', abs_div,
      abs_of_pos (mul_pos (hr2.trans hA) (hr2.trans hB)),
      show ρ y * max t' ‖y‖ - max t ‖y‖ * ρ y = ρ y * (max t' ‖y‖ - max t ‖y‖) by ring,
      abs_mul, abs_of_nonneg (hnn y), abs_sub_comm, div_le_iff₀ (mul_pos (hr2.trans hA) (hr2.trans hB))]
    have h1 := abs_max_sub_max_le_abs t t' ‖y‖
    have h2 : r ^ 2 / 4 ≤ max t ‖y‖ * max t' ‖y‖ := by nlinarith
    calc ρ y * |max t ‖y‖ - max t' ‖y‖| ≤ ρ y * |t - t'| :=
          mul_le_mul_of_nonneg_left h1 (hnn y)
      _ = ρ y * (4 / r ^ 2) * |t - t'| * (r ^ 2 / 4) := by field_simp
      _ ≤ ρ y * (4 / r ^ 2) * |t - t'| * (max t ‖y‖ * max t' ‖y‖) := by
          gcongr
          exact mul_nonneg (mul_nonneg (hnn y) (by positivity)) (abs_nonneg _)
  have hsph : ∀ᵐ y : Phys, ‖y‖ ≠ r := by
    have h0 : (volume : Measure Phys) (sphere 0 r) = 0 := Measure.addHaar_sphere volume 0 r
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
    simpa using hy
  have hdiff : ∀ᵐ y : Phys, HasDerivAt (fun t => ρ y / max t ‖y‖) (F' y) r := by
    filter_upwards [hsph] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hF : F' y = -ρ y / r ^ 2 :=
        indicator_of_mem (mem_closedBall_zero_iff.mpr hlt.le) _
      rw [hF]
      have hd : HasDerivAt (fun t : ℝ => ρ y * t⁻¹) (ρ y * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr.ne').const_mul (ρ y)
      convert hd.congr_of_eventuallyEq ?_ using 1
      · field_simp
      · filter_upwards [Ioi_mem_nhds hlt] with t ht
        rw [max_eq_left (le_of_lt ht), div_eq_mul_inv]
    · have hF : F' y = 0 :=
        indicator_of_notMem (fun h => (not_le.mpr hgt) (mem_closedBall_zero_iff.mp h)) _
      rw [hF]
      apply (hasDerivAt_const r (ρ y / ‖y‖)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hgt] with t ht
      rw [max_eq_right (le_of_lt ht)]
  have hmeasF : ∀ t, AEStronglyMeasurable (fun y : Phys => ρ y / max t ‖y‖) volume := fun t =>
    (hc.measurable.div (measurable_const.max measurable_norm)).aestronglyMeasurable
  have hFr : Integrable (fun y : Phys => ρ y / max r ‖y‖) volume := by
    refine (hint.div_const r).mono' (hmeasF r) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnn y) (hr.le.trans (le_max_left _ _)))]
    exact div_le_div_of_nonneg_left (hnn y) hr (le_max_left _ _)
  have hF'meas : AEStronglyMeasurable F' volume :=
    ((hc.measurable.neg.div_const _).indicator measurableSet_closedBall).aestronglyMeasurable
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (Ioi_mem_nhds (by linarith : r / 2 < r))
    (Eventually.of_forall hmeasF) hFr hF'meas (Eventually.of_forall hlip)
    (hint.mul_const _) hdiff
  convert hD using 1
  simp only [F', greenEnclosedMass]
  rw [integral_indicator measurableSet_closedBall, integral_div, integral_neg]

end ThermalCrystals.NewtonShell

namespace ThermalCrystals

open NewtonShell

/-- The Coulomb convolution of a smooth radial compact unit probability is the shell formula
off the origin. -/
theorem greenBareCoulomb_conv_shell {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) {x : Phys}
    (hx : x ≠ 0) :
    (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x =
      ∫ y, ρ y / max ‖x‖ ‖y‖ := by
  rw [convolution_def, ← integral_newton_shell hρ.smooth.continuous.measurable hρ.nonneg
    hρ.radial hx, ← integral_sub_left_eq_self (fun y => ρ y / ‖x - y‖) volume x]
  congr 1 with t
  simp only [ContinuousLinearMap.mul_apply', greenBareCoulomb, sub_sub_cancel]
  ring

/-- Newton's enclosed-mass law for every smooth radial compact
unit probability on physical space, proved from Mathlib (cylindrical coordinates, the
explicit chord integral, and differentiation under the integral sign). -/
theorem newtonEnclosedMassLaw : NewtonEnclosedMassLaw := by
  intro a ρ hρ
  refine ⟨fun x hx => greenBareCoulomb_conv_shell hρ hx, fun e he r hr => ?_⟩
  have hD := hasDerivAt_shell_potential hρ.smooth.continuous hρ.nonneg hρ.integrable hr
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht : 0 < t := ht
  have hte : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  rw [greenBareCoulomb_conv_shell hρ (by rw [← norm_pos_iff, hte]; exact ht), hte]

end ThermalCrystals
