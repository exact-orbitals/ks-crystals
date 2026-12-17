import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Endpoint estimates for the radial Coulomb primitives -/

noncomputable section
open Set Filter
open scoped Topology

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A derivative bound on the punctured ray integrates to the endpoint
whenever the function has a right limit there. -/
theorem radialPrimitive_increment {f df : ℝ → H} {v : H} {R t K : ℝ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 v)) (ht : 0 < t) (htR : t < R)
    (der : ∀ x ∈ Ioo 0 R, HasDerivAt f (df x) x)
    (bd : ∀ x ∈ Ioo 0 t, ‖df x‖ ≤ K) :
    ‖f t - v‖ ≤ K * t := by
  have lim := (tendsto_const_nhds.sub h0 : Tendsto (fun x => f t - f x) (𝓝[>] 0) _).norm
  have rhs : Tendsto (fun x : ℝ => K*(t-x)) (𝓝[>] 0) (𝓝 (K*t)) := by
    have continuous : Continuous (fun x : ℝ => K*(t-x)) := by fun_prop
    simpa only [sub_zero] using (continuous.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto lim rhs
  filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  apply norm_image_sub_le_of_norm_deriv_le_segment' (f' := df)
  · intro y hy
    exact (der y ⟨hx.1.trans_le hy.1,hy.2.trans_lt htR⟩).hasDerivWithinAt
  · intro y hy
    exact bd y ⟨hx.1.trans_le hy.1,hy.2⟩
  · exact right_mem_Icc.mpr hx.2.le

/-- If the gauged flux is s^k exp(-a s) b′ and its derivative is bounded
by M s^e with zero endpoint flux, integrating it yields the sharp gain of
one power before dividing by the radial weight. -/
theorem radialPrimitive_flux_derivative {J DJ db : ℝ → H} {a R M e : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (he : 0 ≤ e)
    (h0 : Tendsto J (𝓝[>] 0) (𝓝 0))
    (hJ : ∀ t ∈ Ioo 0 R, HasDerivAt J (DJ t) t)
    (hflux : ∀ t ∈ Ioo 0 R, J t = (t^k * Real.exp (-a*t)) • db t)
    (bd : ∀ t ∈ Ioo 0 R, ‖DJ t‖ ≤ M*t^e) {t : ℝ} (ht : t ∈ Ioo 0 R) :
    ‖db t‖ ≤ (M*Real.exp (a*R)) * t^(e+1-k) := by
  have ht0 : 0 < t := ht.1
  have cap : ‖J t‖ ≤ (M*t^e)*t := by
    simpa only [sub_zero] using radialPrimitive_increment h0 ht.1 ht.2 hJ
      (fun x hx => (bd x ⟨hx.1,hx.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le he) hM))
  rw [hflux t ht, norm_smul, Real.norm_of_nonneg (by positivity)] at cap
  have et : Real.exp (a*t) ≤ Real.exp (a*R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le ha)
  have power : t^(e+1-k) * t^k = t^e * t := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht.1, sub_add_cancel, Real.rpow_add_one ht.1.ne']
  apply le_of_mul_le_mul_left (a := t^k * Real.exp (-a*t)) (by
    refine cap.trans ?_
    calc (M*t^e)*t = (Real.exp (-a*t) * (M*Real.exp (a*t))) * (t^e*t) := by
            rw [neg_mul, Real.exp_neg]
            field_simp
        _ ≤ (Real.exp (-a*t) * (M*Real.exp (a*R))) * (t^e*t) := by gcongr
        _ = _ := by rw [← power]; ring)
  positivity

/-- The quadratic error of the decaying Coulomb exponential is uniform on
the nonnegative ray, even for large charge. -/
theorem radialPrimitive_exp_remainder {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    |Real.exp (-a*t) - (1-a*t)| ≤ a^2*t^2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let f (x : ℝ) := Real.exp (-a*x) - (1-a*x)
  have der (x : ℝ) : HasDerivAt f (a*(1-Real.exp (-a*x))) x := by
    have h := ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-a))).sub
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul a))
    change HasDerivAt f (Real.exp (-a*x)*(-a*1) - (0-a*1)) x at h
    convert h using 1
    ring
  have hz : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using ((der 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have cap (x : ℝ) (hx : x ∈ Ioo 0 t) : ‖a*(1-Real.exp (-a*x))‖ ≤ a^2*t := by
    have neg : -a*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hx.1.le
    have pos : 0 ≤ 1-Real.exp (-a*x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr neg)
    rw [Real.norm_of_nonneg (mul_nonneg ha pos)]
    have one := Real.add_one_le_exp (-a*x)
    calc a*(1-Real.exp (-a*x)) ≤ a*(a*x) := by gcongr; linarith
      _ ≤ a^2*t := by rw [← mul_assoc, ← sq]; gcongr; exact hx.2.le
  have inc := radialPrimitive_increment (R := t+1) hz ht (lt_add_one t)
    (fun x _ => der x) cap
  simpa [f, sq, mul_assoc] using inc

/-- Bounds on the derivatives of a gauged profile pass to its value at the
endpoint without using a derivative at zero. -/
theorem radialPrimitive_profile_bound {b db : ℝ → H} {β : H} {C R e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hb : Tendsto b (𝓝[>] 0) (𝓝 β))
    (der : ∀ s ∈ Ioo 0 R, HasDerivAt b (db s) s)
    (cap : ∀ s ∈ Ioo 0 R, ‖db s‖ ≤ C*s^e) {t : ℝ} (ht : t ∈ Ioo 0 R) :
    ‖b t - β‖ ≤ C*t^(e+1) := by
  rw [Real.rpow_add_one ht.1.ne', ← mul_assoc]
  exact radialPrimitive_increment hb ht.1 ht.2 der fun x hx =>
    (cap x ⟨hx.1,hx.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le he) hC)

/-- Undo the gauge without losing the linear Coulomb coefficient. -/
theorem radialPrimitive_ungauge {b β : H} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ‖Real.exp (-a*t) • b - (1-a*t) • β‖ ≤ ‖b-β‖ + (a^2*t^2)*‖β‖ := by
  have hExp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)
  calc ‖Real.exp (-a*t) • b - (1-a*t) • β‖ =
      ‖Real.exp (-a*t) • (b-β) + (Real.exp (-a*t)-(1-a*t)) • β‖ := by
        rw [smul_sub,sub_smul (Real.exp (-a*t)) (1-a*t) β]
        congr 1
        abel
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hExp)
        (mul_le_mul_of_nonneg_right (radialPrimitive_exp_remainder ha ht) (norm_nonneg _)))

end ThermalCrystals.Ground
