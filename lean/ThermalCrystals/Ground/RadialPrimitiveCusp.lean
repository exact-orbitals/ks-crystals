import ThermalCrystals.Ground.RadialPrimitiveEstimate

/-! # The monopole and dipole radial primitives at a Coulomb centre -/

noncomputable section
open Set Filter
open scoped Topology

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem radialSourceTerm_bound (m : ℕ) {c a t B : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (ht : 0 ≤ t) {v : H} (hv : ‖v‖ ≤ B) :
    ‖(c*t^m*Real.exp (-a*t)) • v‖ ≤ (c*t^m)*B := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have exp_le : Real.exp (-a*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) exp_le) hv (norm_nonneg _) (by positivity)

/-- A bounded mean source gives the Coulomb slope −ζ and a quadratic error.
All constants are explicit in the radius, charge, and bounds on source and
gauged coefficient. -/
theorem radialPrimitive_mean_cusp {R ζ Q B : ℝ} (hζ : 0 ≤ ζ) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    {b db J q : ℝ → H} {β : H} (hb : Tendsto b (𝓝[>] 0) (𝓝 β))
    (hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0))
    (der : ∀ t ∈ Ioo 0 R, HasDerivAt b (db t) t)
    (flux : ∀ t ∈ Ioo 0 R, J t = (t^2 * Real.exp (-(2*ζ)*t)) • db t)
    (ode : ∀ t ∈ Ioo 0 R, HasDerivAt J
      (-((2*t^2*Real.exp (-ζ*t)) • q t) - (ζ^2*t^2*Real.exp (-(2*ζ)*t)) • b t) t)
    (src : ∀ t ∈ Ioo 0 R, ‖q t‖ ≤ Q) (bnd : ∀ t ∈ Ioo 0 R, ‖b t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    ‖Real.exp (-ζ*t) • b t - (1-ζ*t) • β‖ ≤
      ((2*Q+ζ^2*B)*Real.exp ((2*ζ)*R) + ζ^2*‖β‖)*t^2 := by
  let M := 2*Q+ζ^2*B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have slope (s : ℝ) (hs : s ∈ Ioo 0 R) :
      ‖db s‖ ≤ (M*Real.exp ((2*ζ)*R))*s^(1:ℝ) := by
    have h := radialPrimitive_flux_derivative (k := 2) (e := (2:ℝ)) (by positivity : 0 ≤ 2*ζ)
      hM (by norm_num) hJ0 ode flux (fun x hx => ?_) hs
    · norm_num at h ⊢
      exact h
    · rw [Real.rpow_two]
      calc _ ≤ ‖(2*x^2*Real.exp (-ζ*x)) • q x‖ + ‖(ζ^2*x^2*Real.exp (-(2*ζ)*x)) • b x‖ := by
              simpa only [norm_neg] using norm_sub_le (-((2*x^2*Real.exp (-ζ*x)) • q x)) _
        _ ≤ (2*x^2)*Q+(ζ^2*x^2)*B :=
          add_le_add (radialSourceTerm_bound 2 (by norm_num) hζ hx.1.le (src x hx))
            (radialSourceTerm_bound 2 (sq_nonneg _) (by positivity) hx.1.le (bnd x hx))
        _ = _ := by dsimp [M]; ring
  have profile := radialPrimitive_profile_bound (C := M*Real.exp ((2*ζ)*R)) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1) hb der slope ht
  norm_num at profile
  calc _ ≤ ‖b t - β‖ + (ζ^2*t^2)*‖β‖ := radialPrimitive_ungauge hζ ht.1.le
    _ ≤ (M*Real.exp ((2*ζ)*R))*t^2 + (ζ^2*t^2)*‖β‖ := add_le_add profile le_rfl
    _ = _ := by dsimp only [M]; ring

/-- A dipole source of order one half gives the dipole Coulomb slope −ζ/2.
The bound applies to the physical coefficient p=t exp(−ζt/2)b, and its
constant is independent of the target Hilbert space. -/
theorem radialPrimitive_dipole_cusp {R ζ Q B : ℝ} (hR : R ≤ 1) (hζ : 0 ≤ ζ) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    {b db J q : ℝ → H} {β : H} (hb : Tendsto b (𝓝[>] 0) (𝓝 β))
    (hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0))
    (der : ∀ t ∈ Ioo 0 R, HasDerivAt b (db t) t)
    (flux : ∀ t ∈ Ioo 0 R, J t = (t^4 * Real.exp (-ζ*t)) • db t)
    (ode : ∀ t ∈ Ioo 0 R, HasDerivAt J
      (-((2*t^3*Real.exp (-(ζ/2)*t)) • q t) - ((ζ^2/4)*t^4*Real.exp (-ζ*t)) • b t) t)
    (src : ∀ t ∈ Ioo 0 R, ‖q t‖ ≤ Q*t^(1/2:ℝ)) (bnd : ∀ t ∈ Ioo 0 R, ‖b t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    ‖(t*Real.exp (-(ζ/2)*t)) • b t - (t*(1-(ζ/2)*t)) • β‖ ≤
      ((2*Q+(ζ^2/4)*B)*Real.exp (ζ*R) + (ζ/2)^2*‖β‖)*t^(5/2:ℝ) := by
  let M := 2*Q+(ζ^2/4)*B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have slope (s : ℝ) (hs : s ∈ Ioo 0 R) :
      ‖db s‖ ≤ (M*Real.exp (ζ*R))*s^(1/2:ℝ) := by
    have h := radialPrimitive_flux_derivative (k := 4) (e := (7/2:ℝ)) hζ hM
      (by norm_num) hJ0 ode flux (fun x hx => ?_) hs
    · norm_num at h ⊢
      exact h
    · have decay : x^(4:ℕ) ≤ x^(7/2:ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.le.trans hR) (by norm_num)
      have split : x^(7/2:ℝ) = x^3*x^(1/2:ℝ) := by
        rw [show (7/2:ℝ)=3+1/2 by norm_num, Real.rpow_add hx.1]
        norm_num
      calc _ ≤ ‖(2*x^3*Real.exp (-(ζ/2)*x)) • q x‖ + ‖((ζ^2/4)*x^4*Real.exp (-ζ*x)) • b x‖ := by
              simpa only [norm_neg] using norm_sub_le (-((2*x^3*Real.exp (-(ζ/2)*x)) • q x)) _
        _ ≤ (2*x^3)*(Q*x^(1/2:ℝ))+((ζ^2/4)*x^4)*B :=
          add_le_add (radialSourceTerm_bound 3 (by norm_num) (by positivity) hx.1.le (src x hx))
            (radialSourceTerm_bound 4 (by positivity) hζ hx.1.le (bnd x hx))
        _ ≤ (2*x^3)*(Q*x^(1/2:ℝ))+((ζ^2/4)*x^(7/2:ℝ))*B := by gcongr
        _ = _ := by rw [split]; dsimp [M]; ring
  have profile := radialPrimitive_profile_bound (C := M*Real.exp (ζ*R)) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1/2) hb der slope ht
  have small : t^(2:ℕ) ≤ t^((1/2:ℝ)+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.le.trans hR) (by norm_num)
  have h := radialPrimitive_ungauge (b := b t) (β := β) (a := ζ/2) (by positivity) ht.1.le
  have rem : ‖Real.exp (-(ζ/2)*t) • b t - (1-(ζ/2)*t) • β‖ ≤
      (M*Real.exp (ζ*R) + (ζ/2)^2*‖β‖)*t^((1/2:ℝ)+1) := by
    refine h.trans ((add_le_add profile (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left small (sq_nonneg (ζ/2))) (norm_nonneg β))).trans_eq ?_)
    ring
  rw [mul_smul, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le]
  refine (mul_le_mul_of_nonneg_left rem ht.1.le).trans_eq ?_
  have power : t^(5/2:ℝ) = t^((1/2:ℝ)+1)*t := by
    convert Real.rpow_add_one (x := t) (y := (1/2:ℝ)+1) ht.1.ne' using 1
    norm_num
  rw [power]
  dsimp [M]
  ring

end ThermalCrystals.Ground
