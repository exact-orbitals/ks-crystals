import ThermalCrystals.NearbyResolventLevels
import ThermalCrystals.ContinuumTargetTruncation
import ThermalCrystals.ContinuumTargetWeightedPoincare

/-! Level-set truncation for the weighted fibre eigen-equation near the zone centre.

For a bottom orbital `g` and a band `φ` of a nearby fibre, the quotient `χ = φ / g` solves a
weighted equation whose zeroth-order term has the sign of an eigenvalue problem. This file
proves that a solution `U` of that equation which is close to one in the weighted mean square
is uniformly close to one, provided the twist energy of the fibre is small. The constants
depend on the floor of the weight and on its `L^{8/5}` norm only. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient ThermalCrystals.Nearby ThermalCrystals.NearbyTruncation
open ContinuumTarget

/-- Hölder's inequality for a weighted integral of a nonnegative function supported in a set:
only the weight of that set enters. -/
theorem weighted_holder {w F : Cell → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hw : ∀ x, 0 ≤ w x) (hF : ∀ x, 0 ≤ F x) (hFm : AEStronglyMeasurable F μcell)
    (hwi : Integrable w μcell) {s : Set Cell} (hs : NullMeasurableSet s μcell)
    (hsupp : ∀ x, x ∉ s → F x = 0) (hi : Integrable (fun x => w x * F x^p) μcell) :
    (∫ x, w x * F x ∂μcell) ≤
      (∫ x, w x * F x^p ∂μcell)^(1/p) * (∫ x in s, w x ∂μcell)^(1/q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1/p + 1/q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  let f : Cell → ℝ := fun x => w x^(1/p) * F x
  let G : Cell → ℝ := s.indicator (fun x => w x^(1/q))
  have hfp (x : Cell) : f x^p = w x * F x^p := by
    change (w x^(1/p) * F x)^p = _
    rw [Real.mul_rpow (Real.rpow_nonneg (hw x) _) (hF x), ← Real.rpow_mul (hw x),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hGq (x : Cell) : G x^q = s.indicator w x := by
    by_cases hx : x ∈ s
    · simp only [G, indicator_of_mem hx]
      rw [← Real.rpow_mul (hw x), one_div_mul_cancel hq0.ne', Real.rpow_one]
    · simp only [G, indicator_of_notMem hx]
      exact Real.zero_rpow hq0.ne'
  have hfG (x : Cell) : f x * G x = w x * F x := by
    by_cases hx : x ∈ s
    · simp only [f, G, indicator_of_mem hx]
      have h1 : w x^(1/p) * w x^(1/q) = w x := by
        rw [← Real.rpow_add' (hw x) (by rw [hsum]; exact one_ne_zero), hsum, Real.rpow_one]
      calc w x^(1/p) * F x * w x^(1/q) = (w x^(1/p) * w x^(1/q)) * F x := by ring
        _ = _ := by rw [h1]
    · simp only [f, G, indicator_of_notMem hx, hsupp x hx, mul_zero]
  have hwm := hwi.aestronglyMeasurable
  have hfm : AEStronglyMeasurable f μcell :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1/p)).comp_aestronglyMeasurable hwm).mul hFm
  have hGm : AEStronglyMeasurable G μcell :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1/q)).comp_aestronglyMeasurable
      hwm).indicator₀ hs
  have hf0 (x : Cell) : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg (hw x) _) (hF x)
  have hG0 (x : Cell) : 0 ≤ G x := indicator_nonneg (fun y _ => Real.rpow_nonneg (hw y) _) x
  have hfL : MemLp f (ENNReal.ofReal p) μcell := by
    rw [← integrable_norm_rpow_iff hfm (by simp [hp0]) (by simp), ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_of_nonneg (hf0 _), hfp] using hi
  have hGL : MemLp G (ENNReal.ofReal q) μcell := by
    rw [← integrable_norm_rpow_iff hGm (by simp [hq0]) (by simp), ENNReal.toReal_ofReal hq0.le]
    simpa only [Real.norm_of_nonneg (hG0 _), hGq] using hwi.indicator₀ hs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall hf0) (.of_forall hG0) hfL hGL
  simp only [hfG, hfp, hGq] at h
  rwa [integral_indicator₀ hs] at h

private theorem memH1_sub_const {U : Cell → ℂ} (hU : MemH1 U) (c : ℂ) :
    MemH1 (fun x => U x - c) := by
  have hc := memH1_smul (memH1_mFourier (0 : Fin 3 → ℤ)) (-c)
  convert memH1_add hU hc using 1
  funext x
  simp [sub_eq_add_neg, UnitAddTorus.mFourier_zero]

private theorem realInner_integrable' {u v : Cell → ℂ} (hu : MemLp u 2 μcell)
    (hv : MemLp v 2 μcell) : Integrable (fun x => ⟪u x, v x⟫_ℝ) μcell := by
  simpa only [Complex.inner, mul_comm, RCLike.re_to_complex] using
    (Uniqueness.inner2_pair_integrable hu hv).re

private theorem weighted_inner_re {g : Cell → ℝ} {f v : Cell → ℂ}
    (hgb : MemLp (fun x => g x^2) ∞ μcell) (hf : MemLp f 2 μcell) (hv : MemLp v 2 μcell) :
    (∫ x, g x^2 * ⟪f x, v x⟫_ℝ ∂μcell) =
      (∫ x, (g x : ℂ)^2 * (conj (f x) * v x) ∂μcell).re := by
  have hm : MemLp (fun x => (g x:ℂ)^2) ∞ μcell := by
    have hh : MemLp (fun x => ((g x^2 : ℝ) : ℂ)) ∞ μcell := hgb.ofReal
    simpa only [Complex.ofReal_pow] using hh
  have hi : Integrable (fun x => (g x:ℂ)^2 * (conj (f x) * v x)) μcell :=
    (Uniqueness.inner2_pair_integrable hf hv).mul_of_top_right hm
  rw [← RCLike.re_to_complex, ← integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inner,
    mul_comm (v x)]

/-- Truncation energy of the weighted fibre eigen-equation at the level `a`. The radial
truncation of the error `U - 1` is the test function. The forcing by the twist is absorbed by
Young's inequality; the zeroth-order term stays on the right. -/
theorem eigen_truncation_energy (L : Lattice) (κ : Fin 3 → ℝ) {g : Cell → ℝ} {U : Cell → ℂ}
    {lam a : ℝ} (hU : MemH1 U) (hUB : MemLp U ∞ μcell)
    (hgb : MemLp (fun x => g x^2) ∞ μcell) (hlam : 0 ≤ lam) (ha : 0 ≤ a)
    (hw : ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hU i x) * covGrad L κ hη i x) ∂μcell) =
        (2 * (lam : ℂ)) * ∫ x, (g x : ℂ)^2 * (conj (U x) * η x) ∂μcell)
    (hz : MemH1 (fun x => (levelExcess (fun y => U y - 1) a x : ℂ))) :
    (∫ x, g x^2 * gradientEnergy L hz x ∂μcell) ≤
      (2 * L.kin κ 0) * activeMass g (fun y => U y - 1) a
        + (4*lam + 1) * (∫ x, g x^2 * (levelExcess (fun y => U y - 1) a x)^2 ∂μcell)
        + 4*lam*(a+1) * ∫ x, g x^2 * levelExcess (fun y => U y - 1) a x ∂μcell := by
  classical
  let u : Cell → ℂ := fun x => U x - 1
  have hu : MemH1 u := memH1_sub_const hU 1
  let η : Cell → ℂ := fun x => radial a (u x)
  have hη : MemH1 η := radial_memH1 ha hu
  let z : Cell → ℝ := levelExcess u a
  have hzη (x : Cell) : ‖η x‖ = z x := norm_radial ha (u x)
  have hηB : MemLp η ∞ μcell := by
    refine (hUB.sub (memLp_const (1:ℂ))).mono hη.1.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [hzη]
    change max (‖u x‖ - a) 0 ≤ ‖u x‖
    exact max_le (sub_le_self _ ha) (norm_nonneg _)
  let s : Set Cell := {x | a ≤ ‖u x‖}
  have hs : NullMeasurableSet s μcell :=
    nullMeasurableSet_le aemeasurable_const hu.1.aestronglyMeasurable.norm.aemeasurable
  let K := 2*L.kin κ 0
  have hK : K = ∑ i, (L.momentum κ 0 i)^2 := by unfold K Lattice.kin; ring
  have hg : Integrable (fun x => g x^2) μcell :=
    memLp_one_iff_integrable.mp (hgb.mono_exponent le_top)
  let D (i : Fin 3) (x : Cell) : ℝ := ⟪covGrad L κ hU i x, covGrad L κ hη i x⟫_ℝ
  have hD (i : Fin 3) : Integrable (fun x => g x^2 * D i x) μcell :=
    (realInner_integrable' (Lp.memLp _) (Lp.memLp _)).mul_of_top_right hgb
  have hUη : Integrable (fun x => g x^2 * ⟪U x, η x⟫_ℝ) μcell :=
    (realInner_integrable' hU.1 hη.1).mul_of_top_right hgb
  have hzi2 : Integrable (fun x => g x^2 * z x^2) μcell := by
    have h : Integrable (fun x => g x^2 * ‖η x‖^2) μcell :=
      (hη.1.integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hgb
    simpa only [hzη] using h
  have hzi1 : Integrable (fun x => g x^2 * z x) μcell := by
    have h : Integrable (fun x => g x^2 * ‖η x‖) μcell :=
      (hη.1.integrable (by norm_num)).norm.mul_of_top_right hgb
    simpa only [hzη] using h
  have hreal : (∑ i, ∫ x, g x^2 * D i x ∂μcell) =
      2*lam * ∫ x, g x^2 * ⟪U x, η x⟫_ℝ ∂μcell := by
    have h := congrArg Complex.re (hw η hη hηB)
    rw [Complex.re_sum, show (2 * (lam:ℂ)) = ((2*lam : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul] at h
    simp_rw [← weighted_inner_re hgb (Lp.memLp _) (Lp.memLp _)] at h
    rw [← weighted_inner_re hgb hU.1 hη.1] at h
    exact h
  have hpt : ∀ᵐ x ∂μcell, g x^2 * gradientEnergy L hz x ≤
      K * s.indicator (fun y => g y^2) x + 2 * (∑ i, g x^2 * D i x) + g x^2 * z x^2 := by
    filter_upwards [ae_all_iff.2 (covGrad_truncation L κ hu ha),
      ae_all_iff.2 (covGrad_error L κ hU hu)] with x hx he
    have hsingle (i : Fin 3) :
        ‖covGrad L 0 hz i x‖^2 ≤ (if x ∈ s then (L.momentum κ 0 i)^2 else 0) + 2 * D i x := by
      have h1 : ‖covGrad L 0 hz i x‖^2 ≤ ‖covGrad L κ hη i x‖^2 := (hx i).1
      have h2 : ‖covGrad L κ hη i x‖^2 ≤ ⟪covGrad L κ hu i x, covGrad L κ hη i x⟫_ℝ := by
        rw [Complex.inner, mul_comm]
        exact (hx i).2.1
      have hei : covGrad L κ hU i x =
          covGrad L κ hu i x + Complex.I*(L.momentum κ 0 i : ℂ) := (he i).symm
      change _ ≤ _ + 2 * ⟪covGrad L κ hU i x, covGrad L κ hη i x⟫_ℝ
      rw [hei, inner_add_left]
      by_cases hxs : x ∈ s
      · rw [ite_eq_left hxs]
        let p := Complex.I*(L.momentum κ 0 i : ℂ)
        let v := covGrad L κ hη i x
        have hcross : -(‖p‖*‖v‖) ≤ ⟪p, v⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm p v)).1
        have hnorm : ‖p‖^2 = (L.momentum κ 0 i)^2 := by simp [p, Real.norm_eq_abs]
        nlinarith only [h1, h2, hcross, sq_nonneg (‖p‖-‖v‖), hnorm]
      · have hv : covGrad L κ hη i x = 0 := (hx i).2.2 (lt_of_not_ge hxs)
        rw [ite_eq_right hxs, hv, inner_zero_right, inner_zero_right]
        rw [hv] at h1
        simpa using h1
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsingle i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hpoint : gradientEnergy L hz x ≤
        (if x ∈ s then K else 0) + 2 * (∑ i, D i x) + z x^2 := by
      unfold gradientEnergy
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      by_cases hxs : x ∈ s
      · simp only [hxs, ite_true, ← hK] at hsum ⊢
        linarith only [hsum]
      · simp only [hxs, ite_false, Finset.sum_const_zero] at hsum ⊢
        linarith only [hsum]
    have hh := mul_le_mul_of_nonneg_left hpoint (sq_nonneg (g x))
    rw [← Finset.mul_sum]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      rw [ite_eq_left hxs] at hh
      linarith only [hh]
    · rw [indicator_of_notMem hxs]
      rw [ite_eq_right hxs] at hh
      linarith only [hh]
  have hi : Integrable (fun x => K * s.indicator (fun y => g y ^2) x) μcell :=
    (hg.indicator₀ hs).const_mul K
  have hDs : Integrable (fun x => 2 * ∑ i, g x^2 * D i x) μcell :=
    (integrable_finsetSum Finset.univ fun i _ => hD i).const_mul 2
  have hiD : Integrable (fun x => K * s.indicator (fun y => g y ^2) x
      + 2 * ∑ i, g x^2 * D i x) μcell := hi.add hDs
  have h1 : (∫ x, g x^2 * gradientEnergy L hz x ∂μcell) ≤
      ∫ x, (K * s.indicator (fun y => g y ^2) x + 2 * ∑ i, g x^2 * D i x)
        + g x^2 * z x^2 ∂μcell :=
    integral_mono_ae (weighted_gradientEnergy_integrable L hz hgb) (hiD.add hzi2) hpt
  rw [integral_add hiD hzi2, integral_add hi hDs, integral_const_mul,
    integral_const_mul, integral_indicator₀ hs, integral_finsetSum _ fun i _ => hD i,
    hreal] at h1
  have h2 : (∫ x, g x^2 * ⟪U x, η x⟫_ℝ ∂μcell) ≤
      (∫ x, g x^2 * z x^2 ∂μcell) + (a+1) * ∫ x, g x^2 * z x ∂μcell := by
    rw [← integral_const_mul, ← integral_add hzi2 (hzi1.const_mul _)]
    apply integral_mono_ae hUη (hzi2.add (hzi1.const_mul _))
    filter_upwards with x
    have hU' : U x = u x + 1 := by simp [u]
    have h3 : ⟪u x, η x⟫_ℝ = z x^2 + a * z x := by
      rw [Complex.inner, mul_comm]
      exact mass_pair_exact ha (u x)
    have h4 : ⟪(1:ℂ), η x⟫_ℝ ≤ z x := by
      have h := real_inner_le_norm (1:ℂ) (η x)
      rwa [norm_one, one_mul, hzη] at h
    rw [hU', inner_add_left, h3]
    change g x^2 * (z x^2 + a * z x + ⟪(1:ℂ), η x⟫_ℝ) ≤ g x^2 * z x^2 + (a+1) * (g x^2 * z x)
    nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (g x))]
  have hm : activeMass g u a = ∫ x in s, g x^2 ∂μcell := rfl
  rw [← hm] at h1
  change _ ≤ K * activeMass g u a + (4*lam+1) * (∫ x, g x^2 * z x^2 ∂μcell)
    + 4*lam*(a+1) * ∫ x, g x^2 * z x ∂μcell
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*lam)]

/-- The absorption step in real numbers: `r²` is the weighted Sobolev norm of the truncation,
`t` and `y` are the powers `1/9` and `5/9` of the active mass `m`. -/
private theorem level_absorb {r m S Kk lam a I2 I1 t y : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hym : y^2 ≤ m) (hS : 0 ≤ S) (hK0 : 0 ≤ Kk) (hK1 : Kk ≤ 1)
    (hl0 : 0 ≤ lam) (hl : 2*lam ≤ Kk) (ha0 : 0 ≤ a) (ha : a ≤ 1/2)
    (hE : r^2 ≤ S * (Kk*m + (4*lam+1)*I2 + 4*lam*(a+1)*I1))
    (h2 : I2 ≤ r^2 * t) (h1 : I1 ≤ r * y) (hsmall : 3*S*t ≤ 1/4) :
    r^2 ≤ 2*S*(1+9*S)*Kk*m := by
  have hA : (4*lam+1)*I2 ≤ 3*(r^2*t) := by
    have h41 : 4*lam+1 ≤ 3 := by linarith
    have hrt : 0 ≤ r^2*t := by positivity
    calc (4*lam+1)*I2 ≤ (4*lam+1)*(r^2*t) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ 3*(r^2*t) := mul_le_mul_of_nonneg_right h41 hrt
  have hB : 4*lam*(a+1)*I1 ≤ 3*Kk*(r*y) := by
    have hc : 4*lam*(a+1) ≤ 3*Kk := by nlinarith
    calc 4*lam*(a+1)*I1 ≤ 4*lam*(a+1)*(r*y) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 3*Kk*(r*y) := mul_le_mul_of_nonneg_right hc (by positivity)
  have hY : S*(3*Kk*(r*y)) ≤ r^2/4 + 9*S^2*Kk*m := by
    have h0 : 0 ≤ (r/2 - 3*S*Kk*y)^2 := sq_nonneg _
    have h3 : Kk^2*y^2 ≤ Kk*m := by
      nlinarith [mul_nonneg (mul_nonneg hK0 (sub_nonneg.2 hK1)) (sq_nonneg y),
        mul_nonneg hK0 (sub_nonneg.2 hym)]
    have h4 : 9*S^2*(Kk^2*y^2) ≤ 9*S^2*(Kk*m) := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith only [h0, h4]
  have hT : S*(3*(r^2*t)) ≤ r^2/4 := by
    have h := mul_le_mul_of_nonneg_left hsmall (sq_nonneg r)
    nlinarith only [h]
  have hA' := mul_le_mul_of_nonneg_left hA hS
  have hB' := mul_le_mul_of_nonneg_left hB hS
  nlinarith only [hE, hA', hB', hY, hT]

/-- A solution of the weighted fibre eigen-equation that is close to one in the weighted mean
square is uniformly close to one once the twist energy is small. The threshold `K₁` depends on
the lattice, the floor `d` of the weight, its `L^{8/5}` bound `W` and the constant `P` only. -/
theorem quotient_near_one (L : Lattice) {d W : ℝ} (hd : 0 < d) (hW : 0 ≤ W) {P : ℝ}
    (hP : 0 ≤ P) :
    ∃ K₁ > (0:ℝ), ∀ {κ : Fin 3 → ℝ} {g : Cell → ℝ} {U : Cell → ℂ} {lam : ℝ} (hU : MemH1 U),
      MemLp U ∞ μcell → MemLp (fun x => g x^2) ∞ μcell → (∫ x, g x^2 ∂μcell) ≤ 1 →
      (∀ᵐ x ∂μcell, d ≤ g x^2) →
      eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W →
      0 ≤ lam → lam ≤ L.kin κ 0 → 2 * L.kin κ 0 ≤ K₁ →
      (∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
        (∑ i, ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hU i x) * covGrad L κ hη i x) ∂μcell) =
          (2 * (lam : ℂ)) * ∫ x, (g x : ℂ)^2 * (conj (U x) * η x) ∂μcell) →
      (∫ x, g x^2 * ‖U x - 1‖^2 ∂μcell) ≤ P * (2 * L.kin κ 0) →
      ∀ᵐ x ∂μcell, ‖U x - 1‖ ≤ 1/2 := by
  let S := W^(8/9:ℝ)*gradientSobolevConst L/d
  have hS : 0 ≤ S :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg hW _) (gradientSobolevConst_pos L).le) hd.le
  let θ : ℝ := 1/(12*S+1)
  have hθ : 0 < θ := by positivity
  let c₀ : ℝ := 2*S*(1+9*S)
  have hc₀ : 0 ≤ c₀ := by positivity
  let K₁ : ℝ := min 1 (min (θ^9/(16*P+1)) (1/(2*2048^2*(c₀+1))))
  have hK₁ : 0 < K₁ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨K₁, hK₁, ?_⟩
  intro κ g U lam hU hUB hgb hmass hfloor hweight hlam hlamK hKK hw hclose
  let Kk := 2 * L.kin κ 0
  have hKk0 : 0 ≤ Kk := by unfold Kk Lattice.kin; positivity
  have hKk1 : Kk ≤ 1 := hKK.trans (min_le_left _ _)
  have hKkθ : Kk ≤ θ^9/(16*P+1) := hKK.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKkG : Kk ≤ 1/(2*2048^2*(c₀+1)) :=
    hKK.trans ((min_le_right _ _).trans (min_le_right _ _))
  let u : Cell → ℂ := fun x => U x - 1
  have hu : MemH1 u := memH1_sub_const hU 1
  have hg : Integrable (fun x => g x^2) μcell :=
    memLp_one_iff_integrable.mp (hgb.mono_exponent le_top)
  let M : ℝ → ℝ := activeMass g u
  have hMn (a : ℝ) : 0 ≤ M a := Nearby.activeMass_nonneg g u a
  have hMa : Antitone M := Nearby.activeMass_antitone hg u
  have hM1 (a : ℝ) : M a ≤ 1 :=
    (setIntegral_le_integral hg (.of_forall fun _ => sq_nonneg _)).trans hmass
  have hsm (a : ℝ) : NullMeasurableSet {x | a ≤ ‖u x‖} μcell :=
    nullMeasurableSet_le aemeasurable_const hu.1.aestronglyMeasurable.norm.aemeasurable
  have hcheb : M (1/4) ≤ θ^9 := by
    have hui : Integrable (fun x => g x^2 * ‖u x‖^2) μcell :=
      (hu.1.integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hgb
    have h1 : M (1/4) ≤ 16 * ∫ x, g x^2 * ‖u x‖^2 ∂μcell := by
      calc M (1/4) = ∫ x in {x | 1/4 ≤ ‖u x‖}, g x^2 ∂μcell := rfl
        _ ≤ ∫ x in {x | 1/4 ≤ ‖u x‖}, 16 * (g x^2 * ‖u x‖^2) ∂μcell := by
            apply integral_mono_ae hg.integrableOn (hui.const_mul 16).integrableOn
            filter_upwards [ae_restrict_mem₀ (hsm (1/4))] with x hx
            change 1/4 ≤ ‖u x‖ at hx
            have h16 : 0 ≤ 16*‖u x‖^2 - 1 := by nlinarith
            nlinarith only [mul_nonneg (sq_nonneg (g x)) h16]
        _ ≤ ∫ x, 16 * (g x^2 * ‖u x‖^2) ∂μcell :=
            setIntegral_le_integral (hui.const_mul 16) (.of_forall fun x => by positivity)
        _ = _ := integral_const_mul _ _
    have h2 : Kk * (16*P+1) ≤ θ^9 := (le_div_iff₀ (by positivity)).mp hKkθ
    have h3 : (∫ x, g x^2 * ‖u x‖^2 ∂μcell) ≤ P * Kk := hclose
    nlinarith only [h1, h2, h3, hKk0]
  have hstep : ∀ a b : ℝ, 1/4 ≤ a → a < b → b ≤ 1/4 + 1/4 →
      (b-a)^2 * (M b)^(8/9:ℝ) ≤ (Real.sqrt (c₀*Kk))^2 * M a := by
    intro a b ha hab hb
    have ha0 : 0 ≤ a := by linarith
    have hz : MemH1 (fun x => (levelExcess u a x : ℂ)) := height_memH1 ha0 hu
    have hz0 (x : Cell) : 0 ≤ levelExcess u a x := le_max_right _ _
    have hsob := weighted_sobolev_of_integrable L hd hW hfloor hweight hz
      (weighted_gradientEnergy_integrable L hz hgb)
    have hi94 := (weighted_sobolev L hd hW hfloor hweight hz).1
    have hT1 := eigen_truncation_energy L κ hU hUB hgb hlam ha0 hw hz
    let J := ∫ x, g x^2 * |levelExcess u a x|^(9/4:ℝ) ∂μcell
    have hJ0 : 0 ≤ J :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    let r := J^(4/9:ℝ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hJ0 _
    have hr2 : r^2 = J^(8/9:ℝ) := by
      change (J^(4/9:ℝ))^2 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
      norm_num
    have hzm : AEStronglyMeasurable (levelExcess u a) μcell := by
      have h := Complex.continuous_re.comp_aestronglyMeasurable hz.1.aestronglyMeasurable
      simpa [Function.comp_def] using h
    have hsupp (x : Cell) (hx : x ∉ {x | a ≤ ‖u x‖}) : levelExcess u a x = 0 :=
      max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hx)))
    have hpow2 (x : Cell) : (levelExcess u a x^2)^(9/8:ℝ) = |levelExcess u a x|^(9/4:ℝ) := by
      rw [abs_of_nonneg (hz0 x), ← Real.rpow_natCast, ← Real.rpow_mul (hz0 x)]
      norm_num
    have hpow1 (x : Cell) : (levelExcess u a x)^(9/4:ℝ) = |levelExcess u a x|^(9/4:ℝ) := by
      rw [abs_of_nonneg (hz0 x)]
    have hI2 : (∫ x, g x^2 * (levelExcess u a x)^2 ∂μcell) ≤ r^2 * (M a)^(1/9:ℝ) := by
      have h := weighted_holder (w := fun x => g x^2) (F := fun x => levelExcess u a x^2)
        (p := 9/8) (q := 9) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
        (fun x => sq_nonneg _) (fun x => sq_nonneg _) (hzm.pow 2) hg (hsm a)
        (fun x hx => by simp only [hsupp x hx]; norm_num)
        (by simpa only [hpow2] using hi94)
      simp only [hpow2] at h
      rw [show (1/(9/8:ℝ)) = 8/9 by norm_num] at h
      rw [hr2]
      exact h
    have hI1 : (∫ x, g x^2 * levelExcess u a x ∂μcell) ≤ r * (M a)^(5/9:ℝ) := by
      have h := weighted_holder (w := fun x => g x^2) (F := levelExcess u a)
        (p := 9/4) (q := 9/5) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
        (fun x => sq_nonneg _) hz0 hzm hg (hsm a) hsupp
        (by simpa only [hpow1] using hi94)
      simp only [hpow1] at h
      rw [show (1/(9/4:ℝ)) = 4/9 by norm_num, show (1/(9/5:ℝ)) = 5/9 by norm_num] at h
      exact h
    have hMθ : M a ≤ θ^9 := (hMa ha).trans hcheb
    have ht : (M a)^(1/9:ℝ) ≤ θ := by
      have h := Real.rpow_le_rpow (hMn a) hMθ (by norm_num : (0:ℝ) ≤ 1/9)
      rwa [← Real.rpow_natCast θ 9, ← Real.rpow_mul hθ.le,
        show ((9:ℕ):ℝ) * (1/9) = 1 by norm_num, Real.rpow_one] at h
    have hsmall : 3*S*(M a)^(1/9:ℝ) ≤ 1/4 := by
      have hθS : θ*(12*S+1) = 1 := by
        change 1/(12*S+1)*(12*S+1) = 1
        field_simp
      have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*S)
      nlinarith only [h, hθS, hθ]
    have hym : ((M a)^(5/9:ℝ))^2 ≤ M a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hMn a)]
      have h := Real.rpow_le_rpow_of_exponent_ge' (hMn a) (hM1 a) (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (1:ℝ) ≤ 5/9*((2:ℕ):ℝ))
      rwa [Real.rpow_one] at h
    have hE : r^2 ≤ S * (Kk*M a + (4*lam+1)*(∫ x, g x^2 * (levelExcess u a x)^2 ∂μcell)
        + 4*lam*(a+1)*(∫ x, g x^2 * levelExcess u a x ∂μcell)) := by
      rw [hr2]
      exact hsob.trans (mul_le_mul_of_nonneg_left hT1 hS)
    have hfin := level_absorb hr0 (Real.rpow_nonneg (hMn a) _)
      (Real.rpow_nonneg (hMn a) _) hym hS hKk0 hKk1 hlam (by linarith only [hlamK] : 2*lam ≤ Kk)
      ha0 (by linarith only [hab, hb]) hE hI2 hI1 hsmall
    rw [Real.sq_sqrt (mul_nonneg hc₀ hKk0)]
    refine (activeMass_le_truncation hg hu.1.aestronglyMeasurable hab hi94).trans ?_
    change J^(8/9:ℝ) ≤ c₀*Kk*M a
    rw [← hr2]
    exact hfin
  have hG : 512 * Real.sqrt (c₀*Kk) < 1/4 := by
    have h1 : Kk * (2*2048^2*(c₀+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hKkG
    have h2 : c₀*Kk < (1/2048)^2 := by nlinarith only [h1, hKk0, hc₀]
    have h3 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/2048)).mpr h2
    linarith only [h3]
  have hzero := zero_mass_on_level_interval hMa hMn (hM1 (1/4)) (Real.sqrt_nonneg _) hG hstep
  have hhalf : activeMass g u (1/2) = 0 := by
    rw [show (1/2:ℝ) = 1/4 + 1/4 by norm_num]
    exact hzero
  let s := {x | 1/2 ≤ ‖u x‖}
  have hh : μcell.real s * d ≤ activeMass g u (1/2) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae (integrable_const _) hg.integrableOn (ae_restrict_of_ae hfloor)
  have hnull : μcell s = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μcell _)).mp
    nlinarith [measureReal_nonneg (μ := μcell) (s := s)]
  have hno : ∀ᵐ x ∂μcell, x ∉ s := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  exact hno.mono fun x hx => le_of_lt (lt_of_not_ge hx)

private theorem coeff_const' (z : ℂ) (n : Fin 3 → ℤ) :
    coeff (fun _ => z) n = if n = 0 then z else 0 := by
  have he : (fun _ : Cell => z) = z • (fun x => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) x) := by
    funext x
    simp [UnitAddTorus.mFourier_zero]
  rw [he, coeff_smul (memH1_mFourier 0).1, coeff_mFourier]
  split_ifs <;> simp

/-- Weighted Poincaré bound for a solution of the weighted fibre eigen-equation with small
excitation energy: its weighted mean-square distance to its spatial mean is of the order of
the twist energy. The constant depends on the lattice, the floor `d` of the weight and its
`L^{8/5}` bound `W` only. -/
theorem weighted_mean_deviation (L : Lattice) {d W : ℝ} (hd : 0 < d) (hW : 0 ≤ W) :
    ∃ P ≥ (0:ℝ), ∀ {κ : Fin 3 → ℝ} {g : Cell → ℝ} {χ : Cell → ℂ} {lam : ℝ} (hχ : MemH1 χ),
      MemLp χ ∞ μcell → MemLp (fun x => g x^2) ∞ μcell → (∫ x, g x^2 ∂μcell) ≤ 1 →
      (∫ x, g x^2 * ‖χ x‖^2 ∂μcell) ≤ 1 → (∀ᵐ x ∂μcell, d ≤ g x^2) →
      eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W →
      0 ≤ lam → lam ≤ L.kin κ 0 →
      (∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
        (∑ i, ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hχ i x) * covGrad L κ hη i x) ∂μcell) =
          (2 * (lam : ℂ)) * ∫ x, (g x : ℂ)^2 * (conj (χ x) * η x) ∂μcell) →
      (∫ x, g x^2 * ‖χ x - coeff χ 0‖^2 ∂μcell) ≤ P * (2 * L.kin κ 0) := by
  obtain ⟨C, hC, hmom⟩ := mean_zero_weighted_moment L hW
  refine ⟨2*C/d, by positivity, ?_⟩
  intro κ g χ lam hχ hχB hgb hmass hχmass hfloor hweight hlam hlamK hw
  let Kk := 2 * L.kin κ 0
  have hKk : Kk = ∑ i, (L.momentum κ 0 i)^2 := by unfold Kk Lattice.kin; ring
  have hg : Integrable (fun x => g x^2) μcell :=
    memLp_one_iff_integrable.mp (hgb.mono_exponent le_top)
  have hGi (i : Fin 3) : Integrable (fun x => g x^2 * ‖covGrad L κ hχ i x‖^2) μcell :=
    ((Lp.memLp (covGrad L κ hχ i)).integrable_norm_pow (p := 2) (by decide)).mul_of_top_right
      hgb
  have hG0 (i : Fin 3) : Integrable (fun x => ‖covGrad L 0 hχ i x‖^2) μcell :=
    (Lp.memLp (covGrad L 0 hχ i)).integrable_norm_pow (p := 2) (by decide)
  have hχi : Integrable (fun x => g x^2 * ‖χ x‖^2) μcell :=
    (hχ.1.integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hgb
  have hX0 : 0 ≤ ∫ x, g x^2 * ‖χ x‖^2 ∂μcell :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- the energy identity: the equation tested with the solution itself
  have hen : (∑ i, ∫ x, g x^2 * ‖covGrad L κ hχ i x‖^2 ∂μcell) =
      2*lam * ∫ x, g x^2 * ‖χ x‖^2 ∂μcell := by
    have h := congrArg Complex.re (hw χ hχ hχB)
    rw [Complex.re_sum, show (2 * (lam:ℂ)) = ((2*lam : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul] at h
    simp_rw [← weighted_inner_re hgb (Lp.memLp _) (Lp.memLp _)] at h
    rw [← weighted_inner_re hgb hχ.1 hχ.1] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  -- removing the twist from the gradient
  have hsplit (i : Fin 3) : d * (∫ x, ‖covGrad L 0 hχ i x‖^2 ∂μcell) ≤
      2 * (∫ x, g x^2 * ‖covGrad L κ hχ i x‖^2 ∂μcell)
        + 2 * (L.momentum κ 0 i)^2 * ∫ x, g x^2 * ‖χ x‖^2 ∂μcell := by
    have hsum : (covGrad L κ hχ i : Cell → ℂ) =ᵐ[μcell] fun x =>
        covGrad L 0 hχ i x + (Complex.I * (L.momentum κ 0 i : ℂ)) * χ x := by
      rw [covGrad_eq_zero_add L κ hχ i]
      filter_upwards [Lp.coeFn_add (covGrad L 0 hχ i)
          ((Complex.I * (L.momentum κ 0 i : ℂ)) • hχ.1.toLp χ),
        Lp.coeFn_smul (Complex.I * (L.momentum κ 0 i : ℂ)) (hχ.1.toLp χ),
        hχ.1.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    have hpt : ∀ᵐ x ∂μcell, d * ‖covGrad L 0 hχ i x‖^2 ≤
        2 * (g x^2 * ‖covGrad L κ hχ i x‖^2)
          + 2 * (L.momentum κ 0 i)^2 * (g x^2 * ‖χ x‖^2) := by
      filter_upwards [hsum, hfloor] with x hx hfl
      have hD0 : covGrad L 0 hχ i x =
          covGrad L κ hχ i x - (Complex.I * (L.momentum κ 0 i : ℂ)) * χ x := by
        rw [hx]; ring
      have hn : ‖covGrad L 0 hχ i x‖ ≤
          ‖covGrad L κ hχ i x‖ + |L.momentum κ 0 i| * ‖χ x‖ := by
        rw [hD0]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsq : ‖covGrad L 0 hχ i x‖^2 ≤
          2*‖covGrad L κ hχ i x‖^2 + 2*(L.momentum κ 0 i)^2*‖χ x‖^2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith only [h, sq_nonneg (‖covGrad L κ hχ i x‖ - |L.momentum κ 0 i| * ‖χ x‖),
          sq_abs (L.momentum κ 0 i)]
      calc d * ‖covGrad L 0 hχ i x‖^2 ≤ g x^2 * ‖covGrad L 0 hχ i x‖^2 :=
            mul_le_mul_of_nonneg_right hfl (sq_nonneg _)
        _ ≤ g x^2 * (2*‖covGrad L κ hχ i x‖^2 + 2*(L.momentum κ 0 i)^2*‖χ x‖^2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = _ := by ring
    have h1 : (∫ x, d * ‖covGrad L 0 hχ i x‖^2 ∂μcell) ≤
        ∫ x, 2 * (g x^2 * ‖covGrad L κ hχ i x‖^2)
          + 2 * (L.momentum κ 0 i)^2 * (g x^2 * ‖χ x‖^2) ∂μcell :=
      integral_mono_ae ((hG0 i).const_mul d) (((hGi i).const_mul 2).add (hχi.const_mul _)) hpt
    rwa [integral_add ((hGi i).const_mul 2) (hχi.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul] at h1
  have hsumD : d * (∑ i, ∫ x, ‖covGrad L 0 hχ i x‖^2 ∂μcell) ≤ 4 * Kk := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsplit i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hKk, hen] at h
    have hlam' : 2*lam ≤ Kk := by linarith only [hlamK]
    nlinarith only [h, hχmass, hX0, hlam, hlam', mul_nonneg hlam hX0,
      mul_le_mul_of_nonneg_left hχmass hlam,
      mul_le_mul_of_nonneg_left hχmass (by linarith only [hlam, hlam'] : 0 ≤ Kk)]
  -- the mean-free part
  let c := coeff χ 0
  let w : Cell → ℂ := fun x => χ x - c
  have hwH : MemH1 w := memH1_sub_const hχ c
  have hcw (n : Fin 3 → ℤ) : coeff w n = coeff χ n + (if n = 0 then -c else 0) := by
    rw [show w = χ + (fun _ => (-c : ℂ)) by funext x; simp [w, sub_eq_add_neg],
      coeff_add hχ.1 (memLp_const (-c)), coeff_const']
  have hw0 : coeff w 0 = 0 := by rw [hcw]; simp [c]
  have hkin : kinForm L 0 w w = kinForm L 0 χ χ := by
    unfold kinForm
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      rw [show L.kin 0 0 = 0 by simp [Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]]
      simp
    · rw [hcw, ite_eq_right hn, add_zero]
  have hkre : (kinForm L 0 χ χ).re = (1/2) * ∑ i, ∫ x, ‖covGrad L 0 hχ i x‖^2 ∂μcell := by
    rw [kinForm_eq_covGrad L 0 hχ hχ, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [Uniqueness.inner2_self_re (Lp.memLp _)]
  obtain ⟨hint, hmoment⟩ := hmom hweight hwH hw0
  have hpow (x : Cell) : (‖w x‖^2)^(9/8:ℝ) = ‖w x‖^(9/4:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hholder := weighted_holder (w := fun x => g x^2) (F := fun x => ‖w x‖^2)
    (p := 9/8) (q := 9) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun x => sq_nonneg _) (fun x => sq_nonneg _) (hwH.1.aestronglyMeasurable.norm.pow 2) hg
    nullMeasurableSet_univ (fun x hx => absurd (mem_univ x) hx)
    (by simpa only [hpow] using hint)
  simp only [hpow] at hholder
  rw [show (1/(9/8:ℝ)) = 8/9 by norm_num, setIntegral_univ] at hholder
  have hN0 : 0 ≤ (∫ x, g x^2 * ‖w x‖^(9/4:ℝ) ∂μcell)^(8/9:ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hone : (∫ x, g x^2 ∂μcell)^(1/9:ℝ) ≤ 1 :=
    Real.rpow_le_one (integral_nonneg fun _ => sq_nonneg _) hmass (by norm_num)
  have hD : (∑ i, ∫ x, ‖covGrad L 0 hχ i x‖^2 ∂μcell) ≤ 4*Kk/d :=
    (le_div_iff₀' hd).mpr hsumD
  calc (∫ x, g x^2 * ‖χ x - coeff χ 0‖^2 ∂μcell)
      ≤ (∫ x, g x^2 * ‖w x‖^(9/4:ℝ) ∂μcell)^(8/9:ℝ) * (∫ x, g x^2 ∂μcell)^(1/9:ℝ) := hholder
    _ ≤ (∫ x, g x^2 * ‖w x‖^(9/4:ℝ) ∂μcell)^(8/9:ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hone hN0
    _ ≤ C * ((1/2) * (4*Kk/d)) := by
        rw [mul_one]
        refine hmoment.trans (mul_le_mul_of_nonneg_left ?_ hC)
        rw [hkin, hkre]
        exact mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = 2*C/d * (2 * L.kin κ 0) := by
        change C * ((1/2) * (4*Kk/d)) = 2*C/d*Kk
        ring

end ThermalCrystals.Ground
