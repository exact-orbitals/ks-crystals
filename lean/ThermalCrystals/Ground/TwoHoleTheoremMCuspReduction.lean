import ThermalCrystals.Ground.TwoHoleTheoremMOffAxis

/-! # Theorem M: weak conjugation on the same lifted kinetic jet -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- A pure Cartesian derivative of a real first-tag test. -/
def twoHoleTheoremM_part {n : ℕ} (i : Fin n) (ψ : Euc n → ℝ) (X : Euc n) : ℝ :=
  fderiv ℝ ψ X (EuclideanSpace.single i 1)

theorem twoHoleTheoremM_part_smooth {n : ℕ} (i : Fin n) {ψ : Euc n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (twoHoleTheoremM_part i ψ) :=
  (hψ.fderiv_right (by simp)).clm_apply contDiff_const

theorem twoHoleTheoremM_part_support {n : ℕ} (i : Fin n) (ψ : Euc n → ℝ) :
    tsupport (twoHoleTheoremM_part i ψ) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ _

theorem twoHoleTheoremM_part_mul {n : ℕ} (i : Fin n) {f g : Euc n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (X : Euc n) :
    twoHoleTheoremM_part i (f * g) X =
      g X * twoHoleTheoremM_part i f X + f X * twoHoleTheoremM_part i g X := by
  unfold twoHoleTheoremM_part
  rw [fderiv_mul (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  simp [smul_eq_mul, add_comm]

/-- The Euclidean test Laplacian in the first-tag variable. -/
def twoHoleTheoremM_delta {n : ℕ} (ψ : Euc n → ℝ) (X : Euc n) : ℝ :=
  ∑ i, twoHoleTheoremM_part i (twoHoleTheoremM_part i ψ) X

theorem twoHoleTheoremM_part_add {n : ℕ} (i : Fin n) {f g : Euc n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (X : Euc n) :
    twoHoleTheoremM_part i (f + g) X =
      twoHoleTheoremM_part i f X + twoHoleTheoremM_part i g X := by
  unfold twoHoleTheoremM_part
  rw [fderiv_add (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  rfl

/-- The pure Cartesian trace of an ordinary product of smooth tests. -/
theorem twoHoleTheoremM_delta_mul {n : ℕ} {f g : Euc n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (X : Euc n) :
    twoHoleTheoremM_delta (f * g) X =
      f X * twoHoleTheoremM_delta g X + g X * twoHoleTheoremM_delta f X +
        2 * ∑ i, twoHoleTheoremM_part i f X * twoHoleTheoremM_part i g X := by
  have hi (i : Fin n) : twoHoleTheoremM_part i (twoHoleTheoremM_part i (f * g)) X =
      f X * twoHoleTheoremM_part i (twoHoleTheoremM_part i g) X +
      g X * twoHoleTheoremM_part i (twoHoleTheoremM_part i f) X +
      2 * (twoHoleTheoremM_part i f X * twoHoleTheoremM_part i g X) := by
    have ep : twoHoleTheoremM_part i (f * g) =
        g * twoHoleTheoremM_part i f + f * twoHoleTheoremM_part i g :=
      funext (twoHoleTheoremM_part_mul i hf hg)
    have hd := twoHoleTheoremM_part_smooth i hf
    have he := twoHoleTheoremM_part_smooth i hg
    have ha := twoHoleTheoremM_part_add i
      (f := g * twoHoleTheoremM_part i f) (g := f * twoHoleTheoremM_part i g)
      (hg.mul hd) (hf.mul he) X
    rw [ep, ha,
      twoHoleTheoremM_part_mul i hg hd, twoHoleTheoremM_part_mul i hf he]
    ring
  simp only [twoHoleTheoremM_delta, hi, Finset.sum_add_distrib, Finset.mul_sum]

theorem twoHoleTheoremM_delta_zero_off {n : ℕ} (ψ : Euc n → ℝ) {X : Euc n}
    (hx : X ∉ tsupport ψ) : twoHoleTheoremM_delta ψ X = 0 := by
  unfold twoHoleTheoremM_delta
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun h =>
    hx (twoHoleTheoremM_part_support i ψ (twoHoleTheoremM_part_support i _ h)))

/-- A smooth positive gauge and its inverse on the compact test support.
The coefficient of the Laplacian uses `κ(2d+2)=2Z`. Keeping the inverse
model explicit makes the following computation act on gauged kinetic rows
directly, without choosing any auxiliary bare kinetic jet. -/
structure TwoHoleTheoremMGaugeModel (d : ℕ) (κ Z : ℝ) (ψ : PartialWaveSpace d → ℝ) where
  forward : PartialWaveSpace d → ℝ
  inverse : PartialWaveSpace d → ℝ
  smooth_forward : ContDiff ℝ ∞ forward
  smooth_inverse : ContDiff ℝ ∞ inverse
  forward_read : ∀ X ∈ tsupport ψ, forward X = Real.exp (κ * ‖X‖)
  inverse_read : ∀ X ∈ tsupport ψ, inverse X = Real.exp (-κ * ‖X‖)
  forward_part : ∀ X ∈ tsupport ψ, ∀ i,
    twoHoleTheoremM_part i forward X = (κ * unitRadialDrift d X i) * forward X
  inverse_part : ∀ X ∈ tsupport ψ, ∀ i,
    twoHoleTheoremM_part i inverse X = (-κ * unitRadialDrift d X i) * inverse X
  forward_delta : ∀ X ∈ tsupport ψ,
    twoHoleTheoremM_delta forward X = (κ ^ 2 + 2 * Z / ‖X‖) * forward X

namespace TwoHoleTheoremMGaugeModel

variable {d : ℕ} {κ Z : ℝ} {ψ : PartialWaveSpace d → ℝ}

def drift (M : TwoHoleTheoremMGaugeModel d κ Z ψ) (i : Fin (2 * d + 3)) :
    PartialWaveSpace d → ℝ := M.inverse * twoHoleTheoremM_part i M.forward

theorem smooth_drift (M : TwoHoleTheoremMGaugeModel d κ Z ψ) (i : Fin (2 * d + 3)) :
    ContDiff ℝ ∞ (M.drift i) :=
  M.smooth_inverse.mul (twoHoleTheoremM_part_smooth i M.smooth_forward)

theorem cancel (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    {X : PartialWaveSpace d} (hx : X ∈ tsupport ψ) : M.inverse X * M.forward X = 1 := by
  rw [M.inverse_read _ hx, M.forward_read _ hx, ← Real.exp_add]
  simp

theorem drift_read (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    {X : PartialWaveSpace d} (hx : X ∈ tsupport ψ) (i : Fin (2 * d + 3)) :
    M.drift i X = κ * unitRadialDrift d X i := by
  simp only [drift, Pi.mul_apply, M.forward_part _ hx]
  linear_combination (κ * unitRadialDrift d X i) * M.cancel hx

/-- With the Coulomb coefficient included, differentiation of the inverse
gauge on the full tensor test leaves the exact first drift and divergence.
The terms on both sides vanish off the original test support. -/
theorem kinetic_coefficient (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    (hψ : ContDiff ℝ ∞ ψ) (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    (X : PartialWaveSpace d) :
    Real.exp (-κ * ‖X‖) *
        (-(1 / 2 : ℝ) * twoHoleTheoremM_delta (M.forward * ψ) X -
          (Z / ‖X‖) * (M.forward * ψ) X) =
      -(1 / 2 : ℝ) * twoHoleTheoremM_delta ψ X -
        (∑ i, M.drift i X * twoHoleTheoremM_part i ψ X) -
        (κ ^ 2 / 2 + ∑ i, twoHoleTheoremM_part i (M.drift i) X) * ψ X := by
  by_cases hx : X ∈ tsupport ψ
  · have h0 : X ≠ 0 := fun h => away (h ▸ hx)
    have sumSq : (∑ i : Fin (2 * d + 3), (unitRadialDrift d X i) ^ 2) = 1 := by
      simp only [unitRadialDrift, PiLp.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))]
    have ds (i : Fin (2 * d + 3)) : twoHoleTheoremM_part i (M.drift i) X =
        M.inverse X * twoHoleTheoremM_part i (twoHoleTheoremM_part i M.forward) X -
          κ ^ 2 * (unitRadialDrift d X i) ^ 2 := by
      rw [drift, twoHoleTheoremM_part_mul i M.smooth_inverse
        (twoHoleTheoremM_part_smooth i M.smooth_forward)]
      rw [show (twoHoleTheoremM_part i M.forward X * twoHoleTheoremM_part i M.inverse X) =
          -(κ ^ 2 * (unitRadialDrift d X i) ^ 2) by
        rw [M.forward_part _ hx, M.inverse_part _ hx]
        linear_combination
          -(κ * unitRadialDrift d X i) ^ 2 * M.cancel hx]
      ring
    have div : (∑ i, twoHoleTheoremM_part i (M.drift i) X) = 2 * Z / ‖X‖ := by
      simp only [ds, Finset.sum_sub_distrib, ← Finset.mul_sum, sumSq, mul_one]
      change M.inverse X * twoHoleTheoremM_delta M.forward X - κ ^ 2 = _
      rw [M.forward_delta _ hx]
      linear_combination (κ ^ 2 + 2 * Z / ‖X‖) * M.cancel hx
    have ts : Real.exp (-κ * ‖X‖) = M.inverse X := (M.inverse_read _ hx).symm
    rw [ts, twoHoleTheoremM_delta_mul M.smooth_forward hψ, M.forward_delta _ hx, div]
    simp only [Pi.mul_apply, M.drift_read hx, M.forward_part _ hx]
    have es : (∑ i, (κ * unitRadialDrift d X i * M.forward X) * twoHoleTheoremM_part i ψ X) =
        M.forward X * ∑ i, (κ * unitRadialDrift d X i) * twoHoleTheoremM_part i ψ X := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [es]
    linear_combination
      (-(1 / 2 : ℝ) * twoHoleTheoremM_delta ψ X -
        (∑ i, κ * unitRadialDrift d X i * twoHoleTheoremM_part i ψ X) -
        (κ ^ 2 / 2 + 2 * Z / ‖X‖) * ψ X) * M.cancel hx
  · have hx' : X ∉ tsupport (M.forward * ψ) := fun h => hx (tsupport_mul_subset_right h)
    have hpart (i : Fin (2 * d + 3)) : twoHoleTheoremM_part i ψ X = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (twoHoleTheoremM_part_support i ψ h))
    simp [twoHoleTheoremM_delta_zero_off ψ hx, twoHoleTheoremM_delta_zero_off _ hx',
      image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx', hpart]

end TwoHoleTheoremMGaugeModel

private theorem axis_sum {n : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (i : Fin n) (v : Fin n → H) :
    (∑ j, (EuclideanSpace.single i (1 : ℝ) : Euc n) j • v j) = v i := by
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']

/-- The derivative of the coefficient is retained when moving a smooth
first-cusp drift through a weak test. This is on the actual weak jet and
does not require weak derivatives of an independently chosen bare mode. -/
theorem twoHoleTheoremM_cusp_drift_test {n : ℕ}
    {u : Euc n → ℂ} {du : Fin n → Euc n → ℂ}
    (hu : MemLp u 2 volume)
    (hw : HasHilbertWeakGradientN u du)
    (i : Fin n) (c ψ : Euc n → ℝ) (hc : ContDiff ℝ ∞ c)
    (hs : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ X, (c X * twoHoleTheoremM_part i ψ X) • u X) =
      -(∫ X, (ψ X * c X) • du i X) -
        ∫ X, (ψ X * twoHoleTheoremM_part i c X) • u X := by
  let part := twoHoleTheoremM_part i
  have h1 : Integrable (fun X => (ψ X * part c X) • u X) :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hs.continuous.mul (twoHoleTheoremM_part_smooth i hc).continuous) hsupp.mul_right
  have h2 : Integrable (fun X => (c X * part ψ X) • u X) :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hc.continuous.mul (twoHoleTheoremM_part_smooth i hs).continuous)
      (hsupp.fderiv_apply ℝ _).mul_left
  have h := hw (c * ψ) (hc.mul hs) hsupp.mul_left (EuclideanSpace.single i 1)
  change (∫ X, part (c * ψ) X • u X) = -(∫ X, (c * ψ) X •
    ∑ j, (EuclideanSpace.single i (1 : ℝ) : Euc n) j • du j X) at h
  simp only [part, twoHoleTheoremM_part_mul i hc hs, add_smul, axis_sum, Pi.mul_apply,
    mul_comm (c _) (ψ _), integral_add h1 h2] at h
  linear_combination (norm := abel) h

private theorem compact_test_integrable {d : ℕ} {u : PartialWaveSpace d → ℂ}
    (hu : MemLp u 2 volume) {a : PartialWaveSpace d → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) : Integrable (fun X => a X • u X) :=
  (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport ha hc

/-- Conjugate the first-tag piece of the bare tensor test directly on
the gauged weak kinetic jet. The divergence in the transformed tests
cancels the divergence obtained by moving the drift to the field. The
only zeroth-order remainder is the physical `−κ²/2`. -/
theorem twoHoleTheoremM_cusp_reduced_test {d : ℕ} {κ Z : ℝ}
    {ψ : PartialWaveSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    {u rhs : PartialWaveSpace d → ℂ}
    {du ddu : Fin (2 * d + 3) → PartialWaveSpace d → ℂ}
    (hu : MemLp u 2 volume)
    (hw : HasHilbertWeakGradientN u du)
    (hdd : ∀ i, (∫ X, twoHoleTheoremM_part i (twoHoleTheoremM_part i ψ) X • u X) =
      ∫ X, ψ X • ddu i X)
    (hbare : (∫ X, (Real.exp (-κ * ‖X‖) *
        (-(1 / 2 : ℝ) * twoHoleTheoremM_delta (M.forward * ψ) X -
          (Z / ‖X‖) * (M.forward * ψ) X)) • u X) = ∫ X, ψ X • rhs X) :
    (-(1 / 2 : ℝ)) • (∑ i, ∫ X, ψ X • ddu i X) +
      (∑ i, ∫ X, (ψ X * (κ * unitRadialDrift d X i)) • du i X) -
      (κ ^ 2 / 2) • (∫ X, ψ X • u X) = ∫ X, ψ X • rhs X := by
  let D := twoHoleTheoremM_delta ψ
  let P := fun X => ∑ i, M.drift i X * twoHoleTheoremM_part i ψ X
  let V := fun X => ∑ i, twoHoleTheoremM_part i (M.drift i) X
  let ci := fun (i : Fin (2 * d + 3)) X => (M.drift i X * twoHoleTheoremM_part i ψ X) • u X
  let di := fun (i : Fin (2 * d + 3)) X => (ψ X * twoHoleTheoremM_part i (M.drift i) X) • u X
  let gi := fun (i : Fin (2 * d + 3)) X => (ψ X * M.drift i X) • du i X
  have ic i : Integrable (ci i) := compact_test_integrable hu
    ((M.smooth_drift i).continuous.mul (twoHoleTheoremM_part_smooth i hψ).continuous)
    (hcψ.fderiv_apply ℝ _).mul_left
  have iv i : Integrable (di i) := compact_test_integrable hu
    (hψ.continuous.mul (twoHoleTheoremM_part_smooth i (M.smooth_drift i)).continuous)
    hcψ.mul_right
  have il i : Integrable (fun X => twoHoleTheoremM_part i (twoHoleTheoremM_part i ψ) X • u X) :=
    compact_test_integrable hu
      (twoHoleTheoremM_part_smooth i (twoHoleTheoremM_part_smooth i hψ)).continuous
      ((hcψ.fderiv_apply ℝ _).fderiv_apply ℝ _)
  have hm : Integrable (fun X => ψ X • u X) := compact_test_integrable hu hψ.continuous hcψ
  have eD : (∫ X, D X • u X) = ∑ i, ∫ X, ψ X • ddu i X := by
    simp only [D, twoHoleTheoremM_delta, Finset.sum_smul]
    rw [integral_finsetSum _ (fun i _ => il i)]
    exact Finset.sum_congr rfl fun i _ => hdd i
  have iD : Integrable (fun X => D X • u X) := by
    simpa only [D, twoHoleTheoremM_delta, Finset.sum_smul] using
      integrable_finsetSum Finset.univ (fun i _ => il i)
  have iP : Integrable (fun X => P X • u X) := by
    simpa only [P, Finset.sum_smul, ci] using integrable_finsetSum Finset.univ (fun i _ => ic i)
  have iV : Integrable (fun X => (ψ X * V X) • u X) := by
    simpa only [V, Finset.mul_sum, Finset.sum_smul, di] using
      integrable_finsetSum Finset.univ (fun i _ => iv i)
  have eP : (∫ X, P X • u X) = -(∑ i, ∫ X, gi i X) - ∫ X, (ψ X * V X) • u X := by
    have ei (i : Fin (2 * d + 3)) : (∫ X, ci i X) = -(∫ X, gi i X) - ∫ X, di i X :=
      twoHoleTheoremM_cusp_drift_test hu hw i _ ψ (M.smooth_drift i) hψ hcψ
    simp only [P, V, Finset.mul_sum, Finset.sum_smul]
    change (∫ X, ∑ i, ci i X) = -(∑ i, ∫ X, gi i X) - ∫ X, ∑ i, di i X
    rw [integral_finsetSum _ (fun i _ => ic i), integral_finsetSum _ (fun i _ => iv i)]
    simp only [ei, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have eg (i : Fin (2 * d + 3)) : (∫ X, gi i X) =
      ∫ X, (ψ X * (κ * unitRadialDrift d X i)) • du i X := by
    apply integral_congr_ae
    filter_upwards with X
    by_cases hx : X ∈ tsupport ψ
    · simp only [gi, M.drift_read hx]
    · simp only [gi, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_smul]
  have eq : (∫ X, (-(1 / 2 : ℝ) * D X - P X -
      (κ ^ 2 / 2 + V X) * ψ X) • u X) = ∫ X, ψ X • rhs X := by
    simpa only [M.kinetic_coefficient hψ away, D, P, V] using hbare
  have i₁ := iD.smul (-(1 / 2 : ℝ))
  have i₂ := hm.smul (κ ^ 2 / 2)
  change Integrable (fun X => (-(1 / 2 : ℝ)) • (D X • u X)) at i₁
  change Integrable (fun X => (κ ^ 2 / 2) • (ψ X • u X)) at i₂
  simp only [add_mul, sub_smul, add_smul,
    show ∀ X, V X * ψ X = ψ X * V X from fun X => mul_comm _ _,
    ← smul_smul (-(1 / 2 : ℝ)), ← smul_smul (κ ^ 2 / 2)] at eq
  have esub := integral_sub (i₁.sub iP) (i₂.add iV)
  simp only [Pi.sub_apply, Pi.add_apply] at esub
  rw [esub, integral_sub i₁ iP, integral_add i₂ iV, integral_smul, integral_smul, eD, eP] at eq
  simp only [eg] at eq
  linear_combination (norm := abel) eq

end ThermalCrystals.Ground
