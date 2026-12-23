module

public import ThermalCrystals.Ground.CuspGauge
public import ThermalCrystals.Ground.AxisBootstrapHarmonic
public import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-! # Products in weak Poisson equations

Two product rules for the equation `-½ Δ u = h` in the sense of distributions.

* `BallPoisson.smul`: on `ℝⁿ`, a smooth real factor times a continuous solution with a weak
  gradient.
* `BallPoisson.product`: on the chart `(X, y)`, a factor `f(X)` that satisfies Green's identity
  times a continuous solution in `y`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting Transport CuspGauge

variable {n : ℕ}

/-- `-½ Δ u = h` in the sense of distributions on the ball of radius `ρ` about the origin. -/
def BallPoisson (ρ : ℝ) (u h : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball 0 ρ →
      ∫ y, coordinateLaplacian φ y • u y = (-2 : ℝ) • ∫ y, φ y • h y

/-- The coordinate Laplacian as iterated directional derivatives. -/
theorem coordinateLaplacian_eq_sum {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin n)) : coordinateLaplacian φ x =
      ∑ i, fderiv ℝ (fun w => fderiv ℝ φ w (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  have h := coordinateLaplacian_slice (ContinuousLinearMap.id ℝ _) 0 hφ x
  simp only [ContinuousLinearMap.id_apply, add_zero] at h
  exact h

theorem coordinateLaplacian_continuous {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (coordinateLaplacian φ) := by
  rw [show coordinateLaplacian φ = _ from funext (coordinateLaplacian_eq_sum hφ)]
  exact continuous_finsetSum _ fun i _ => (contDiff_dir (contDiff_dir hφ _) _).continuous

/-- The Laplacian of a smooth function vanishes off the closed support of the function. -/
theorem coordinateLaplacian_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) : coordinateLaplacian φ x = 0 := by
  rw [coordinateLaplacian_eq_sum hφ]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  exact hx (tsupport_fderiv_apply_subset ℝ _ (tsupport_fderiv_apply_subset ℝ _
    (subset_tsupport _ hne)))

theorem coordinateLaplacian_compact {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasCompactSupport (coordinateLaplacian φ) :=
  hc.mono' (Function.support_subset_iff'.mpr fun _ hx => coordinateLaplacian_eq_zero hφ hx)

/-- The Laplacian commutes with the reflection in the origin. -/
theorem coordinateLaplacian_comp_neg {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y : EuclideanSpace ℝ (Fin n)) :
    coordinateLaplacian (fun y => φ (-y)) y = coordinateLaplacian φ (-y) := by
  have e := coordinateLaplacian_slice (-ContinuousLinearMap.id ℝ _) 0 hφ y
  simp only [neg_apply, ContinuousLinearMap.id_apply, add_zero] at e
  rw [e, coordinateLaplacian_eq_sum hφ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [secondDirDeriv]

private theorem smul_locallyIntegrable {f : EuclideanSpace ℝ (Fin n) → ℝ} (cf : Continuous f)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : LocallyIntegrable g) :
    LocallyIntegrable fun y => f y • g y := by
  rw [locallyIntegrable_iff]
  exact fun K hK => (hg.integrableOn_isCompact hK).continuousOn_smul cf.continuousOn hK

private theorem integral_three_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g k : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ) {a : ℝ} :
    ∫ y, (f y - a • g y + k y) ∂μ = ∫ y, f y ∂μ - a • ∫ y, g y ∂μ + ∫ y, k y ∂μ := by
  have ha : Integrable (fun y => a • g y) μ := hg.smul a
  have hs : Integrable (fun y => f y - a • g y) μ := hf.sub ha
  rw [integral_add hs hk, integral_sub hf ha, integral_smul]

private theorem integral_three_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g k : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ) {a : ℝ} :
    ∫ y, (f y - a • g y - k y) ∂μ = ∫ y, f y ∂μ - a • ∫ y, g y ∂μ - ∫ y, k y ∂μ := by
  have ha : Integrable (fun y => a • g y) μ := hg.smul a
  have hs : Integrable (fun y => f y - a • g y) μ := hf.sub ha
  rw [integral_sub hs hk, integral_sub hf ha, integral_smul]

namespace BallPoisson

variable {ρ : ℝ} {u h : EuclideanSpace ℝ (Fin n) → ℂ}

theorem add {v k : EuclideanSpace ℝ (Fin n) → ℂ} (hu : BallPoisson ρ u h)
    (hv : BallPoisson ρ v k) (cu : Continuous u) (cv : Continuous v)
    (ih : LocallyIntegrable h) (ik : LocallyIntegrable k) :
    BallPoisson ρ (fun y => u y + v y) (fun y => h y + k y) := by
  intro φ hφ hc hs
  have L := (coordinateLaplacian_continuous hφ)
  have K := coordinateLaplacian_compact hφ hc
  have iu : Integrable fun y => coordinateLaplacian φ y • u y :=
    (L.smul cu).integrable_of_hasCompactSupport K.smul_right
  have iv : Integrable fun y => coordinateLaplacian φ y • v y :=
    (L.smul cv).integrable_of_hasCompactSupport K.smul_right
  simp only [smul_add]
  rw [integral_add iu iv,
    integral_add (ih.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
      (ik.integrable_smul_left_of_hasCompactSupport hφ.continuous hc),
    hu φ hφ hc hs, hv φ hφ hc hs, smul_add]

theorem const_smul (hu : BallPoisson ρ u h) (a : ℝ) :
    BallPoisson ρ (fun y => a • u y) (fun y => a • h y) := by
  intro φ hφ hc hs
  simp only [smul_comm _ a]
  rw [integral_smul, integral_smul, hu φ hφ hc hs, smul_comm]

theorem sum {ι : Type*} (s : Finset ι) {v k : ι → EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ i, BallPoisson ρ (v i) (k i)) (cv : ∀ i, Continuous (v i))
    (ik : ∀ i, LocallyIntegrable (k i)) :
    BallPoisson ρ (fun y => ∑ i ∈ s, v i y) (fun y => ∑ i ∈ s, k i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro φ _ _ _; simp
  | insert a s ha IH =>
    simp only [Finset.sum_insert ha]
    exact (hv a).add IH (cv a) (continuous_finsetSum _ fun i _ => cv i) (ik a)
      (locallyIntegrable_finsetSum s fun i _ => ik i)

/-- Reflection in the origin. -/
theorem reflect (hu : BallPoisson ρ u h) :
    BallPoisson ρ (fun y => u (-y)) (fun y => h (-y)) := by
  intro φ hφ hc hs
  have hφ' : ContDiff ℝ ∞ fun y => φ (-y) := hφ.comp contDiff_neg
  have e := hu _ hφ' (hc.comp_homeomorph (Homeomorph.neg _)) (by
    rw [show (fun y => φ (-y)) = φ ∘ Homeomorph.neg _ from rfl, tsupport_comp_eq_preimage]
    intro y hy
    simpa using hs hy)
  simp only [coordinateLaplacian_comp_neg hφ] at e
  rw [← integral_neg_eq_self, ← integral_neg_eq_self (fun y => φ y • h (-y))]
  simpa only [neg_neg] using e

/-- The equation on a ball holds on every smaller concentric ball. -/
theorem mono (hu : BallPoisson ρ u h) {σ : ℝ} (hσ : σ ≤ ρ) : BallPoisson σ u h :=
  fun φ hφ hc hs => hu φ hφ hc (hs.trans (ball_subset_ball hσ))

/-- The equation depends only on the values on the ball. -/
theorem congr {v k : EuclideanSpace ℝ (Fin n) → ℂ} (hu : BallPoisson ρ u h)
    (huv : EqOn u v (ball 0 ρ)) (hhk : EqOn h k (ball 0 ρ)) : BallPoisson ρ v k := by
  intro φ hφ hc hs
  have L (y) : coordinateLaplacian φ y • v y = coordinateLaplacian φ y • u y := by
    by_cases hy : y ∈ tsupport φ
    · rw [huv (hs hy)]
    rw [coordinateLaplacian_eq_zero hφ hy, zero_smul, zero_smul]
  have R (y) : φ y • k y = φ y • h y := by
    by_cases hy : y ∈ tsupport φ
    · rw [hhk (hs hy)]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  simp only [L, R]
  exact hu φ hφ hc hs

/-- The product rule for a smooth real factor, with the weak gradient of the solution. -/
theorem smul {du : Fin n → EuclideanSpace ℝ (Fin n) → ℂ} (hu : BallPoisson ρ u h)
    (cu : Continuous u) (ih : LocallyIntegrable h) (id : ∀ i, LocallyIntegrable (du i))
    (grad : HasHilbertWeakGradientN u du) {E : EuclideanSpace ℝ (Fin n) → ℝ}
    (hE : ContDiff ℝ ∞ E) :
    BallPoisson ρ (fun y => E y • u y) (fun y => E y • h y -
      (1 / 2 : ℝ) • coordinateLaplacian E y • u y -
        ∑ i, fderiv ℝ E y (EuclideanSpace.single i 1) • du i y) := by
  intro φ hφ hc hs
  let e (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let dE (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) := fderiv ℝ E y (e i)
  have sE (i) : ContDiff ℝ ∞ (dE i) := contDiff_dir hE (e i)
  have sP : ContDiff ℝ ∞ fun y => φ y * E y := hφ.mul hE
  have sQ (i) : ContDiff ℝ ∞ fun y => φ y * dE i y := hφ.mul (sE i)
  have cP : HasCompactSupport fun y => φ y * E y := hc.mul_right
  have cQ (i) : HasCompactSupport fun y => φ y * dE i y := hc.mul_right
  have tP : tsupport (fun y => φ y * E y) ⊆ ball 0 ρ := (tsupport_mul_subset_left).trans hs
  have dmul {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F) (G : _ → ℝ)
      (hG : ContDiff ℝ ∞ G) (i y) : fderiv ℝ (fun y => F y * G y) y (e i) =
        fderiv ℝ F y (e i) * G y + F y * fderiv ℝ G y (e i) := by
    rw [fderiv_fun_mul (hF.differentiable (by simp) y) (hG.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have point (y) : coordinateLaplacian φ y * E y = coordinateLaplacian (fun y => φ y * E y) y -
      2 * ∑ i, fderiv ℝ (fun y => φ y * dE i y) y (e i) + φ y * coordinateLaplacian E y := by
    rw [coordinateLaplacian_eq_sum hφ, coordinateLaplacian_eq_sum sP,
      coordinateLaplacian_eq_sum hE, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ (fun w => fderiv ℝ φ w (e i)) y (e i) * E y =
      fderiv ℝ (fun w => fderiv ℝ (fun y => φ y * E y) w (e i)) y (e i) -
        2 * fderiv ℝ (fun y => φ y * dE i y) y (e i) + φ y * fderiv ℝ (dE i) y (e i)
    have first : (fun w => fderiv ℝ (fun y => φ y * E y) w (e i)) =
        fun w => fderiv ℝ φ w (e i) * E w + φ w * dE i w := funext fun w => dmul hφ E hE i w
    have second : fderiv ℝ (fun w => fderiv ℝ φ w (e i) * E w + φ w * dE i w) y (e i) =
        fderiv ℝ (fun w => fderiv ℝ φ w (e i) * E w) y (e i) +
          fderiv ℝ (fun w => φ w * dE i w) y (e i) := by
      rw [fderiv_fun_add (((contDiff_dir hφ (e i)).mul hE).differentiable (by simp) y)
        ((sQ i).differentiable (by simp) y)]
      rfl
    rw [first, second, dmul (contDiff_dir hφ (e i)) E hE, dmul hφ (dE i) (sE i)]
    ring
  have I1 : Integrable fun y => coordinateLaplacian (fun y => φ y * E y) y • u y :=
    ((coordinateLaplacian_continuous sP).smul cu).integrable_of_hasCompactSupport
      (coordinateLaplacian_compact sP cP).smul_right
  have I2 (i) : Integrable fun y => fderiv ℝ (fun y => φ y * dE i y) y (e i) • u y :=
    ((contDiff_dir (sQ i) (e i)).continuous.smul cu).integrable_of_hasCompactSupport
      ((cQ i).fderiv_apply ℝ (e i)).smul_right
  have cK : HasCompactSupport fun y => φ y * coordinateLaplacian E y := hc.mul_right
  have sK : Continuous fun y => φ y * coordinateLaplacian E y :=
    hφ.continuous.mul (coordinateLaplacian_continuous hE)
  have I3 : Integrable fun y => (φ y * coordinateLaplacian E y) • u y :=
    (sK.smul cu).integrable_of_hasCompactSupport cK.smul_right
  have J1 : Integrable fun y => (φ y * E y) • h y :=
    ih.integrable_smul_left_of_hasCompactSupport sP.continuous cP
  have J2 (i) : Integrable fun y => (φ y * dE i y) • du i y :=
    (id i).integrable_smul_left_of_hasCompactSupport (sQ i).continuous (cQ i)
  have G (i) : ∫ y, fderiv ℝ (fun y => φ y * dE i y) y (e i) • u y =
      -∫ y, (φ y * dE i y) • du i y := by
    have g := grad _ (sQ i) (cQ i) (e i)
    simpa only [e, PiLp.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using g
  have left (y) : coordinateLaplacian φ y • E y • u y =
      coordinateLaplacian (fun y => φ y * E y) y • u y -
        (2 : ℝ) • (∑ i, fderiv ℝ (fun y => φ y * dE i y) y (e i) • u y) +
          (φ y * coordinateLaplacian E y) • u y := by
    rw [smul_smul, point, add_smul, sub_smul, mul_smul, Finset.sum_smul]
  have right (y) : φ y • (E y • h y - (1 / 2 : ℝ) • coordinateLaplacian E y • u y -
      ∑ i, fderiv ℝ E y (EuclideanSpace.single i 1) • du i y) =
      (φ y * E y) • h y - (1 / 2 : ℝ) • ((φ y * coordinateLaplacian E y) • u y) -
        ∑ i, (φ y * dE i y) • du i y := by
    simp only [smul_sub, Finset.smul_sum, smul_smul, dE, e]
    congr 2
    ring_nf
  simp only [left, right]
  have S2 : Integrable fun y => ∑ i, fderiv ℝ (fun y => φ y * dE i y) y (e i) • u y :=
    integrable_finsetSum _ fun i _ => I2 i
  have T2 : Integrable fun y => ∑ i, (φ y * dE i y) • du i y :=
    integrable_finsetSum _ fun i _ => J2 i
  rw [integral_three_add I1 S2 I3, integral_finsetSum _ fun i _ => I2 i, hu _ sP cP tP,
    integral_three_sub J1 I3 T2, integral_finsetSum _ fun i _ => J2 i]
  simp only [G, Finset.sum_neg_distrib]
  module

/-- The source in the product rule is locally integrable. -/
theorem smul_source {du : Fin n → EuclideanSpace ℝ (Fin n) → ℂ} (cu : Continuous u)
    (ih : LocallyIntegrable h) (id : ∀ i, LocallyIntegrable (du i))
    {E : EuclideanSpace ℝ (Fin n) → ℝ} (hE : ContDiff ℝ ∞ E) :
    LocallyIntegrable (fun y => E y • h y - (1 / 2 : ℝ) • coordinateLaplacian E y • u y -
        ∑ i, fderiv ℝ E y (EuclideanSpace.single i 1) • du i y) := by
  have a := smul_locallyIntegrable hE.continuous ih
  have b : LocallyIntegrable fun y => (1 / 2 : ℝ) • coordinateLaplacian E y • u y :=
    (((coordinateLaplacian_continuous hE).smul cu).const_smul (1 / 2 : ℝ)).locallyIntegrable
  exact (a.sub b).sub (locallyIntegrable_finsetSum _ fun i _ =>
    smul_locallyIntegrable (contDiff_dir hE _).continuous (id i))

end BallPoisson

/-! ## Green's identity for radial powers -/

private theorem hasFDerivAt_norm_pow (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (p + 2))
      (((p + 2 : ℝ) * ‖x‖ ^ p) • innerSL ℝ x) x := by
  have h := hasFDerivAt_norm_rpow x (p := (p + 2 : ℕ)) (by exact_mod_cast (by omega : 1 < p + 2))
  simp only [Real.rpow_natCast] at h
  have e : ((p + 2 : ℕ) : ℝ) - 2 = (p : ℕ) := by push_cast; ring
  rw [e, Real.rpow_natCast] at h
  convert h using 3
  push_cast
  ring

/-- Green's identity for a power of the norm of order at least four, on the whole space. -/
theorem integral_coordinateLaplacian_mul_norm_pow (p : ℕ) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, coordinateLaplacian ψ x * ‖x‖ ^ (p + 4) =
      ∫ x, ψ x * ((p + 4 : ℝ) * (p + 2 + n) * ‖x‖ ^ (p + 2)) := by
  let e (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let F (x : EuclideanSpace ℝ (Fin n)) := ‖x‖ ^ (p + 4)
  let F₁ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) := (p + 4 : ℝ) * (‖x‖ ^ (p + 2) * x i)
  let F₂ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    (p + 4 : ℝ) * (‖x‖ ^ (p + 2) + (p + 2 : ℝ) * ‖x‖ ^ p * x i ^ 2)
  have ev (i) (x : EuclideanSpace ℝ (Fin n)) : innerSL ℝ x (e i) = x i := by
    simp [e, EuclideanSpace.inner_single_right]
  have d₀ (x) : HasFDerivAt F (((p + 4 : ℝ) * ‖x‖ ^ (p + 2)) • innerSL ℝ x) x := by
    have h := hasFDerivAt_norm_pow (p + 2) x
    convert h using 3
    push_cast
    ring
  have d₁ (i x) : HasFDerivAt (F₁ i) ((p + 4 : ℝ) • (‖x‖ ^ (p + 2) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
        x i • (((p + 2 : ℝ) * ‖x‖ ^ p) • innerSL ℝ x))) x :=
    ((hasFDerivAt_norm_pow p x).mul
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).const_mul _
  have f₀ (i x) : fderiv ℝ F x (e i) = F₁ i x := by
    rw [(d₀ x).fderiv, smul_apply, ev, smul_eq_mul]
    ring
  have f₁ (i x) : fderiv ℝ (F₁ i) x (e i) = F₂ i x := by
    have pr : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (e i) = 1 := by
      simp [e]
    rw [(d₁ i x).fderiv]
    simp only [smul_apply, add_apply, ev, smul_eq_mul, pr, F₂]
    ring
  have c₀ : Continuous F := by fun_prop
  have c₁ (i) : Continuous (F₁ i) := by fun_prop
  have c₂ (i) : Continuous (F₂ i) := by fun_prop
  have s₁ (i) := contDiff_dir hψ (e i)
  have k₁ (i) : HasCompactSupport fun x => fderiv ℝ ψ x (e i) := hc.fderiv_apply ℝ (e i)
  have k₂ (i) : HasCompactSupport fun x => fderiv ℝ (fun w => fderiv ℝ ψ w (e i)) x (e i) :=
    (k₁ i).fderiv_apply ℝ (e i)
  have parts (i) : ∫ x, fderiv ℝ (fun w => fderiv ℝ ψ w (e i)) x (e i) * F x =
      ∫ x, ψ x * F₂ i x := by
    have a := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun w => fderiv ℝ ψ w (e i)) (g := F) (v := e i)
      (((contDiff_dir (s₁ i) (e i)).continuous.mul c₀).integrable_of_hasCompactSupport
        (k₂ i).mul_right)
      (by simp only [f₀]
          exact ((s₁ i).continuous.mul (c₁ i)).integrable_of_hasCompactSupport (k₁ i).mul_right)
      (((s₁ i).continuous.mul c₀).integrable_of_hasCompactSupport (k₁ i).mul_right)
      (fun x _ => (s₁ i).differentiable (by simp) x) (fun x _ => (d₀ x).differentiableAt)
    have b := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := ψ) (g := F₁ i) (v := e i)
      (((s₁ i).continuous.mul (c₁ i)).integrable_of_hasCompactSupport (k₁ i).mul_right)
      (by simp only [f₁]
          exact (hψ.continuous.mul (c₂ i)).integrable_of_hasCompactSupport hc.mul_right)
      ((hψ.continuous.mul (c₁ i)).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hψ.differentiable (by simp) x) (fun x _ => (d₁ i x).differentiableAt)
    simp only [f₀] at a
    simp only [f₁] at b
    linarith
  have total (x : EuclideanSpace ℝ (Fin n)) :
      ∑ i, F₂ i x = (p + 4 : ℝ) * (p + 2 + n) * ‖x‖ ^ (p + 2) := by
    have sq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    simp only [F₂, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sq]
    ring
  simp only [coordinateLaplacian_eq_sum hψ, Finset.sum_mul, ← total, Finset.mul_sum]
  have i₁ (i) : Integrable fun x => fderiv ℝ (fun w => fderiv ℝ ψ w (e i)) x (e i) * F x :=
    ((contDiff_dir (s₁ i) (e i)).continuous.mul c₀).integrable_of_hasCompactSupport (k₂ i).mul_right
  have i₂ (i) : Integrable fun x => ψ x * F₂ i x :=
    (hψ.continuous.mul (c₂ i)).integrable_of_hasCompactSupport hc.mul_right
  rw [integral_finsetSum _ fun i _ => i₁ i, integral_finsetSum _ fun i _ => i₂ i]
  exact Finset.sum_congr rfl fun i _ => parts i

/-! ## Products of a function of `X` and a function of `y` -/

section Chart

open AxisBootstrap

variable {d : ℕ}

private theorem slice_fst {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Chart d) :
    coordinateLaplacian (fun X => φ (X, z.2)) z.1 = ∑ j, secondDirDeriv φ (axis (.inl j)) z := by
  have h := coordinateLaplacian_slice (ContinuousLinearMap.inl ℝ (Dim (2*d+1)) (Dim 1)) (0, z.2)
    hφ z.1
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  simpa only [axis, EuclideanSpace.basisFun_apply] using h

private theorem slice_snd {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Chart d) :
    coordinateLaplacian (fun y => φ (z.1, y)) z.2 = ∑ j, secondDirDeriv φ (axis (.inr j)) z := by
  have h := coordinateLaplacian_slice (ContinuousLinearMap.inr ℝ (Dim (2*d+1)) (Dim 1)) (z.1, 0)
    hφ z.2
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  simpa only [axis, EuclideanSpace.basisFun_apply] using h

/-- The chart Laplacian is the sum of the Laplacians of the two slices. -/
theorem laplacian_eq_slices {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Chart d) :
    AxisBootstrap.laplacian φ z = coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
      coordinateLaplacian (fun y => φ (z.1, y)) z.2 := by
  rw [slice_fst hφ, slice_snd hφ, AxisBootstrap.laplacian, Fintype.sum_sum_type]
  rfl

private theorem second_compact {φ : Chart d → ℝ} (hc : HasCompactSupport φ) (v : Chart d) :
    HasCompactSupport (secondDirDeriv φ v) := (hc.fderiv_apply ℝ v).fderiv_apply ℝ v

private theorem sum_compact {ι E : Type*} [TopologicalSpace E] (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i, HasCompactSupport (f i)) : HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a s ha IH =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add IH

private theorem slice_compact {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space E]
    [T2Space F] {φ : E × F → ℝ} (hc : HasCompactSupport φ) :
    (∀ y, HasCompactSupport fun x => φ (x, y)) ∧ ∀ x, HasCompactSupport fun y => φ (x, y) := by
  constructor
  · intro y
    refine HasCompactSupport.intro (hc.image continuous_fst) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
  · intro x
    refine HasCompactSupport.intro (hc.image continuous_snd) fun y hy => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩

/-- A continuous function of `X` times a locally integrable function of `y`. -/
theorem locallyIntegrable_product {f : Dim (2*d+1) → ℝ} {h : Dim 1 → ℂ}
    (cf : Continuous f) (ih : LocallyIntegrable h) :
    LocallyIntegrable (fun z : Chart d => f z.1 • h z.2) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have a : IntegrableOn f (Prod.fst '' K) volume :=
    cf.continuousOn.integrableOn_compact (hK.image continuous_fst)
  have b := ih.integrableOn_isCompact (hK.image continuous_snd)
  have p : IntegrableOn (fun z : Chart d => f z.1 • h z.2)
      ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.smul_prod a b
  exact p.mono_set fun z hz => ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩

/-- A function of `X` that satisfies Green's identity times a solution in `y`. -/
theorem BallPoisson.product {T : ℝ} {f g : Dim (2*d+1) → ℝ} (cf : Continuous f)
    (cg : Continuous g)
    (green : ∀ ψ : Dim (2*d+1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, coordinateLaplacian ψ x * f x = ∫ x, ψ x * g x)
    {D h : Dim 1 → ℂ} (cD : Continuous D) (ih : LocallyIntegrable h) (eqn : BallPoisson T D h) :
    WeakPoissonOn (ball (0 : Chart d) T) (fun z => f z.1 • D z.2)
      (fun z => -((1 / 2 * g z.1) • D z.2) + f z.1 • h z.2) := by
  intro φ hφ hc hs
  let A (z : Chart d) := coordinateLaplacian (fun X => φ (X, z.2)) z.1
  let B (z : Chart d) := coordinateLaplacian (fun y => φ (z.1, y)) z.2
  have eA : A = fun z => ∑ j, secondDirDeriv φ (axis (.inl j)) z := funext (slice_fst hφ)
  have eB : B = fun z => ∑ j, secondDirDeriv φ (axis (.inr j)) z := funext (slice_snd hφ)
  have cA : Continuous A := by
    rw [eA]; exact continuous_finsetSum _ fun j _ => continuous_second hφ _
  have cB : Continuous B := by
    rw [eB]; exact continuous_finsetSum _ fun j _ => continuous_second hφ _
  have kA : HasCompactSupport A := by
    rw [eA]; exact sum_compact _ fun j => second_compact hc _
  have kB : HasCompactSupport B := by
    rw [eB]; exact sum_compact _ fun j => second_compact hc _
  have cu : Continuous fun z : Chart d => f z.1 • D z.2 :=
    (cf.comp continuous_fst).smul (cD.comp continuous_snd)
  have cv : Continuous fun z : Chart d => g z.1 • D z.2 :=
    (cg.comp continuous_fst).smul (cD.comp continuous_snd)
  have iA : Integrable fun z => A z • (f z.1 • D z.2) :=
    (cA.smul cu).integrable_of_hasCompactSupport kA.smul_right
  have iB : Integrable fun z => B z • (f z.1 • D z.2) :=
    (cB.smul cu).integrable_of_hasCompactSupport kB.smul_right
  have iG : Integrable fun z => φ z • (g z.1 • D z.2) :=
    (hφ.continuous.smul cv).integrable_of_hasCompactSupport hc.smul_right
  have iH : Integrable fun z => φ z • (f z.1 • h z.2) :=
    (locallyIntegrable_product cf ih).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have first : ∫ z, A z • (f z.1 • D z.2) = ∫ z, φ z • (g z.1 • D z.2) := by
    rw [Measure.volume_eq_prod] at iA iG ⊢
    rw [integral_prod_symm _ iA, integral_prod_symm _ iG]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e := green (fun X => φ (X, y)) (hφ.comp (contDiff_id.prodMk contDiff_const))
      ((slice_compact hc).1 y)
    have e' := congrArg (fun t : ℝ => t • D y) e
    simp only [← integral_smul_const, mul_smul] at e'
    exact e'
  have last : ∫ z, B z • (f z.1 • D z.2) = (-2 : ℝ) • ∫ z, φ z • (f z.1 • h z.2) := by
    rw [Measure.volume_eq_prod] at iB iH ⊢
    rw [integral_prod _ iB, integral_prod _ iH, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    have e := eqn (fun y => φ (X, y)) (hφ.comp (contDiff_const.prodMk contDiff_id))
      ((slice_compact hc).2 X) (by
        intro y hy
        have hz : (X, y) ∈ tsupport φ :=
          tsupport_comp_subset_preimage φ (continuous_const.prodMk continuous_id) hy
        exact mem_ball_zero_iff.mpr
          ((norm_snd_le (X, y)).trans_lt (mem_ball_zero_iff.mp (hs hz))))
    have e' := congrArg (fun t : ℂ => f X • t) e
    rw [smul_comm (f X) (-2 : ℝ), ← integral_smul, ← integral_smul] at e'
    simp only [smul_comm (f X)] at e'
    exact e'
  have zero {F : Chart d → ℂ} {ψ : Chart d → ℝ} (hψ : tsupport ψ ⊆ ball 0 T) :
      ∫ z in ball 0 T, ψ z • F z = ∫ z, ψ z • F z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hψ h), zero_smul]
  rw [zero ((laplacian_tsupport φ).trans hs), zero hs]
  have right (z : Chart d) : φ z • (-((1 / 2 * g z.1) • D z.2) + f z.1 • h z.2) =
      φ z • (f z.1 • h z.2) - (1 / 2 : ℝ) • (φ z • (g z.1 • D z.2)) := by module
  have iG' : Integrable fun z => (1 / 2 : ℝ) • (φ z • (g z.1 • D z.2)) := iG.smul (1 / 2 : ℝ)
  simp only [right, laplacian_eq_slices hφ, add_smul]
  rw [integral_add iA iB, integral_sub iH iG', integral_smul, first, last]
  module

end Chart

end ThermalCrystals.Ground
