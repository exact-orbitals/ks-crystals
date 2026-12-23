module

public import ThermalCrystals.Ground.RetainedCouplingEquation
public import ThermalCrystals.Ground.RetainedParticularSolution
public import ThermalCrystals.Ground.RetainedLowerDecay

/-! # The equation of the odd mode is impossible

The odd part of the mode of degree `q` solves a Coulomb equation whose source is the odd coupling
times `‖X‖²`, up to `o(T⁴)`. Subtracting the radial primitive times the coupling turns this
equation into the equation of `primitiveRemainder`, whose only source of order four is the
directional one. Such an equation has no solution on the retained chart.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap FactorizedCorner

section Radial

variable (Z κ : ℝ)

/-- The Laplacian of the radial primitive. -/
private def radialLaplacian (n : ℕ) (r : ℝ) : ℝ :=
  4 * (n + 2 : ℝ) * degreeFourCoeff n * r ^ 2 + 5 * (n + 3 : ℝ) * degreeFiveCoeff n Z κ * r ^ 3

private theorem radialFactor_green {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, coordinateLaplacian ψ x * solutionFactor n Z κ ‖x‖ =
      ∫ x, ψ x * radialLaplacian Z κ n ‖x‖ := by
  have a := integral_coordinateLaplacian_mul_norm_pow 0 hψ hc
  have b := integral_coordinateLaplacian_mul_norm_pow 1 hψ hc
  have cL := coordinateLaplacian_continuous hψ
  have kL := coordinateLaplacian_compact hψ hc
  have i (m : ℕ) (t : ℝ) : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      t * (coordinateLaplacian ψ x * ‖x‖ ^ m) :=
    ((cL.mul (by fun_prop)).integrable_of_hasCompactSupport kL.mul_right).const_mul t
  have j (m : ℕ) (t s : ℝ) : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      t * (ψ x * (s * ‖x‖ ^ m)) :=
    ((hψ.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right).const_mul t
  have left (x : EuclideanSpace ℝ (Fin n)) : coordinateLaplacian ψ x * solutionFactor n Z κ ‖x‖ =
      degreeFourCoeff n * (coordinateLaplacian ψ x * ‖x‖ ^ (0 + 4)) +
        degreeFiveCoeff n Z κ * (coordinateLaplacian ψ x * ‖x‖ ^ (1 + 4)) := by
    rw [solutionFactor]; ring
  have right (x : EuclideanSpace ℝ (Fin n)) : ψ x * radialLaplacian Z κ n ‖x‖ =
      degreeFourCoeff n * (ψ x * ((((0 : ℕ) : ℝ) + 4) * (((0 : ℕ) : ℝ) + 2 + n) * ‖x‖ ^ (0 + 2))) +
        degreeFiveCoeff n Z κ *
          (ψ x * ((((1 : ℕ) : ℝ) + 4) * (((1 : ℕ) : ℝ) + 2 + n) * ‖x‖ ^ (1 + 2))) := by
    rw [radialLaplacian]; push_cast; ring
  simp only [left, right]
  rw [integral_add (i _ _) (i _ _), integral_add (j _ _ _) (j _ _ _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, a, b]

private theorem radialFactor_green_dim {n k : ℕ} (hn : k + 2 = n) {ψ : Dim k → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, coordinateLaplacian ψ x * solutionFactor n Z κ ‖x‖ =
      ∫ x, ψ x * radialLaplacian Z κ n ‖x‖ := by
  subst hn
  exact radialFactor_green Z κ hψ hc

/-- The coefficient of the coupling after subtracting the radial primitive has order four. -/
private theorem radial_defect (n : ℕ) (hκ : 0 ≤ κ) {r : ℝ} (hr : 0 < r) :
    |-(degreeTwoCoeff n * r ^ 2 * Real.exp (-(κ * r))) + (1 / 2 * radialLaplacian Z κ n r +
      Z * r⁻¹ * solutionFactor n Z κ r)| ≤
        (|degreeTwoCoeff n| * κ ^ 2 + |Z * degreeFiveCoeff n Z κ|) * r ^ 4 := by
  have e := radial_coefficients n Z κ r hr.ne'
  have eq : -(degreeTwoCoeff n * r ^ 2 * Real.exp (-(κ * r))) + (1 / 2 * radialLaplacian Z κ n r +
      Z * r⁻¹ * solutionFactor n Z κ r) =
      -(degreeTwoCoeff n * r ^ 2 * (Real.exp (-(κ * r)) - 1 + κ * r)) + Z * degreeFiveCoeff n Z κ * r ^ 4 := by
    rw [radialLaplacian, ← div_eq_mul_inv]
    linarith
  have ht : 0 ≤ κ * r := mul_nonneg hκ hr.le
  have low : 0 ≤ Real.exp (-(κ * r)) - 1 + κ * r := by
    linarith [Real.add_one_le_exp (-(κ * r))]
  have up : Real.exp (-(κ * r)) - 1 + κ * r ≤ (κ * r) ^ 2 := by
    by_cases h : κ * r ≤ 1
    · have b := Real.abs_exp_sub_one_sub_id_le (x := -(κ * r)) (by rwa [abs_neg, abs_of_nonneg ht])
      have := (abs_le.mp b).2
      nlinarith
    · have : Real.exp (-(κ * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg low, abs_of_nonneg (sq_nonneg r), abs_mul _ (r ^ 4),
    abs_of_nonneg (by positivity : 0 ≤ r ^ 4), add_mul]
  refine add_le_add ?_ le_rfl
  calc _ ≤ |degreeTwoCoeff n| * r ^ 2 * (κ * r) ^ 2 := mul_le_mul_of_nonneg_left up (by positivity)
    _ = _ := by ring

end Radial

section Chart

variable {q : ℕ} {Z ζ κ T : ℝ} {a g : Chart q → ℂ} {D h : Phys → ℂ} {u : Fin 3 → ℂ}

/-- The source `-‖X‖² e^(-κ ‖X‖) D(y) / (2q + 3)` that contains the coupling `D`. -/
def couplingSource (q : ℕ) (κ : ℝ) (D : Phys → ℂ) (z : Chart q) : ℂ :=
  -((degreeTwoCoeff (2 * q + 3) * ‖z.1‖ ^ 2 * Real.exp (-(κ * ‖z.1‖))) • D z.2)

/-- The directional source of order four. -/
private def directionalSource (ζ : ℝ) (u : Fin 3 → ℂ) (z : Chart q) : ℂ :=
  (ζ * degreeFourCoeff (2 * q + 3) * ‖z.1‖ ^ 4 * ‖z.2‖⁻¹) • corner_dipole u z.2

/-- The remaining source after subtracting the radial primitive. -/
private def subtractedSource (Z ζ κ : ℝ) (g : Chart q → ℂ) (D h : Phys → ℂ) (u : Fin 3 → ℂ)
    (z : Chart q) : ℂ :=
  g z + couplingSource q κ D z + (1 / 2 * radialLaplacian Z κ (2 * q + 3) ‖z.1‖) • D z.2 +
    (Z * ‖z.1‖⁻¹) • solutionFactor (2 * q + 3) Z κ ‖z.1‖ • D z.2 +
      solutionFactor (2 * q + 3) Z κ ‖z.1‖ • ((ζ * ‖z.2‖⁻¹) • D z.2 - h z.2) -
        directionalSource ζ u z

private theorem dipole_quotient (u : Fin 3 → ℂ) (y : Phys) :
    ‖‖y‖⁻¹ • corner_dipole u y‖ ≤ ‖corner_dipole u‖ := by
  rw [norm_smul, norm_inv, norm_norm]
  by_cases hy : ‖y‖ = 0
  · rw [hy, inv_zero, zero_mul]
    exact norm_nonneg _
  calc _ ≤ ‖y‖⁻¹ * (‖corner_dipole u‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((corner_dipole u).le_opNorm y) (by positivity)
    _ = _ := by field_simp

/-- The new terms of the source are `o(T⁴)`. -/
private theorem subtractedSource_small (hκ : 0 ≤ κ) (cD : Continuous D) (D0 : D 0 = 0)
    (lim : Tendsto (fun y => h y - (ζ / ‖y‖) • D y + (ζ / ‖y‖) • corner_dipole u y)
      (𝓝 0) (𝓝 0))
    (hg : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart q) r), ‖g z‖ ≤ δ * radius z ^ (4 : ℝ)) :
    ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball (0 : Chart q) r),
      ‖subtractedSource Z ζ κ g D h u z‖ ≤ δ * radius z ^ (4 : ℝ) := by
  let n := 2 * q + 3
  let e (y : Phys) := h y - (ζ / ‖y‖) • D y + (ζ / ‖y‖) • corner_dipole u y
  let M := |degreeTwoCoeff n| * κ ^ 2 + |Z * degreeFiveCoeff n Z κ|
  let N := |degreeFiveCoeff n Z κ| * |ζ| * ‖corner_dipole u‖
  let w (z : Chart q) := M * ‖D z.2‖ + N * ‖z.1‖ +
    (|degreeFourCoeff n| + |degreeFiveCoeff n Z κ| * ‖z.1‖) * ‖e z.2‖
  have bound (z : Chart q) (hz : z.1 ≠ 0) :
      ‖subtractedSource Z ζ κ g D h u z - g z‖ ≤ w z * ‖z.1‖ ^ 4 := by
    have hr : 0 < ‖z.1‖ := norm_pos_iff.mpr hz
    set r := ‖z.1‖ with er
    have split : subtractedSource Z ζ κ g D h u z - g z =
        (-(degreeTwoCoeff n * r ^ 2 * Real.exp (-(κ * r))) + (1 / 2 * radialLaplacian Z κ n r +
          Z * r⁻¹ * solutionFactor n Z κ r)) • D z.2 +
        (degreeFiveCoeff n Z κ * r ^ 5 * ζ) • (‖z.2‖⁻¹ • corner_dipole u z.2) -
          solutionFactor n Z κ r • e z.2 := by
      simp only [subtractedSource, couplingSource, directionalSource, e, solutionFactor,
        div_eq_mul_inv, ← er]
      module
    rw [split]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have t₁ : ‖(-(degreeTwoCoeff n * r ^ 2 * Real.exp (-(κ * r))) + (1 / 2 * radialLaplacian Z κ n r +
        Z * r⁻¹ * solutionFactor n Z κ r)) • D z.2‖ ≤ M * r ^ 4 * ‖D z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (radial_defect Z κ n hκ hr) (norm_nonneg _)
    have t₂ : ‖(degreeFiveCoeff n Z κ * r ^ 5 * ζ) • (‖z.2‖⁻¹ • corner_dipole u z.2)‖ ≤
        |degreeFiveCoeff n Z κ| * r ^ 5 * |ζ| * ‖corner_dipole u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 5)]
      exact mul_le_mul_of_nonneg_left (dipole_quotient u z.2) (by positivity)
    have t₃ : ‖solutionFactor n Z κ r • e z.2‖ ≤
        (|degreeFourCoeff n| * r ^ 4 + |degreeFiveCoeff n Z κ| * r ^ 5) * ‖e z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, solutionFactor]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq ?_) (norm_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 4),
        abs_of_nonneg (by positivity : 0 ≤ r ^ 5)]
    refine (add_le_add (add_le_add t₁ t₂) t₃).trans_eq ?_
    simp only [w, N, ← er]
    ring
  have small : Tendsto w (𝓝 0) (𝓝 0) := by
    have s₁ : Tendsto (fun z : Chart q => ‖z.1‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.comp continuous_fst).tendsto' _ _ (by simp)
    have s₂ : Tendsto (fun z : Chart q => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
    have s₃ : Tendsto (fun z : Chart q => ‖D z.2‖) (𝓝 0) (𝓝 0) :=
      (cD.norm.comp continuous_snd).tendsto' _ _ (by simp [D0])
    have s₄ : Tendsto (fun z : Chart q => ‖e z.2‖) (𝓝 0) (𝓝 0) := by
      have t := (lim.comp s₂).norm
      rwa [norm_zero] at t
    have s := ((s₃.const_mul M).add (s₁.const_mul N)).add
      (((s₁.const_mul |degreeFiveCoeff n Z κ|).const_add |degreeFourCoeff n|).mul s₄)
    simpa using s
  intro δ hδ
  obtain ⟨r, hr, cap⟩ := hg (δ / 2) (half_pos hδ)
  obtain ⟨s, hs, cap'⟩ := Metric.eventually_nhds_iff_ball.mp
    (small.eventually_lt_const (half_pos hδ))
  refine ⟨min r s, lt_min hr hs, ?_⟩
  have sub : ball (0 : Chart q) (min r s) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub cap,
    ae_restrict_of_ae (cornerGreen_ae_off_axes q), ae_restrict_mem measurableSet_ball]
    with z hz axes hin
  have pow : ‖z.1‖ ^ 4 ≤ radius z ^ (4 : ℝ) := by
    rw [show radius z ^ (4 : ℝ) = radius z ^ 4 by exact_mod_cast Real.rpow_natCast (radius z) 4]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z).trans (norm_le_radius z)) 4
  have b := (bound z axes.1).trans (mul_le_mul (cap' z (ball_subset_ball (min_le_right _ _) hin)).le
    pow (by positivity) (half_pos hδ).le)
  calc _ = ‖g z + (subtractedSource Z ζ κ g D h u z - g z)‖ := by rw [add_sub_cancel]
    _ ≤ δ / 2 * radius z ^ (4 : ℝ) + δ / 2 * radius z ^ (4 : ℝ) :=
      (norm_add_le _ _).trans (add_le_add hz b)
    _ = _ := by ring

private theorem weakPoisson_congr {T : ℝ} {u v f g : Chart q → ℂ}
    (hu : EqOn u v (ball 0 T)) (hf : EqOn f g (ball 0 T)) (h : WeakPoissonOn (ball 0 T) u f) :
    WeakPoissonOn (ball 0 T) v g := by
  intro φ hφ hc hs
  have e := h φ hφ hc hs
  rwa [setIntegral_congr_fun measurableSet_ball fun z hz => congrArg (laplacian φ z • ·) (hu hz),
    setIntegral_congr_fun measurableSet_ball fun z hz => congrArg (φ z • ·) (hf hz)] at e

/-- The radial primitive times a function of the second tag. -/
private def primitive (Z κ : ℝ) (D : Phys → ℂ) (z : Chart q) : ℂ :=
  solutionFactor (2 * q + 3) Z κ ‖z.1‖ • D z.2

/-- The source of the radial primitive times a solution of a weak Poisson equation. -/
private def primitiveSource (Z κ : ℝ) (D h : Phys → ℂ) (z : Chart q) : ℂ :=
  -((1 / 2 * radialLaplacian Z κ (2 * q + 3) ‖z.1‖) • D z.2) +
    solutionFactor (2 * q + 3) Z κ ‖z.1‖ • h z.2

private theorem subtracted_source (a : Chart q → ℂ) (z : Chart q) :
    combinedSource Z ζ a g (couplingSource q κ D) z - primitiveSource Z κ D h z =
      combinedSource Z ζ (fun z => a z - primitive Z κ D z)
        (subtractedSource Z ζ κ g D h u) (directionalSource ζ u) z := by
  simp only [combinedSource, subtractedSource, primitive, primitiveSource, pole]
  generalize solutionFactor (2 * q + 3) Z κ ‖z.1‖ = F
  generalize radialLaplacian Z κ (2 * q + 3) ‖z.1‖ = L
  generalize couplingSource q κ D z = S
  generalize directionalSource ζ u z = W
  generalize ‖z.1‖⁻¹ = r
  generalize ‖z.2‖⁻¹ = s
  module

private theorem radialFactor_continuous (n k : ℕ) :
    Continuous fun x : Dim k => solutionFactor n Z κ ‖x‖ := by
  unfold solutionFactor
  fun_prop

private theorem radialLaplacian_continuous (n k : ℕ) :
    Continuous fun x : Dim k => radialLaplacian Z κ n ‖x‖ := by
  unfold radialLaplacian
  fun_prop

private theorem primitive_continuous (cD : Continuous D) :
    Continuous (primitive (q := q) Z κ D) :=
  ((radialFactor_continuous _ _).comp continuous_fst).smul (cD.comp continuous_snd)

private theorem primitiveSource_integrable (cD : Continuous D) (ih : LocallyIntegrable h) :
    LocallyIntegrable (primitiveSource (q := q) Z κ D h) := by
  have ci : Continuous fun z : Chart q =>
      -((1 / 2 * radialLaplacian Z κ (2 * q + 3) ‖z.1‖) • D z.2) :=
    ((((radialLaplacian_continuous _ _).comp continuous_fst).const_mul (1 / 2)).smul
      (cD.comp continuous_snd)).neg
  have product : LocallyIntegrable fun z : Chart q =>
      solutionFactor (2 * q + 3) Z κ ‖z.1‖ • h z.2 :=
    locallyIntegrable_product (f := fun x => solutionFactor (2 * q + 3) Z κ ‖x‖)
      (radialFactor_continuous _ _) ih
  exact ci.locallyIntegrable.add product

private theorem primitive_weakPoisson (cD : Continuous D) (ih : LocallyIntegrable h)
    (hD : BallPoisson T D h) :
    WeakPoissonOn (ball (0 : Chart q) T) (primitive Z κ D) (primitiveSource Z κ D h) := by
  exact BallPoisson.product (f := fun x => solutionFactor (2 * q + 3) Z κ ‖x‖)
    (g := fun x => radialLaplacian Z κ (2 * q + 3) ‖x‖) (radialFactor_continuous _ _)
      (radialLaplacian_continuous _ _) (fun _ => radialFactor_green_dim Z κ rfl) cD ih hD

/-- The equation that a solution of the equation with the source `couplingSource q κ D` satisfies
after subtraction of the radial primitive times `D`. -/
private theorem subtract_radial (ca : Continuous a) (cD : Continuous D) (ih : LocallyIntegrable h)
    (hD : BallPoisson T D h)
    (hf : IntegrableOn (combinedSource Z ζ a g (couplingSource q κ D)) (ball 0 T))
    (eqn : WeakPoissonOn (ball 0 T) a (combinedSource Z ζ a g (couplingSource q κ D))) :
    IntegrableOn (combinedSource Z ζ (fun z => a z - primitive Z κ D z)
      (subtractedSource Z ζ κ g D h u) (directionalSource ζ u)) (ball 0 T) ∧
    WeakPoissonOn (ball 0 T) (fun z => a z - primitive Z κ D z)
      (combinedSource Z ζ (fun z => a z - primitive Z κ D z)
        (subtractedSource Z ζ κ g D h u) (directionalSource ζ u)) := by
  have is := primitiveSource_integrable (q := q) (Z := Z) (κ := κ) cD ih
  rw [← funext (subtracted_source (h := h) (u := u) a)]
  exact ⟨hf.sub ((is.integrableOn_isCompact (isCompact_closedBall 0 T)).mono_set
      ball_subset_closedBall),
    corner_weakPoisson_sub isOpen_ball eqn (primitive_weakPoisson cD ih hD)
      (ca.locallyIntegrable.locallyIntegrableOn _)
      ((primitive_continuous cD).locallyIntegrable.locallyIntegrableOn _) hf.locallyIntegrableOn
      (is.locallyIntegrableOn _)⟩

end Chart

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

private theorem primitiveRemainder_eq (z : Chart U.q) : P.primitiveRemainder z =
    U.lowerPart U.q true (P.value U.q P.component ([],false)) z -
      solutionFactor (2 * U.q + 3) (centreCharge M c) (twoHoleKappa (centreCharge M c) (U.q + 1))
        ‖z.1‖ • P.oddCoupling z.2 := by
  simp only [primitiveRemainder, lowerPart, oddCoupling, ite_true]

private theorem oddMode_continuous :
    Continuous (U.lowerPart U.q true (P.value U.q P.component ([],false))) := by
  have hv := P.value_continuous U.q (by omega) P.component ([],false)
  have gauge : Continuous fun z : Chart U.q => Real.exp (-(twoHoleKappa (centreCharge M c)
    U.q * ‖z.1‖ + centreCharge M U.nucleus * ‖z.2‖)) := by fun_prop
  have flip : Continuous fun z : Chart U.q => P.value U.q P.component ([],false) (z.1,-z.2) :=
    hv.comp (continuous_fst.prodMk continuous_snd.neg)
  exact gauge.smul ((hv.sub flip).div_const 2)

/-- **The equation of the odd mode has no solution on the retained chart.** In every small ball the
odd ungauged mode of degree `q` does not solve the Coulomb equation whose source is the coupling
term of order three up to `o(T⁴)`. -/
theorem oddMode_not_weakPoisson : ∃ T₀ > (0 : ℝ), ∀ T, 0 < T → T ≤ T₀ → ∀ g : Chart U.q → ℂ,
    IntegrableOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      (U.lowerPart U.q true (P.value U.q P.component ([],false))) g
        (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.oddCoupling))
          (ball 0 T) →
    (∀ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ * radius z ^ (4 : ℝ)) →
    ¬ WeakPoissonOn (ball 0 T) (U.lowerPart U.q true (P.value U.q P.component ([],false)))
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart U.q true (P.value U.q P.component ([],false))) g
          (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.oddCoupling)) := by
  obtain ⟨ρ, hρ, D, h, cD, ih, hD, eD, lim⟩ := P.oddCoupling_equation
  have sep : 0 < ‖c - U.nucleus‖ := norm_pos_iff.mpr (sub_ne_zero.mpr U.ne_centre.symm)
  have hκ : 0 ≤ twoHoleKappa (centreCharge M c) (U.q + 1) :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  have D0 : D 0 = 0 := by
    rw [eD (mem_ball_self hρ), oddCoupling, neg_zero, sub_self, zero_div]
  refine ⟨min ρ (‖c - U.nucleus‖ / 2), lt_min hρ (half_pos sep), fun T hT hTs g hf hg eqn => ?_⟩
  have hTρ : T ≤ ρ := hTs.trans (min_le_left _ _)
  have hTc : T < ‖c - U.nucleus‖ := (hTs.trans (min_le_right _ _)).trans_lt (half_lt_self sep)
  have on {z : Chart U.q} (hz : z ∈ ball (0 : Chart U.q) T) : D z.2 = P.oddCoupling z.2 :=
    eD (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt
      ((mem_ball_zero_iff.mp hz).trans_le hTρ)))
  have src : EqOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      (U.lowerPart U.q true (P.value U.q P.component ([],false))) g
        (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.oddCoupling))
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart U.q true (P.value U.q P.component ([],false))) g
          (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) D)) (ball 0 T) := by
    intro z hz
    simp only [combinedSource, couplingSource, on hz]
  obtain ⟨hf', eqn'⟩ := subtract_radial (u := P.dipole) P.oddMode_continuous cD ih
    (hD.mono hTρ) (hf.congr_fun src measurableSet_ball)
      (weakPoisson_congr (fun _ _ => rfl) src eqn)
  have val : EqOn (fun z => U.lowerPart U.q true (P.value U.q P.component ([],false)) z -
      primitive (centreCharge M c) (twoHoleKappa (centreCharge M c) (U.q + 1)) D z)
        P.primitiveRemainder (ball 0 T) := by
    intro z hz
    simp only [primitiveRemainder_eq, primitive, ← on hz]
  have src' : EqOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      (fun z => U.lowerPart U.q true (P.value U.q P.component ([],false)) z -
        primitive (centreCharge M c) (twoHoleKappa (centreCharge M c) (U.q + 1)) D z)
          (subtractedSource (centreCharge M c) (centreCharge M U.nucleus)
            (twoHoleKappa (centreCharge M c) (U.q + 1)) g D h P.dipole)
              (directionalSource (centreCharge M U.nucleus) P.dipole))
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus) P.primitiveRemainder
        (subtractedSource (centreCharge M c) (centreCharge M U.nucleus)
          (twoHoleKappa (centreCharge M c) (U.q + 1)) g D h P.dipole) P.axialSource)
      (ball 0 T) := by
    intro z hz
    simp only [combinedSource, ← val hz, directionalSource, axialSource]
  exact P.primitiveRemainder_not_weakPoisson hT hTc (hf'.congr_fun src' measurableSet_ball)
    (subtractedSource_small hκ cD D0 lim hg) (weakPoisson_congr val src' eqn')

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
