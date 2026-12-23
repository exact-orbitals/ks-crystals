module

public import ThermalCrystals.Ground.RadialLiftSmooth
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Energies of the radial lift

For `g : ℝ³ → H` smooth with compact support, the radial function `X ↦ |X|⁻ᵈ [g]_{d,α}(|X|)` on
`ℝ^{2d+3}` is smooth with compact support (`test_radialLift`), its Laplacian is the lift of the
Laplacian of `g` (`lap_radialLift`), and each derivative energy of the lift is bounded by the same
energy of `g` (`exists_radialLift_wordEnergy`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology MvPolynomial
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.RadialLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] InnerProductSpace.complexToReal

variable (d : ℕ) (α : Fin (2 * d + 1)) {g : Phys → H}

/-- The radial lift of the angular coefficient of degree `d` and index `α`. -/
def radialLift (g : Phys → H) (X : MixedSobolev.PartialWaveSpace d) : H :=
  if X = 0 then (d.factorial : ℝ)⁻¹ • iteratedDeriv d (angCoeff ⟨d, α⟩ g) 0
  else (‖X‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ g ‖X‖

omit [CompleteSpace H] in
theorem radialLift_of_ne {X : MixedSobolev.PartialWaveSpace d} (hX : X ≠ 0) :
    radialLift d α g X = (‖X‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ g ‖X‖ := ite_eq_right hX

omit [CompleteSpace H] in
theorem radialLift_radial (X Y : MixedSobolev.PartialWaveSpace d) (h : ‖X‖ = ‖Y‖) :
    radialLift d α g X = radialLift d α g Y := by
  have z : X = 0 ↔ Y = 0 := by rw [← norm_eq_zero, h, norm_eq_zero]
  simp only [radialLift, z, h]

theorem iteratedDeriv_monomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i m : ℕ)
    (c : E) : iteratedDeriv i (fun r : ℝ => r ^ m • c) 0 =
      if i = m then (m.factorial : ℝ) • c else 0 := by
  have h := iteratedDeriv_smul_const (n := i) (x := (0:ℝ)) (f := fun r : ℝ => r ^ m)
    (by fun_prop) c
  rw [h, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

theorem contDiff_radialLift (hg : Test g) : ContDiff ℝ ∞ (radialLift d α g) := by
  refine contDiff_infty.2 fun p => ?_
  set a := angCoeff (H := H) ⟨d, α⟩ g with ha
  have smooth : ContDiff ℝ ∞ a := contDiff_angCoeff _ hg
  let N := d + 2 * p + 2
  let c (m : ℕ) : H := (m.factorial : ℝ)⁻¹ • iteratedDeriv m a 0
  let P : ℝ → H := fun r => ∑ m ∈ Finset.range (N + 1), r ^ m • c m
  have hP : ContDiff ℝ ∞ P := ContDiff.sum fun m _ => (contDiff_id.pow m).smul contDiff_const
  let ρ : ℝ → H := fun r => a r - P r
  have hρ : ContDiff ℝ ∞ ρ := smooth.sub hP
  have flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0 := by
    intro i hi
    have e : ρ = a - P := rfl
    have s : iteratedDeriv i P 0 = iteratedDeriv i a 0 := by
      rw [show P = fun r => ∑ m ∈ Finset.range (N + 1), r ^ m • c m from rfl,
        iteratedDeriv_fun_sum fun m _ => by fun_prop]
      simp only [iteratedDeriv_monomial]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]
      simp only [c, smul_smul]
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)), one_smul]
    rw [e, iteratedDeriv_sub (smooth.contDiffAt.of_le (by exact_mod_cast le_top))
      (hP.contDiffAt.of_le (by exact_mod_cast le_top)), s, sub_self]
  have vanish (m : ℕ) (hm : c m ≠ 0) : d ≤ m ∧ Even (m - d) := by
    have h : ¬(m < d ∨ (-1:ℝ) ^ m ≠ (-1:ℝ) ^ d) := by
      intro h
      apply hm
      simp only [c, ha]
      rw [iteratedDeriv_angCoeff_eq_zero ⟨d, α⟩ hg h, smul_zero]
    rw [not_or, not_lt, not_not] at h
    refine ⟨h.1, ?_⟩
    have e : (-1:ℝ) ^ m = (-1:ℝ) ^ (m - d) * (-1:ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel h.1]
    have one : (-1:ℝ) ^ (m - d) = 1 := by
      have hne : (-1:ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_right_cancel₀ hne (by rw [← e, h.2, one_mul])
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).1 one
  have formula : radialLift d α g = fun X : MixedSobolev.PartialWaveSpace d =>
      ∑ m ∈ Finset.range (N + 1), (‖X‖ ^ 2) ^ ((m - d) / 2) • c m +
        powerProfile ρ (-(d:ℝ) / 2) 0 (‖X‖ ^ 2) := by
    funext X
    by_cases hX : X = 0
    · subst hX
      rw [norm_zero, zero_pow two_ne_zero, powerProfile_zero, add_zero,
        Finset.sum_eq_single d]
      · simp [radialLift, c, ha]
      · intro m _ hmd
        by_cases hm : c m = 0
        · rw [hm, smul_zero]
        · obtain ⟨le, k, hk⟩ := vanish m hm
          rw [zero_pow (by omega), zero_smul]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · have hr : 0 < ‖X‖ := norm_pos_iff.2 hX
      have flatPart : powerProfile ρ (-(d:ℝ) / 2) 0 (‖X‖ ^ 2) = (‖X‖⁻¹ ^ d) • ρ ‖X‖ := by
        rw [powerProfile, ite_eq_left (by positivity), iteratedDeriv_zero, Real.sqrt_sq hr.le]
        congr 1
        rw [← Real.rpow_natCast ‖X‖ 2, ← Real.rpow_mul hr.le, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg hr.le]
        congr 1
        push_cast
        ring
      have polyPart : ∑ m ∈ Finset.range (N + 1), (‖X‖ ^ 2) ^ ((m - d) / 2) • c m =
          (‖X‖⁻¹ ^ d) • P ‖X‖ := by
        simp only [P, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : c m = 0
        · simp [hm]
        obtain ⟨le, k, hk⟩ := vanish m hm
        congr 1
        rw [← pow_mul, show 2 * ((m - d) / 2) = m - d by omega, inv_pow,
          pow_sub₀ _ hr.ne' le, mul_comm]
      rw [radialLift_of_ne d α hX, flatPart, polyPart, ← smul_add]
      simp only [ρ, add_sub_cancel]
      rfl
  rw [formula]
  refine (ContDiff.sum fun m _ => ?_).add ?_
  · exact ((contDiff_norm_sq ℝ).pow _).smul contDiff_const
  · have e : (p:ℝ) < -(d:ℝ) / 2 + ((N:ℝ) + 1 - (0:ℕ)) / 2 := by
      simp only [N]
      push_cast
      linarith
    exact (contDiff_powerProfile hρ flat p _ 0 (by omega) e).comp (contDiff_norm_sq ℝ)

theorem test_radialLift (hg : Test g) : Test (radialLift d α g) := by
  refine ⟨contDiff_radialLift d α hg, ?_⟩
  obtain ⟨R, hR⟩ := hg.compact.isBounded.subset_closedBall 0
  have far (x : Phys) (hx : max R 0 < ‖x‖) : g x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    exact absurd hx (not_lt.2 (this.trans (le_max_left _ _)))
  refine HasCompactSupport.intro (isCompact_closedBall (0 : MixedSobolev.PartialWaveSpace d) (max R 0))
    fun X hX => ?_
  rw [mem_closedBall_zero_iff, not_le] at hX
  have h0 : X ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (le_max_right _ _) hX)
  rw [radialLift_of_ne d α h0, angCoeff_eq_zero_of_far _ far
      (by rwa [abs_of_nonneg (norm_nonneg _)]),
    smul_zero]

/-! ## Polar coordinates on the two spaces -/

/-- The surface area of the unit sphere of `ℝ^{2d+3}`. -/
def area : ℝ := (2 * d + 3 : ℕ) * volume.real (ball (0 : MixedSobolev.PartialWaveSpace d) 1)

theorem area_nonneg : 0 ≤ area d := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem integral_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ X : MixedSobolev.PartialWaveSpace d, f ‖X‖ = area d • ∫ r in Ioi (0 : ℝ), r ^ (2 * d + 2) • f r := by
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, area,
    show 2 * d + 3 - 1 = 2 * d + 2 by omega, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- The first three coordinates of `ℝ^{2d+3}`. -/
def embed3 : Phys →L[ℝ] MixedSobolev.PartialWaveSpace d :=
  ∑ j : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
    (EuclideanSpace.single (Fin.castLE (by omega : 3 ≤ 2 * d + 3) j) (1:ℝ))

theorem norm_embed3 (x : Phys) : ‖embed3 d x‖ = ‖x‖ := by
  let e : Fin 3 → MixedSobolev.PartialWaveSpace d := fun j =>
    EuclideanSpace.single (Fin.castLE (by omega : 3 ≤ 2 * d + 3) j) (1:ℝ)
  have on : Orthonormal ℝ e :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (2 * d + 3))).comp _
      (Fin.castLE_injective _)
  have h : ‖embed3 d x‖ ^ 2 = ‖x‖ ^ 2 := by
    have v : embed3 d x = ∑ j, x j • e j := by simp [embed3, e]
    rw [v, ← real_inner_self_eq_norm_sq, on.inner_sum, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The pairing with a radial function on `ℝ^{2d+3}` is a pairing with a solid harmonic on `ℝ³`. -/
theorem integral_inner_radialLift (hg : Test g) {D : MixedSobolev.PartialWaveSpace d → H} (hD : Test D)
    (rad : ∀ X Y : MixedSobolev.PartialWaveSpace d, ‖X‖ = ‖Y‖ → D X = D Y) :
    ∫ X, ⟪D X, radialLift d α g X⟫_ℝ =
      area d * ∫ x : Phys, ⟪Yk ⟨d, α⟩ x • D (embed3 d x), g x⟫_ℝ := by
  let e : MixedSobolev.PartialWaveSpace d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let δ : ℝ → H := fun r => D (r • e)
  have hD' : ∀ X, D X = δ ‖X‖ := fun X => congrFun (radial_profile hD.smooth rad he).2 X
  have lhs : ∫ X, ⟪D X, radialLift d α g X⟫_ℝ =
      area d * ∫ r in Ioi (0 : ℝ), r ^ (d + 2) * ⟪δ r, angCoeff ⟨d, α⟩ g r⟫_ℝ := by
    have h : (fun X => ⟪D X, radialLift d α g X⟫_ℝ) =ᵐ[volume] fun X : MixedSobolev.PartialWaveSpace d =>
        (fun r : ℝ => ⟪δ r, (r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r⟫_ℝ) ‖X‖ := by
      filter_upwards [volume.ae_ne (0 : MixedSobolev.PartialWaveSpace d)] with X hX
      rw [radialLift_of_ne d α hX, hD']
    rw [integral_congr_ae h,
      integral_radial d (fun r : ℝ => ⟪δ r, (r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r⟫_ℝ), smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [inner_smul_right, smul_eq_mul]
    rw [show 2 * d + 2 = (d + 2) + d by omega, pow_add, inv_pow]
    field_simp
  have rhs : ∫ x : Phys, ⟪Yk ⟨d, α⟩ x • D (embed3 d x), g x⟫_ℝ =
      ∫ r in Ioi (0 : ℝ), r ^ (d + 2) * ⟪δ r, angCoeff ⟨d, α⟩ g r⟫_ℝ := by
    have cont : Continuous fun x : Phys => Yk ⟨d, α⟩ x • D (embed3 d x) :=
      (continuous_Yk _).smul (hD.smooth.continuous.comp (embed3 d).continuous)
    have i : Integrable (fun x : Phys => ⟪Yk ⟨d, α⟩ x • D (embed3 d x), g x⟫_ℝ) := by
      refine (cont.inner hg.smooth.continuous).integrable_of_hasCompactSupport ?_
      refine hg.compact.mono fun x hx h => hx ?_
      simp [h]
    rw [integral_polar i]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have point (u : sphere (0 : Phys) 1) :
        ⟪Yk ⟨d, α⟩ (r • (u : Phys)) • D (embed3 d (r • (u : Phys))), g (r • (u : Phys))⟫_ℝ =
          r ^ d * ⟪δ r, Yk ⟨d, α⟩ u • g (r • (u : Phys))⟫_ℝ := by
      have y : Yk ⟨d, α⟩ (r • (u : Phys)) = r ^ d * Yk ⟨d, α⟩ u := sphHarm_smul _ _ _ _
      have n : ‖embed3 d (r • (u : Phys))‖ = r := by
        rw [norm_embed3, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs,
          abs_of_pos hr]
      rw [y, hD', n, real_inner_smul_left, real_inner_smul_right]
      ring
    have ci : Integrable (fun u : sphere (0 : Phys) 1 => Yk ⟨d, α⟩ u • g (r • (u : Phys)))
        sphMeasure := integrable_sphere ((continuous_Yk_sphere _).smul
      (hg.smooth.continuous.comp (continuous_subtype_val.const_smul r)))
    simp only [point, smul_eq_mul]
    rw [integral_const_mul, integral_inner ci, pow_add, angCoeff]
    ring
  rw [lhs, rhs]

/-! ## The Laplacian -/

omit [CompleteSpace H] in
theorem lap_smul_scalar {S : Phys → ℝ} {θ : Phys → H} (hS : ContDiff ℝ ∞ S)
    (hθ : ContDiff ℝ ∞ θ) (x : Phys) :
    lap (fun y => S y • θ y) x = lap S x • θ x +
      (2:ℝ) • ∑ k, partialD k S x • partialD k θ x + S x • lap θ x := by
  have first (k : Fin 3) : partialD k (fun y => S y • θ y) =
      fun y => partialD k S y • θ y + S y • partialD k θ y := by
    funext y
    unfold partialD
    rw [fderiv_fun_smul (hS.differentiable (by simp) y) (hθ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [add_comm]
  have second (k : Fin 3) : partialD k (partialD k (fun y => S y • θ y)) x =
      partialD k (partialD k S) x • θ x + (2:ℝ) • (partialD k S x • partialD k θ x) +
        S x • partialD k (partialD k θ) x := by
    have dS := contDiff_partialD hS k
    have dθ := contDiff_partialD hθ k
    have h1 := (dS.differentiable (by simp) x).hasFDerivAt.smul
      (hθ.differentiable (by simp) x).hasFDerivAt
    have h2 := (hS.differentiable (by simp) x).hasFDerivAt.smul
      (dθ.differentiable (by simp) x).hasFDerivAt
    rw [first]
    change fderiv ℝ (partialD k S • θ + S • partialD k θ) x _ = _
    rw [(h1.add h2).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      partialD]
    module
  unfold lap
  rw [Finset.sum_congr rfl fun k _ => second k]
  simp only [Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]

omit [CompleteSpace H] in
theorem lap_solid_radial {D : MixedSobolev.PartialWaveSpace d → H} (hD : ContDiff ℝ ∞ D)
    (rad : ∀ X Y : MixedSobolev.PartialWaveSpace d, ‖X‖ = ‖Y‖ → D X = D Y) {x : Phys} (hx : x ≠ 0) :
    lap (fun y => Yk ⟨d, α⟩ y • D (embed3 d y)) x = Yk ⟨d, α⟩ x • lap D (embed3 d x) := by
  let e : MixedSobolev.PartialWaveSpace d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let δ : ℝ → H := fun r => D (r • e)
  obtain ⟨hδ, eD⟩ := radial_profile hD rad he
  have hX : embed3 d x ≠ 0 := by
    rwa [← norm_ne_zero_iff, norm_embed3, norm_ne_zero_iff]
  have eθ : (fun y : Phys => D (embed3 d y)) = fun y => δ ‖y‖ := by
    funext y
    rw [congrFun eD (embed3 d y), norm_embed3]
  have hS : ContDiff ℝ ∞ (Yk ⟨d, α⟩) := contDiff_peval (sphHarmPoly d α)
  have hθ : ContDiff ℝ ∞ fun y : Phys => D (embed3 d y) := hD.comp (embed3 d).contDiff
  have harmonic : lap (Yk ⟨d, α⟩) x = 0 := AxisBootstrap.sum_fderiv2_sphHarm (d := d) α x
  have euler : ∑ k, x k * partialD k (Yk ⟨d, α⟩) x = d * Yk ⟨d, α⟩ x :=
    AxisBootstrap.sum_coord_fderiv_sphHarm (d := d) α x
  have cross : ∑ k, partialD k (Yk ⟨d, α⟩) x • partialD k (fun y : Phys => D (embed3 d y)) x =
      ((d:ℝ) * Yk ⟨d, α⟩ x / ‖x‖) • deriv δ ‖x‖ := by
    have h (k : Fin 3) : partialD k (Yk ⟨d, α⟩) x • partialD k (fun y : Phys => D (embed3 d y)) x =
        (x k * partialD k (Yk ⟨d, α⟩) x / ‖x‖) • deriv δ ‖x‖ := by
      rw [eθ, partialD_radial hδ hx, smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_smul, ← Finset.sum_div, euler]
  have big : lap D (embed3 d x) = deriv (deriv δ) ‖x‖ +
      ((((2 * d + 3 : ℕ) : ℝ) - 1) / ‖x‖) • deriv δ ‖x‖ := by
    conv_lhs => rw [eD]
    rw [lap_radial hδ hX, norm_embed3]
  have small : lap (fun y : Phys => D (embed3 d y)) x = deriv (deriv δ) ‖x‖ +
      ((((3 : ℕ) : ℝ) - 1) / ‖x‖) • deriv δ ‖x‖ := by
    rw [eθ, lap_radial hδ hx]
  rw [lap_smul_scalar hS hθ, harmonic, zero_smul, zero_add, cross, small, big]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  match_scalars <;> field_simp; ring

omit [CompleteSpace H] in
theorem lap_radial_of_radial {D : MixedSobolev.PartialWaveSpace d → H} (hD : ContDiff ℝ ∞ D)
    (rad : ∀ X Y : MixedSobolev.PartialWaveSpace d, ‖X‖ = ‖Y‖ → D X = D Y) (X Y : MixedSobolev.PartialWaveSpace d)
    (h : ‖X‖ = ‖Y‖) : lap D X = lap D Y := by
  by_cases hX : X = 0
  · have hY : Y = 0 := by rw [← norm_eq_zero, ← h, hX, norm_zero]
    rw [hX, hY]
  have hY : Y ≠ 0 := by rwa [← norm_ne_zero_iff, ← h, norm_ne_zero_iff]
  let e : MixedSobolev.PartialWaveSpace d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨hδ, eD⟩ := radial_profile hD rad he
  rw [eD, lap_radial hδ hX, lap_radial hδ hY, h]

/-- The lift intertwines the Laplacians. -/
theorem lap_radialLift (hg : Test g) : lap (radialLift d α g) = radialLift d α (lap g) := by
  have U := test_radialLift d α hg
  have V := test_radialLift d α hg.lap
  set D : MixedSobolev.PartialWaveSpace d → H := fun X =>
    radialLift d α (lap g) X - lap (radialLift d α g) X with hDdef
  have hD : Test D := V.sub U.lap
  have rad (X Y : MixedSobolev.PartialWaveSpace d) (h : ‖X‖ = ‖Y‖) : D X = D Y := by
    simp only [hDdef]
    rw [radialLift_radial d α X Y h,
      lap_radial_of_radial d U.smooth (radialLift_radial d α) X Y h]
  have radL := lap_radial_of_radial d hD.smooth rad
  have same : ∫ X, ⟪D X, lap (radialLift d α g) X⟫_ℝ =
      ∫ X, ⟪D X, radialLift d α (lap g) X⟫_ℝ := by
    let S : Phys → H := fun x => Yk ⟨d, α⟩ x • D (embed3 d x)
    have hS : ContDiff ℝ ∞ S :=
      (contDiff_peval (sphHarmPoly d α)).smul (hD.smooth.comp (embed3 d).contDiff)
    have Sc : HasCompactSupport S := by
      obtain ⟨R, hR⟩ := hD.compact.isBounded.subset_closedBall 0
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) R) fun x hx => ?_
      have : D (embed3 d x) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        have := hR h
        rwa [mem_closedBall_zero_iff, norm_embed3, ← mem_closedBall_zero_iff] at this
      simp only [S, this, smul_zero]
    have TS : Test S := ⟨hS, Sc⟩
    rw [integral_inner_lap hD U, integral_inner_radialLift d α hg hD.lap radL,
      integral_inner_radialLift d α hg.lap hD rad, integral_inner_lap TS hg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Phys)] with x hx
    rw [show lap S x = _ from lap_solid_radial d α hD.smooth rad hx]
  have zero : ∫ X, ‖D X‖ ^ 2 = 0 := by
    have i1 := hD.integrable_inner V
    have i2 := hD.integrable_inner U.lap
    have e : (fun X => ‖D X‖ ^ 2) = fun X => ⟪D X, radialLift d α (lap g) X⟫_ℝ -
        ⟪D X, lap (radialLift d α g) X⟫_ℝ := by
      funext X
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
    rw [e, integral_sub i1 i2, same, sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hD.integrable_sq).1 zero
  have D0 : D = 0 := by
    refine (hD.smooth.continuous.ae_eq_iff_eq volume continuous_zero).1 ?_
    filter_upwards [ae] with X hX
    simpa using hX
  funext X
  have h := congrFun D0 X
  rw [Pi.zero_apply] at h
  exact (sub_eq_zero.1 h).symm

theorem iterate_lap_radialLift (hg : Test g) (m : ℕ) :
    lap^[m] (radialLift d α g) = radialLift d α (lap^[m] g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [lap_radialLift d α hg, ih hg.lap]

/-! ## Bounds -/

theorem sq_norm_integral_Yk_le (k : SphIdx) {f : sphere (0 : Phys) 1 → H} (hf : Continuous f) :
    ‖∫ u : sphere (0 : Phys) 1, Yk k u • f u ∂sphMeasure‖ ^ 2 ≤ ∫ u, ‖f u‖ ^ 2 ∂sphMeasure := by
  have mem : MemLp f 2 sphMeasure :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := bessel_sphere {k} mem
  rw [Finset.sum_singleton] at h
  refine h.trans (le_of_eq ?_)
  have e := lintegral_enorm_sq_eq mem
  have i : Integrable (fun u => ‖f u‖ ^ 2) sphMeasure := mem.integrable_norm_pow (by norm_num)
  have e2 : ∫⁻ u, ‖f u‖ₑ ^ 2 ∂sphMeasure = ENNReal.ofReal (∫ u, ‖f u‖ ^ 2 ∂sphMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun u => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).1 (e.symm.trans e2)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- `r² ∫_{S²} ‖f(ru)‖²` is integrable on the half line, with integral `∫ ‖f‖²`. -/
theorem integral_shells {f : Phys → H} (hf : Continuous f) (hc : HasCompactSupport f) :
    IntegrableOn (fun r : ℝ => r ^ 2 * ∫ u : sphere (0 : Phys) 1, ‖f (r • (u : Phys))‖ ^ 2
      ∂sphMeasure) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ u : sphere (0 : Phys) 1, ‖f (r • (u : Phys))‖ ^ 2 ∂sphMeasure =
      ∫ x, ‖f x‖ ^ 2 := by
  have i : Integrable (fun x => ‖f x‖ ^ 2) :=
    (hf.memLp_of_hasCompactSupport hc (p := 2)).integrable_norm_pow (by norm_num)
  have cont : Continuous fun r : ℝ => ∫ u : sphere (0 : Phys) 1, ‖f (r • (u : Phys))‖ ^ 2
      ∂sphMeasure := by
    have h : Continuous fun p : ℝ × sphere (0 : Phys) 1 => ‖f (p.1 • (p.2 : Phys))‖ ^ 2 :=
      (hf.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).norm.pow 2
    have := continuous_parametric_integral_of_continuous (μ := sphMeasure)
      (f := fun (r : ℝ) (u : sphere (0 : Phys) 1) => ‖f (r • (u : Phys))‖ ^ 2) h isCompact_univ
    simpa only [Measure.restrict_univ] using this
  constructor
  · obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    have supp : HasCompactSupport fun r : ℝ => r ^ 2 * ∫ u : sphere (0 : Phys) 1,
        ‖f (r • (u : Phys))‖ ^ 2 ∂sphMeasure := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (max R 0)) fun r hr => ?_
      rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hr
      have z (u : sphere (0 : Phys) 1) : f (r • (u : Phys)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have := hR h
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_eq_abs] at this
        exact absurd hr (not_lt.2 (this.trans (le_max_left _ _)))
      simp [z]
    exact (((continuous_id.pow 2).mul cont).integrable_of_hasCompactSupport supp).integrableOn
  · rw [integral_polar i]
    rfl

theorem integral_sq_radialLift_le (hg : Test g) :
    ∫ X, ‖radialLift d α g X‖ ^ 2 ≤ area d * ∫ x, ‖g x‖ ^ 2 := by
  have h : (fun X => ‖radialLift d α g X‖ ^ 2) =ᵐ[volume] fun X : MixedSobolev.PartialWaveSpace d =>
      (fun r : ℝ => ‖(r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r‖ ^ 2) ‖X‖ := by
    filter_upwards [volume.ae_ne (0 : MixedSobolev.PartialWaveSpace d)] with X hX
    rw [radialLift_of_ne d α hX]
  rw [integral_congr_ae h,
    integral_radial d (fun r : ℝ => ‖(r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r‖ ^ 2), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (area_nonneg d)
  obtain ⟨i, e⟩ := integral_shells hg.smooth.continuous hg.compact
  rw [← e]
  refine integral_mono_of_nonneg ?_ i ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact smul_nonneg (by positivity) (sq_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have eq : r ^ (2 * d + 2) • ‖(r⁻¹ ^ d) • angCoeff ⟨d, α⟩ g r‖ ^ 2 =
        r ^ 2 * ‖angCoeff ⟨d, α⟩ g r‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), smul_eq_mul, mul_pow,
        show 2 * d + 2 = d * 2 + 2 by ring, pow_add, pow_mul, inv_pow]
      field_simp
    rw [eq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sq_norm_integral_Yk_le _ (hg.smooth.continuous.comp
      (continuous_subtype_val.const_smul r))

omit [CompleteSpace H] in
theorem hasWeakGradient_of_test [TopologicalSpace.SeparableSpace H] (hg : Test g) :
    HasHilbertWeakGradient g (fun j => partialD j g) :=
  hasHilbertWeakGradientN_three_iff.1 fun φ hφ hc v => by
    have dφ := hφ.differentiable (by simp)
    have dg := hg.smooth.differentiable (by simp)
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := φ) (g := g) (v := v) ?_ ?_ ?_ (fun x _ => dφ x) (fun x _ => dg x)
    · have e : (fun x => φ x • fderiv ℝ g x v) = fun x => φ x • ∑ j, v j • partialD j g x := by
        funext x
        congr 1
        conv_lhs => rw [show v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1:ℝ) from by
          conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
          simp]
        simp [partialD, map_sum, map_smul]
      rw [← e, h, neg_neg]
    · have c : Continuous fun x => fderiv ℝ φ x v :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (c.smul hg.smooth.continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).smul_right)
    · have c : Continuous fun x => fderiv ℝ g x v :=
        (hg.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hφ.continuous.smul c).integrable_of_hasCompactSupport hc.smul_right
    · exact (hφ.continuous.smul hg.smooth.continuous).integrable_of_hasCompactSupport hc.smul_right

theorem wordEnergy_one_radialLift (hg : Test g) :
    wordEnergy 1 (radialLift d α g) = area d * ∫ r in Ioi (0 : ℝ),
      ‖r • deriv (angCoeff ⟨d, α⟩ g) r - (d:ℝ) • angCoeff ⟨d, α⟩ g r‖ ^ 2 := by
  have U := test_radialLift d α hg
  let e : MixedSobolev.PartialWaveSpace d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨hφ, eU⟩ := radial_profile U.smooth (radialLift_radial d α) he
  set φ : ℝ → H := fun r => radialLift d α g (r • e) with hφdef
  set a := angCoeff (H := H) ⟨d, α⟩ g with ha
  have smooth : ContDiff ℝ ∞ a := contDiff_angCoeff _ hg
  have grad : (fun X => ∑ k, ‖partialD k (radialLift d α g) X‖ ^ 2) =ᵐ[volume]
      fun X : MixedSobolev.PartialWaveSpace d => (fun r : ℝ => ‖deriv φ r‖ ^ 2) ‖X‖ := by
    filter_upwards [volume.ae_ne (0 : MixedSobolev.PartialWaveSpace d)] with X hX
    have hr : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
    have h (k : Fin (2 * d + 3)) : ‖partialD k (radialLift d α g) X‖ ^ 2 =
        X k ^ 2 / ‖X‖ ^ 2 * ‖deriv φ ‖X‖‖ ^ 2 := by
      conv_lhs => rw [eU]
      rw [partialD_radial hφ hX, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_mul, ← Finset.sum_div, sum_sq_coord,
      div_self (pow_ne_zero 2 hr), one_mul]
  have total : wordEnergy 1 (radialLift d α g) =
      area d * ∫ r in Ioi (0 : ℝ), r ^ (2 * d + 2) • ‖deriv φ r‖ ^ 2 := by
    change ∑ k, ∫ X, ‖partialD k (radialLift d α g) X‖ ^ 2 = _
    rw [← integral_finsetSum _ fun k _ => (U.partialD k).integrable_sq, integral_congr_ae grad,
      integral_radial d (fun r : ℝ => ‖deriv φ r‖ ^ 2), smul_eq_mul]
  have value (r : ℝ) (hr : 0 < r) : φ r = (r⁻¹ ^ d) • a r := by
    have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have h0 : r • e ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact hr.ne'
    simp only [hφdef]
    rw [radialLift_of_ne d α h0, hn]
  rw [total]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have near : φ =ᶠ[𝓝 r] fun s => (s⁻¹ ^ d) • a s := by
    filter_upwards [isOpen_Ioi.mem_nhds (show r ∈ Ioi (0:ℝ) from hr)] with s hs
    exact value s hs
  have hd : HasDerivAt (fun s => (s⁻¹ ^ d) • a s)
      ((r⁻¹ ^ d) • deriv a r + ((d:ℝ) * r⁻¹ ^ (d - 1) * -(r ^ 2)⁻¹) • a r) r :=
    ((hasDerivAt_inv hr.ne').pow d).smul (smooth.differentiable (by simp) r).hasDerivAt
  have key : r ^ (d + 1) • ((r⁻¹ ^ d) • deriv a r +
      ((d:ℝ) * r⁻¹ ^ (d - 1) * -(r ^ 2)⁻¹) • a r) = r • deriv a r - (d:ℝ) • a r := by
    have c1 : r ^ (d + 1) * r⁻¹ ^ d = r := by
      rw [pow_succ, inv_pow]
      field_simp
    have c2 : r ^ (d + 1) * ((d:ℝ) * r⁻¹ ^ (d - 1) * -(r ^ 2)⁻¹) = -(d:ℝ) := by
      rcases Nat.eq_zero_or_pos d with h0 | hd0
      · simp [h0]
      have s : r ^ (d + 1) = r ^ (d - 1) * r ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [s, inv_pow]
      field_simp
    rw [smul_add, smul_smul, smul_smul, c1, c2, neg_smul, sub_eq_add_neg]
  have sq : r ^ (2 * d + 2) • ‖deriv φ r‖ ^ 2 = ‖r • deriv a r - (d:ℝ) • a r‖ ^ 2 := by
    rw [near.deriv_eq, hd.deriv, ← key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      smul_eq_mul, mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 by ring]
  exact sq

theorem sq_norm_deriv_angCoeff_le (k : SphIdx) (hg : Test g) (r : ℝ) :
    ‖deriv (angCoeff k g) r‖ ^ 2 ≤ ∑ j : Fin 3,
      ∫ u : sphere (0 : Phys) 1, ‖partialD j g (r • (u : Phys))‖ ^ 2 ∂sphMeasure := by
  have h1 : deriv (angCoeff k g) r =
      ∫ u : sphere (0 : Phys) 1, Yk k u • fderiv ℝ g (r • (u : Phys)) u ∂sphMeasure := by
    rw [← iteratedDeriv_one, iteratedDeriv_angCoeff _ hg]
    simp only [coeffDeriv, iteratedFDeriv_one_apply]
  have cont : Continuous fun u : sphere (0 : Phys) 1 => fderiv ℝ g (r • (u : Phys)) u :=
    ((hg.smooth.continuous_fderiv (by simp)).comp
      (continuous_subtype_val.const_smul r)).clm_apply continuous_subtype_val
  have cj (j : Fin 3) : Continuous fun u : sphere (0 : Phys) 1 =>
      ‖partialD j g (r • (u : Phys))‖ ^ 2 :=
    (((hg.partialD j).smooth.continuous.comp
      (continuous_subtype_val.const_smul r)).norm).pow 2
  rw [h1]
  refine (sq_norm_integral_Yk_le _ cont).trans ?_
  rw [← integral_finsetSum _ fun j _ => integrable_sphere (cj j)]
  refine integral_mono (integrable_sphere (cont.norm.pow 2))
    (integrable_finsetSum _ fun j _ => integrable_sphere (cj j)) fun u => ?_
  have expand : fderiv ℝ g (r • (u : Phys)) (u : Phys) =
      ∑ j : Fin 3, (u : Phys) j • partialD j g (r • (u : Phys)) := by
    conv_lhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u : Phys)]
    simp [partialD, map_sum, map_smul]
  have n1 : ∑ j : Fin 3, (u : Phys) j ^ 2 = 1 := by
    rw [sum_sq_coord, norm_eq_of_mem_sphere u, one_pow]
  change ‖fderiv ℝ g (r • (u : Phys)) u‖ ^ 2 ≤ _
  rw [expand]
  have t : ‖∑ j : Fin 3, (u : Phys) j • partialD j g (r • (u : Phys))‖ ≤
      ∑ j : Fin 3, |(u : Phys) j| * ‖partialD j g (r • (u : Phys))‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_smul, Real.norm_eq_abs])
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  simp only [sq_abs, n1, one_mul]

theorem integral_sq_angCoeff_le [TopologicalSpace.SeparableSpace H] (k : SphIdx) (hg : Test g) :
    IntegrableOn (fun r => ‖angCoeff k g r‖ ^ 2) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), ‖angCoeff k g r‖ ^ 2 ≤ 4 * wordEnergy 1 g := by
  have weak := hasWeakGradient_of_test hg
  have H1 := hardy_hilbert_integrable (0 : Phys) hg.memLp
    (fun j => (hg.partialD j).memLp) weak
  have H2 := hardy_hilbert_integral (0 : Phys) hg.memLp (fun j => (hg.partialD j).memLp) weak
  simp only [sub_zero] at H1 H2
  have E : ∫ x, ∑ j, ‖partialD j g x‖ ^ 2 = wordEnergy 1 g := by
    rw [integral_finsetSum _ fun j _ => (hg.partialD j).integrable_sq]
    rfl
  rw [E] at H2
  have P := integral_polar H1
  have smooth := contDiff_angCoeff k hg
  set a := angCoeff (H := H) k g with ha
  set M : ℝ → ℝ := fun r => ∫ u : sphere (0 : Phys) 1, ‖g (r • (u : Phys))‖ ^ 2 ∂sphMeasure
    with hM
  have shell : ∀ r ∈ Ioi (0:ℝ), r ^ 2 • (∫ u : sphere (0 : Phys) 1,
      ‖g (r • (u : Phys))‖ ^ 2 / ‖r • (u : Phys)‖ ^ 2 ∂sphMeasure) = M r := by
    intro r (hr : 0 < r)
    have n (u : sphere (0 : Phys) 1) : ‖r • (u : Phys)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    simp only [n, smul_eq_mul, hM]
    rw [integral_div]
    field_simp
  have contM : Continuous M := by
    have h : Continuous fun p : ℝ × sphere (0 : Phys) 1 => ‖g (p.1 • (p.2 : Phys))‖ ^ 2 :=
      (hg.smooth.continuous.comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).norm.pow 2
    have := continuous_parametric_integral_of_continuous (μ := sphMeasure)
      (f := fun (r : ℝ) (u : sphere (0 : Phys) 1) => ‖g (r • (u : Phys))‖ ^ 2) h isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have iM : IntegrableOn M (Ioi 0) := by
    obtain ⟨R, hR⟩ := hg.compact.isBounded.subset_closedBall 0
    have supp : HasCompactSupport M := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (max R 0)) fun r hr => ?_
      rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hr
      have z (u : sphere (0 : Phys) 1) : g (r • (u : Phys)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have := hR h
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_eq_abs] at this
        exact absurd hr (not_lt.2 (this.trans (le_max_left _ _)))
      simp [hM, z]
    exact (contM.integrable_of_hasCompactSupport supp).integrableOn
  have le : ∀ r, ‖a r‖ ^ 2 ≤ M r := fun r => by
    have c : Continuous fun u : sphere (0 : Phys) 1 => g (r • (u : Phys)) :=
      hg.smooth.continuous.comp (continuous_subtype_val.const_smul r)
    exact sq_norm_integral_Yk_le _ c
  have ia : IntegrableOn (fun r => ‖a r‖ ^ 2) (Ioi 0) :=
    iM.mono' ((smooth.continuous.norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact le r)
  refine ⟨ia, (integral_mono ia iM le).trans ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi shell, ← P]
  exact H2

theorem integral_sq_deriv_angCoeff_le (k : SphIdx) (hg : Test g) :
    IntegrableOn (fun r => r ^ 2 * ‖deriv (angCoeff k g) r‖ ^ 2) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ‖deriv (angCoeff k g) r‖ ^ 2 ≤ wordEnergy 1 g := by
  have I1 := fun j : Fin 3 => integral_shells (hg.partialD j).smooth.continuous
    (hg.partialD j).compact
  have smooth := contDiff_angCoeff k hg
  have dbound := sq_norm_deriv_angCoeff_le k hg
  set a := angCoeff (H := H) k g with ha
  have isum : IntegrableOn (fun r : ℝ => ∑ j : Fin 3, r ^ 2 *
      ∫ u : sphere (0 : Phys) 1, ‖partialD j g (r • (u : Phys))‖ ^ 2 ∂sphMeasure) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => (I1 j).1
  have le : ∀ r, r ^ 2 * ‖deriv a r‖ ^ 2 ≤ ∑ j : Fin 3, r ^ 2 *
      ∫ u : sphere (0 : Phys) 1, ‖partialD j g (r • (u : Phys))‖ ^ 2 ∂sphMeasure := fun r => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (dbound r) (sq_nonneg _)
  have i : IntegrableOn (fun r => r ^ 2 * ‖deriv a r‖ ^ 2) (Ioi 0) :=
    isum.mono' (((continuous_id.pow 2).mul
      ((smooth.continuous_deriv (by exact_mod_cast le_top)).norm.pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact le r)
  refine ⟨i, (integral_mono i isum le).trans_eq ?_⟩
  rw [integral_finsetSum _ fun j _ => (I1 j).1]
  exact Finset.sum_congr rfl fun j _ => (I1 j).2

theorem wordEnergy_one_radialLift_le [TopologicalSpace.SeparableSpace H] (hg : Test g) :
    wordEnergy 1 (radialLift d α g) ≤ area d * (2 + 8 * (d:ℝ) ^ 2) * wordEnergy 1 g := by
  have hardy := integral_sq_angCoeff_le ⟨d, α⟩ hg
  have ida := integral_sq_deriv_angCoeff_le ⟨d, α⟩ hg
  rw [wordEnergy_one_radialLift d α hg, mul_assoc]
  set a := angCoeff (H := H) ⟨d, α⟩ g with ha
  refine mul_le_mul_of_nonneg_left ?_ (area_nonneg d)
  have i2 : IntegrableOn (fun r => 2 * (r ^ 2 * ‖deriv a r‖ ^ 2) + 2 * (d:ℝ) ^ 2 * ‖a r‖ ^ 2)
      (Ioi 0) := (ida.1.const_mul _).add (hardy.1.const_mul _)
  have step : ∫ r in Ioi (0 : ℝ), ‖r • deriv a r - (d:ℝ) • a r‖ ^ 2 ≤
      ∫ r in Ioi (0 : ℝ), (2 * (r ^ 2 * ‖deriv a r‖ ^ 2) + 2 * (d:ℝ) ^ 2 * ‖a r‖ ^ 2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have t := norm_sub_le (r • deriv a r) ((d:ℝ) • a r)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_nonneg (Nat.cast_nonneg d)] at t
    have := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith [sq_nonneg (r * ‖deriv a r‖ - (d:ℝ) * ‖a r‖)]
  refine step.trans ?_
  rw [integral_add (ida.1.const_mul _) (hardy.1.const_mul _), integral_const_mul,
    integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left ida.2 (by norm_num : (0:ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hardy.2 (show (0:ℝ) ≤ 2 * (d:ℝ) ^ 2 by positivity)
  nlinarith

/-- Every derivative energy of the lift is bounded by the energy of `g` of the same order. -/
theorem exists_radialLift_wordEnergy [TopologicalSpace.SeparableSpace H] (j : ℕ) (hg : Test g) :
    wordEnergy j (radialLift d α g) ≤
      area d * (2 + 8 * (d:ℝ) ^ 2) * 3 ^ (j / 2) * wordEnergy j g := by
  have nonneg (i : ℕ) {m : ℕ} (V : EuclideanSpace ℝ (Fin m) → H) : 0 ≤ wordEnergy i V := by
    induction i generalizing V with
    | zero => exact integral_nonneg fun _ => sq_nonneg _
    | succ i ih => exact Finset.sum_nonneg fun k _ => ih _
  have one : (1:ℝ) ≤ 2 + 8 * (d:ℝ) ^ 2 := by nlinarith [sq_nonneg (d:ℝ)]
  have U := test_radialLift d α hg
  have A := area_nonneg d
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [show 2 * m / 2 = m by omega, wordEnergy_two_mul U, iterate_lap_radialLift d α hg]
    refine (integral_sq_radialLift_le d α (hg.iterate_lap m)).trans ?_
    have h := integral_sq_iterate_lap_le hg m
    rw [Nat.cast_ofNat] at h
    calc area d * ∫ x, ‖lap^[m] g x‖ ^ 2
        ≤ area d * (3 ^ m * wordEnergy (2 * m) g) := mul_le_mul_of_nonneg_left h A
      _ ≤ area d * (2 + 8 * (d:ℝ) ^ 2) * 3 ^ m * wordEnergy (2 * m) g := by
        have p : 0 ≤ area d * (3 ^ m * wordEnergy (2 * m) g) :=
          mul_nonneg A (mul_nonneg (by positivity) (nonneg _ g))
        have := mul_le_mul_of_nonneg_right one p
        nlinarith
  · rw [show (2 * m + 1) / 2 = m by omega, wordEnergy_two_mul_add_one U,
      iterate_lap_radialLift d α hg]
    refine (wordEnergy_one_radialLift_le d α (hg.iterate_lap m)).trans ?_
    have h : wordEnergy 1 (lap^[m] g) ≤ 3 ^ m * wordEnergy (2 * m + 1) g := by
      change ∑ k, ∫ x, ‖partialD k (lap^[m] g) x‖ ^ 2 ≤
        3 ^ m * ∑ k, wordEnergy (2 * m) (partialD k g)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [partialD_iterate_lap hg k]
      have h := integral_sq_iterate_lap_le (hg.partialD k) m
      rwa [Nat.cast_ofNat] at h
    rw [mul_assoc (area d * (2 + 8 * (d:ℝ) ^ 2))]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg A (by positivity))

end ThermalCrystals.Ground.RadialLift
