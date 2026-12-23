module

public import ThermalCrystals.Ground.AngularProjection

/-!
# Angular momentum on solid harmonics

`angMom a b p = X_a ∂_b p - X_b ∂_a p` is the angular-momentum operator `L_ab` on polynomials.
With the three components `angL j` (`L₀₁`, `L₀₂`, `L₁₂`):

* `sum_angL_sq`: `∑ⱼ Lⱼ² p = -d(d+1) p` for every solid harmonic `p` of degree `d`;
* `integral_angMom_mul`: `L_ab` is skew-adjoint on `L²(S²)` for homogeneous polynomials;
* `sum_integral_angL_mul_angL`: `∑ⱼ ∫ (Lⱼ q)(Lⱼ p) dσ = d(d+1) ∫ q p dσ` for `p` a solid harmonic
  of degree `d` and `q` homogeneous.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

/-- The angular-momentum operator `L_ab = X_a ∂_b - X_b ∂_a` on polynomials. -/
def angMom (a b : Fin 3) (p : Poly3) : Poly3 := X a * pderiv b p - X b * pderiv a p

/-- First indices of the three components `L₀₁, L₀₂, L₁₂`. -/
def angPairA : Fin 3 → Fin 3 := ![0, 0, 1]

/-- Second indices of the three components `L₀₁, L₀₂, L₁₂`. -/
def angPairB : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The angular-momentum component `j`: `L₀₁`, `L₀₂` or `L₁₂`. -/
def angL (j : Fin 3) (p : Poly3) : Poly3 := angMom (angPairA j) (angPairB j) p

theorem euler_three {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) :
    X 0 * pderiv 0 p + X 1 * pderiv 1 p + X 2 * pderiv 2 p = (d : Poly3) * p := by
  have h := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, nsmul_eq_mul] at h
  exact h

theorem euler_three_pderiv {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) (a : Fin 3) :
    X 0 * pderiv 0 (pderiv a p) + X 1 * pderiv 1 (pderiv a p) + X 2 * pderiv 2 (pderiv a p) =
      ((d : Poly3) - 1) * pderiv a p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [pderiv_eq_zero_of_isHomogeneous_zero hp]
  · rw [euler_three (hp.pderiv (i := a))]
    congr 1
    rw [Nat.cast_sub hd]
    simp

/-- **`∑ⱼ Lⱼ² = -d(d+1)` on solid harmonics of degree `d`.** -/
theorem sum_angL_sq {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) :
    ∑ j, angL j (angL j p) = -((d : Poly3) * ((d : Poly3) + 1)) * p := by
  obtain ⟨hh, hl⟩ := mem_harmSpace.1 hp
  have hE := euler_three hh
  have hE0 := euler_three_pderiv hh 0
  have hE1 := euler_three_pderiv hh 1
  have hE2 := euler_three_pderiv hh 2
  rw [polyLap_apply, Fin.sum_univ_three] at hl
  simp only [Fin.sum_univ_three, angL, angMom, angPairA, angPairB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sub,
    Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply, Fin.isValue] at *
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
    mul_one, mul_zero, add_zero] at *
  rw [pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1] at *
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 : Poly3) * hl - X 0 * hE0 - X 1 * hE1 -
    X 2 * hE2 - ((d : Poly3) + 1) * hE

theorem isHomogeneous_angMom (a b : Fin 3) {m : ℕ} {p : Poly3} (hp : p.IsHomogeneous m) :
    (angMom a b p).IsHomogeneous m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [angMom, pderiv_eq_zero_of_isHomogeneous_zero hp, mul_zero, sub_zero]
    exact isHomogeneous_zero _ _ _
  · have h1 (c e : Fin 3) : (X c * pderiv e p).IsHomogeneous m := by
      have := (isHomogeneous_X ℝ c).mul (hp.pderiv (i := e))
      rwa [show 1 + (m - 1) = m by omega] at this
    exact (h1 a b).sub (h1 b a)

theorem angMom_mul (a b : Fin 3) (p q : Poly3) :
    angMom a b (p * q) = angMom a b p * q + p * angMom a b q := by
  simp only [angMom, Derivation.leibniz, smul_eq_mul]
  ring

theorem angMom_eq_pderiv (a b : Fin 3) (hab : a ≠ b) (s : Poly3) :
    angMom a b s = pderiv b (X a * s) - pderiv a (X b * s) := by
  simp only [angMom, Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply, hab,
    hab.symm, ↓reduceIte, mul_zero, add_zero]

/-- Integration by parts against the radial cutoff. -/
theorem integral_cutoff3_pderiv (r : Poly3) (i : Fin 3) :
    ∫ x, cutoff3 x * peval (pderiv i r) x =
      ∫ x, 4 * max (1 - ‖x‖ ^ 2) 0 * (x i * peval r x) := by
  have hwc : Continuous fun x : Phys => max (1 - ‖x‖ ^ 2) 0 := by fun_prop
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Phys))
    (f := cutoff3) (g := peval r) (v := EuclideanSpace.single i 1) ?_ ?_ ?_
    (fun x _ => (hasFDerivAt_cutoff3 x).differentiableAt)
    (fun x _ => differentiable_peval _ x)
  · simp only [fderiv_peval_single, fderiv_cutoff3_single] at h
    rw [h, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  · simp only [fderiv_cutoff3_single]
    exact ((((continuous_const.mul hwc).mul (EuclideanSpace.proj i).continuous).mul
      (continuous_peval _))).integrable_of_hasCompactSupport
      ((hasCompactSupport_radialWeight.mul_left.mul_right).mul_right)
  · simp only [fderiv_peval_single]
    exact (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
      hasCompactSupport_cutoff3.mul_right
  · exact (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
      hasCompactSupport_cutoff3.mul_right

theorem integral_cutoff3_angMom (a b : Fin 3) (hab : a ≠ b) (s : Poly3) :
    ∫ x, cutoff3 x * peval (angMom a b s) x = 0 := by
  have hwc : Continuous fun x : Phys => max (1 - ‖x‖ ^ 2) 0 := by fun_prop
  have hi (c : Fin 3) (t : Poly3) : Integrable fun x => cutoff3 x * peval (pderiv c t) x :=
    (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
      hasCompactSupport_cutoff3.mul_right
  rw [angMom_eq_pderiv a b hab]
  simp only [peval_sub, mul_sub]
  rw [integral_sub (hi _ _) (hi _ _), integral_cutoff3_pderiv, integral_cutoff3_pderiv, sub_eq_zero]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [peval_mul, peval_X]
  ring

theorem cutoff_moment_pos (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * cutProfile (r ^ 2) := by
  have hcont : Continuous fun r : ℝ => r ^ (m + 2) * cutProfile (r ^ 2) := by
    unfold cutProfile
    fun_prop
  have hzero : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 0 1, r ^ (m + 2) * cutProfile (r ^ 2) = 0 := by
    intro r hr
    have h1 : 1 < r := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hr
      exact hr.2 hr.1
    have h2 : 1 ≤ r ^ 2 := by nlinarith
    simp [cutProfile, max_eq_right (sub_nonpos.2 h2)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
    (fun r hr => ?_) zero_lt_one
  have h2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have : 0 < max (1 - r ^ 2) 0 := lt_max_of_lt_left (by linarith)
  exact mul_pos (pow_pos hr.1 _) (by unfold cutProfile; positivity)

theorem integrable_peval_sphere (p : Poly3) :
    Integrable (fun ω : sphere (0 : Phys) 1 => peval p ω) sphMeasure :=
  ((continuous_peval p).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Skew-adjointness of `L_ab` on `L²(S²)`** for homogeneous polynomials. -/
theorem integral_angMom_mul (a b : Fin 3) (hab : a ≠ b) {m n : ℕ} {p q : Poly3}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) :
    ∫ ω, peval (angMom a b p) ω * peval q ω ∂sphMeasure =
      -∫ ω, peval p ω * peval (angMom a b q) ω ∂sphMeasure := by
  have hpq := hp.mul hq
  have hh : ∀ c : ℝ, 0 < c → ∀ x, peval (angMom a b (p * q)) (c • x) =
      c ^ (m + n) * peval (angMom a b (p * q)) x :=
    fun c _ x => peval_smul (isHomogeneous_angMom a b hpq) c x
  have key := integral_radial_mul_homogeneous hh (fun t => cutProfile (t ^ 2))
  have h0 : ∫ x, cutProfile (‖x‖ ^ 2) * peval (angMom a b (p * q)) x = 0 :=
    integral_cutoff3_angMom a b hab _
  rw [key] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (cutoff_moment_pos (m + n)).ne'
  · simp only [angMom_mul, peval_add] at h
    rw [integral_add (integrable_peval_sphere _) (integrable_peval_sphere _)] at h
    simp only [peval_mul] at h
    exact eq_neg_of_add_eq_zero_left h

theorem angPairA_ne_angPairB (j : Fin 3) : angPairA j ≠ angPairB j := by
  fin_cases j <;> decide

/-- **Tangential energy of a solid harmonic**: `∑ⱼ ∫ (Lⱼ q)(Lⱼ p) dσ = d(d+1) ∫ q p dσ`. -/
theorem sum_integral_angL_mul_angL {d n : ℕ} {p q : Poly3} (hp : p ∈ harmSpace d)
    (hq : q.IsHomogeneous n) :
    ∑ j, ∫ ω, peval (angL j q) ω * peval (angL j p) ω ∂sphMeasure =
      ((d : ℝ) * (d + 1)) * ∫ ω, peval q ω * peval p ω ∂sphMeasure := by
  have hph := (mem_harmSpace.1 hp).1
  have h1 (j : Fin 3) : ∫ ω, peval (angL j q) ω * peval (angL j p) ω ∂sphMeasure =
      -∫ ω, peval q ω * peval (angL j (angL j p)) ω ∂sphMeasure :=
    integral_angMom_mul _ _ (angPairA_ne_angPairB j) hq (isHomogeneous_angMom _ _ hph)
  simp only [h1]
  have hs : ∑ j, ∫ ω, peval q ω * peval (angL j (angL j p)) ω ∂sphMeasure =
      ∫ ω, peval q ω * peval (∑ j, angL j (angL j p)) ω ∂sphMeasure := by
    rw [← integral_finsetSum _ fun j _ => integrable_peval_sphere (q * angL j (angL j p)) |>.congr
      (ae_of_all _ fun ω => by simp only [peval_mul])]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [peval_sum, Finset.mul_sum]
  rw [Finset.sum_neg_distrib, hs, sum_angL_sq hp, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [peval_mul]
  simp [peval]
  ring

/-! ## The tangential bound on one sphere -/

/-- The polynomial of the spherical harmonic `Y_k`. -/
abbrev Ypoly (k : SphIdx) : Poly3 := sphHarmPoly k.1 k.2

theorem exists_bound_peval (p : Poly3) : ∃ C, ∀ ω : sphere (0 : Phys) 1, |peval p ω| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Phys) 1).exists_bound_of_continuousOn
    (continuous_peval p).continuousOn
  exact ⟨C, fun ω => by simpa using hC ω ω.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem memLp_peval_smul (p : Poly3) (a : H) :
    MemLp (fun ω : sphere (0 : Phys) 1 => peval p ω • a) 2 sphMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_peval p
  refine MemLp.of_bound (((continuous_peval p).comp continuous_subtype_val).smul
    continuous_const).aestronglyMeasurable (C * ‖a‖) (ae_of_all _ fun ω => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)

omit [CompleteSpace H] in
theorem integrable_peval_smul (p : Poly3) {f : sphere (0 : Phys) 1 → H}
    (hf : Integrable f sphMeasure) :
    Integrable (fun ω : sphere (0 : Phys) 1 => peval p ω • f ω) sphMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_peval p
  exact Integrable.bdd_smul (𝕜 := ℝ) (φ := fun ω : sphere (0 : Phys) 1 => peval p ω) hf C
    ((continuous_peval p).comp continuous_subtype_val).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- The vector `p ⊗ a` of `L²(S²; H)`. -/
def polyTensor (p : Poly3) (a : H) : Lp H 2 sphMeasure := (memLp_peval_smul p a).toLp _

theorem inner_polyTensor_toLp (p : Poly3) (a : H) {f : sphere (0 : Phys) 1 → H}
    (hf : MemLp f 2 sphMeasure) :
    ⟪polyTensor p a, hf.toLp f⟫_ℂ = ⟪a, ∫ ω, peval p ω • f ω ∂sphMeasure⟫_ℂ := by
  rw [L2.inner_def, ← integral_inner (integrable_peval_smul p (integrable_of_memLp_sphere hf))]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_peval_smul p a).coeFn_toLp, hf.coeFn_toLp] with ω h1 h2
  simp only [polyTensor, h1, h2]
  exact inner_ofReal_smul_left _ _ _

omit [CompleteSpace H] in
theorem inner_polyTensor (p q : Poly3) (a b : H) :
    ⟪polyTensor p a, polyTensor q b⟫_ℂ =
      ((∫ ω, peval p ω * peval q ω ∂sphMeasure : ℝ) : ℂ) * ⟪a, b⟫_ℂ := by
  rw [L2.inner_def]
  have h : ∀ᵐ ω ∂sphMeasure, ⟪(polyTensor p a : sphere (0 : Phys) 1 → H) ω,
      (polyTensor q b : sphere (0 : Phys) 1 → H) ω⟫_ℂ =
        ((peval p ω * peval q ω : ℝ) : ℂ) * ⟪a, b⟫_ℂ := by
    filter_upwards [(memLp_peval_smul p a).coeFn_toLp, (memLp_peval_smul q b).coeFn_toLp]
      with ω h1 h2
    simp only [polyTensor, h1, h2]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae h, integral_mul_const, integral_complex_ofReal]

theorem peval_sum_angL_sq (k : SphIdx) (x : Phys) :
    peval (∑ j, angL j (angL j (Ypoly k))) x = -((k.1 : ℝ) * (k.1 + 1)) * Yk k x := by
  rw [sum_angL_sq (sphHarmPoly_mem k.1 k.2), peval_mul]
  simp [peval, Yk, sphHarm]

omit [CompleteSpace H] in
/-- The rotation identities summed over the three components:
`∑ⱼ ∫ (Lⱼ Y_k) Gⱼ = (d(d+1)/r) ∫ Y_k F`. -/
theorem sum_integral_angL_smul (k : SphIdx) {r : ℝ} (hr : 0 < r) {F : sphere (0 : Phys) 1 → H}
    {G : Fin 3 → sphere (0 : Phys) 1 → H} (hF : Integrable F sphMeasure)
    (hrot : ∀ j, ∫ ω, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure =
      -(r • ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure)) :
    ∑ j, ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure =
      (((k.1 : ℝ) * (k.1 + 1)) / r) • ∫ ω, Yk k ω • F ω ∂sphMeasure := by
  have h1 (j : Fin 3) : ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure =
      -(r⁻¹ • ∫ ω, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure) := by
    rw [hrot j, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [h1]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
    ← integral_finsetSum _ fun j _ => integrable_peval_smul _ hF]
  have h2 : (fun ω : sphere (0 : Phys) 1 => ∑ j, peval (angL j (angL j (Ypoly k))) ω • F ω) =
      fun ω : sphere (0 : Phys) 1 => (-((k.1 : ℝ) * (k.1 + 1))) • (Yk k ω • F ω) := by
    funext ω
    rw [← Finset.sum_smul, ← peval_sum, peval_sum_angL_sq, mul_smul]
  rw [h2, integral_smul, smul_smul, ← neg_smul, div_eq_inv_mul]
  congr 1
  ring

/-- **Tangential bound on one sphere, finite form.** If `F, Gⱼ ∈ L²(S²; H)` satisfy the rotation
identities `∫ (Lⱼ² Y_k) F = -r ∫ (Lⱼ Y_k) Gⱼ` and `F` has no harmonics of degree `< K`, then
`K(K+1) ∑_{k ∈ s} ‖∫ Y_k F‖² ≤ r² ∑ⱼ ‖Gⱼ‖²` for every finite set `s` of harmonics. -/
theorem tangential_sphere_finset (s : Finset SphIdx) (K : ℕ) {r : ℝ} (hr : 0 < r)
    {F : sphere (0 : Phys) 1 → H} {G : Fin 3 → sphere (0 : Phys) 1 → H}
    (hF : MemLp F 2 sphMeasure) (hG : ∀ j, MemLp (G j) 2 sphMeasure)
    (hrot : ∀ j (k : SphIdx), ∫ ω, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure =
      -(r • ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure))
    (htail : ∀ k : SphIdx, k.1 < K → ∫ ω, Yk k ω • F ω ∂sphMeasure = 0) :
    ((K : ℝ) * (K + 1)) * ∑ k ∈ s, ‖∫ ω, Yk k ω • F ω ∂sphMeasure‖ ^ 2 ≤
      r ^ 2 * ∑ j, ‖(hG j).toLp (G j)‖ ^ 2 := by
  set c : SphIdx → H := fun k => ∫ ω, Yk k ω • F ω ∂sphMeasure
  set dk : SphIdx → ℝ := fun k => (k.1 : ℝ) * (k.1 + 1)
  set S : ℝ := ∑ k ∈ s, dk k * ‖c k‖ ^ 2
  set T : ℝ := ∑ j, ‖(hG j).toLp (G j)‖ ^ 2
  set Q : Fin 3 → Lp H 2 sphMeasure := fun j => ∑ k ∈ s, polyTensor (angL j (Ypoly k)) (c k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the pairing with the data `G`
  have hk (k : SphIdx) : ∑ j, ⟪c k, ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure⟫_ℂ =
      ((dk k * ‖c k‖ ^ 2 / r : ℝ) : ℂ) := by
    rw [← inner_sum, sum_integral_angL_smul k hr (integrable_of_memLp_sphere hF) (hrot · k),
      ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    apply Complex.ext <;> simp [dk, pow_two]; ring
  have hA : ∑ j, ⟪Q j, (hG j).toLp (G j)⟫_ℂ = ((S / r : ℝ) : ℂ) := by
    simp only [Q, sum_inner, inner_polyTensor_toLp]
    rw [Finset.sum_comm]
    simp only [hk]
    rw [← Complex.ofReal_sum, Finset.sum_div]
  -- the norm of the test vectors
  have hB : ∑ j, ⟪Q j, Q j⟫_ℂ = (S : ℂ) := by
    simp only [Q, sum_inner, inner_sum, inner_polyTensor]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun k hks => ?_).trans (Complex.ofReal_sum _ _).symm
    rw [Finset.sum_comm]
    have hl (l : SphIdx) : ∑ j, ((∫ ω, peval (angL j (Ypoly l)) ω * peval (angL j (Ypoly k)) ω
        ∂sphMeasure : ℝ) : ℂ) * ⟪c l, c k⟫_ℂ =
        (if l = k then ((dk k : ℝ) : ℂ) * ⟪c k, c k⟫_ℂ else 0) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum,
        sum_integral_angL_mul_angL (sphHarmPoly_mem k.1 k.2) (isHomogeneous_sphHarmPoly l.1 l.2)]
      have hY : ∫ ω, peval (Ypoly l) ω * peval (Ypoly k) ω ∂sphMeasure =
          if l = k then 1 else 0 := integral_Yk_mul l k
      rw [hY]
      split_ifs with h
      · subst h
        simp [dk]
      · simp
    simp only [hl]
    rw [Finset.sum_ite_eq' s k, ite_eq_left_of_eq_true _ _ (eq_true hks), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hB' : ∑ j, ‖Q j‖ ^ 2 = S := by
    have := congrArg Complex.re hB
    simp only [Complex.re_sum, inner_self_eq_norm_sq_to_K] at this
    simpa [← Complex.ofReal_pow] using this
  -- Cauchy–Schwarz
  have hcs1 : S / r ≤ ∑ j, ‖Q j‖ * ‖(hG j).toLp (G j)‖ := by
    have := congrArg Complex.re hA
    rw [Complex.re_sum, Complex.ofReal_re] at this
    rw [← this]
    exact Finset.sum_le_sum fun j _ => re_inner_le_norm (𝕜 := ℂ) _ _
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖Q j‖)
    (fun j => ‖(hG j).toLp (G j)‖)
  rw [hB'] at hcs2
  have hSr : 0 ≤ S / r := div_nonneg hS0 hr.le
  have hsq : (S / r) ^ 2 ≤ S * T := (pow_le_pow_left₀ hSr hcs1 2).trans hcs2
  have hST : S ≤ r ^ 2 * T := by
    rcases hS0.eq_or_lt with h | h
    · rw [← h]
      positivity
    · rw [div_pow, div_le_iff₀ (by positivity)] at hsq
      nlinarith
  refine le_trans ?_ hST
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hkK : k.1 < K
  · have : ∫ ω, Yk k ω • F ω ∂sphMeasure = 0 := htail k hkK
    have h0 : (0 : ℝ) ≤ dk k * ‖c k‖ ^ 2 := by
      simp only [dk]
      positivity
    simpa [this] using h0
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (K : ℝ) ≤ k.1 := by exact_mod_cast not_lt.1 hkK
    simp only [dk]
    nlinarith

/-- **Tangential bound on one sphere** (`H` separable): under the rotation identities and with
no harmonics of degree `< K`, `K(K+1) ∫ ‖F‖² dσ ≤ r² ∑ⱼ ∫ ‖Gⱼ‖² dσ`. -/
theorem tangential_sphere [TopologicalSpace.SeparableSpace H] (K : ℕ) {r : ℝ} (hr : 0 < r)
    {F : sphere (0 : Phys) 1 → H} {G : Fin 3 → sphere (0 : Phys) 1 → H}
    (hF : MemLp F 2 sphMeasure) (hG : ∀ j, MemLp (G j) 2 sphMeasure)
    (hrot : ∀ j (k : SphIdx), ∫ ω, peval (angL j (angL j (Ypoly k))) ω • F ω ∂sphMeasure =
      -(r • ∫ ω, peval (angL j (Ypoly k)) ω • G j ω ∂sphMeasure))
    (htail : ∀ k : SphIdx, k.1 < K → ∫ ω, Yk k ω • F ω ∂sphMeasure = 0) :
    ENNReal.ofReal ((K : ℝ) * (K + 1)) * ∫⁻ ω, ‖F ω‖ₑ ^ 2 ∂sphMeasure ≤
      ENNReal.ofReal (r ^ 2) * ∑ j, ∫⁻ ω, ‖G j ω‖ₑ ^ 2 ∂sphMeasure := by
  have hGr : ∑ j, ∫⁻ ω, ‖G j ω‖ₑ ^ 2 ∂sphMeasure =
      ENNReal.ofReal (∑ j, ‖(hG j).toLp (G j)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ => lintegral_enorm_sq_eq (hG j)
  rw [← parseval_sphere hF, tsum_eq_iSup_sum, ENNReal.mul_iSup, hGr,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine iSup_le fun s => ?_
  have hs : ∑ k ∈ s, ‖∫ ω, Yk k ω • F ω ∂sphMeasure‖ₑ ^ 2 =
      ENNReal.ofReal (∑ k ∈ s, ‖∫ ω, Yk k ω • F ω ∂sphMeasure‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hs, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (tangential_sphere_finset s K hr hF hG hrot htail)

end ThermalCrystals.Ground
