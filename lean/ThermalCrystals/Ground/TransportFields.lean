import ThermalCrystals.Defs

/-!
# Six compactly supported divergence-free transport fields

Fix a centre `c`, an outer scale `D` and an oscillation scale `ℓ`. With coordinates `x_i` relative
to `c` and cyclic indices in `Fin 3`, a coefficient vector `a ∈ ℝ⁶` (indexed by `(i, k)`, where
`k = 0` is the cosine coefficient and `k = 1` the sine coefficient) gives

* the leading field `Z_a(x) = Σ_i e_i [a_(i,0) cos(x_(i+1)/ℓ) + a_(i,1) sin(x_(i+1)/ℓ)]` (`lead`),
* the vector potential `A_a(x) = Σ_i ℓ e_(i+2) [a_(i,0) sin(x_(i+1)/ℓ) − a_(i,1) cos(x_(i+1)/ℓ)]`
  (`pot`), whose curl is `Z_a`,
* the transport field `v_a = curl(χ_D A_a) = χ_D Z_a + ∇χ_D × A_a` (`field`), where
  `χ_D(x) = χ((x − c)/D)` for a fixed smooth cutoff `χ` (`cutoff`, `cutoffAt`).

## Exact statements

* `cutoff_contDiff`, `cutoff_eq_one`, `cutoff_eq_zero`, `cutoff_nonneg`, `cutoff_le_one`;
* `field_trace`: `v_a` is divergence-free.

## Uniform bounds

For `0 < ℓ ≤ D` and `‖a‖ ≤ 1`, with a constant that does not depend on the centre, the two scales
or the coefficient vector:

* `field_bounds`: `‖v_a‖ ≤ C`, `‖D v_a‖ ≤ C/ℓ`, `‖D² v_a‖ ≤ C/ℓ²`;
* `displacement_bound`: every integral curve `γ` of `v_a` satisfies
  `‖γ(t) − (γ(0) + t χ_D(γ(0)) Z_a(γ(0)))‖ ≤ C (|t| ℓ/D + t²/ℓ)`.

The derivative bounds are proved once for products: `ScaleBdd f K r` says that `f` is smooth with
`‖Dⁿ f‖ ≤ K rⁿ` for `n ≤ 2`, and a product of a scalar function at scale `s ≤ r` with a function
at scale `r` is again bounded at scale `r`. The cutoff and its first derivatives live at scale
`1/D`, the trigonometric components at scale `1/ℓ`.
-/

open scoped ContDiff

noncomputable section

namespace ThermalCrystals.Ground.Transport

/-- Coefficient space of the six fields. -/
abbrev Coeff := EuclideanSpace ℝ (Fin 3 × Fin 2)

/-! ## The cutoff -/

/-- The bump function behind `cutoff`: centred at `0`, equal to `1` on the closed unit ball,
supported in the ball of radius `2`. -/
def cutoffBump : ContDiffBump (0 : Phys) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A fixed smooth cutoff `χ` on physical space: `χ = 1` on the closed unit ball, `χ = 0` outside
the open ball of radius `2`, and `0 ≤ χ ≤ 1`. -/
def cutoff (x : Phys) : ℝ := cutoffBump x

theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := cutoffBump.contDiff

theorem cutoff_eq_one {x : Phys} (hx : ‖x‖ ≤ 1) : cutoff x = 1 :=
  cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump] using hx)

theorem cutoff_eq_zero {x : Phys} (hx : 2 ≤ ‖x‖) : cutoff x = 0 :=
  cutoffBump.zero_of_le_dist (by simpa [cutoffBump] using hx)

theorem cutoff_nonneg (x : Phys) : 0 ≤ cutoff x := cutoffBump.nonneg

theorem cutoff_le_one (x : Phys) : cutoff x ≤ 1 := cutoffBump.le_one

theorem cutoff_hasCompactSupport : HasCompactSupport cutoff := cutoffBump.hasCompactSupport

/-- The cutoff at centre `c` and scale `D`: `χ_D(x) = χ((x − c)/D)`. -/
def cutoffAt (c : Phys) (D : ℝ) (x : Phys) : ℝ := cutoff (D⁻¹ • (x - c))

theorem cutoffAt_contDiff (c : Phys) (D : ℝ) : ContDiff ℝ ∞ (cutoffAt c D) := by
  have h : ContDiff ℝ ∞ fun x : Phys => D⁻¹ • (x - c) := by fun_prop
  exact cutoff_contDiff.comp h

theorem cutoffAt_nonneg (c : Phys) (D : ℝ) (x : Phys) : 0 ≤ cutoffAt c D x := cutoff_nonneg _

theorem cutoffAt_le_one (c : Phys) (D : ℝ) (x : Phys) : cutoffAt c D x ≤ 1 := cutoff_le_one _

theorem cutoffAt_eq_zero {c : Phys} {D : ℝ} {x : Phys} (hD : 0 < D) (hx : 2 * D ≤ ‖x - c‖) :
    cutoffAt c D x = 0 := by
  refine cutoff_eq_zero ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le), le_inv_mul_iff₀ hD]
  linarith

/-- The derivative of `χ_D` vanishes wherever `χ_D` does, because `χ_D ≥ 0`. -/
theorem fderiv_cutoffAt_eq_zero {c : Phys} {D : ℝ} {x : Phys} (hx : cutoffAt c D x = 0) :
    fderiv ℝ (cutoffAt c D) x = 0 :=
  IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.of_forall fun y => by rw [hx]; exact cutoffAt_nonneg c D y)

/-! ## The leading field and the vector potential -/

/-- The trigonometric profile `p cos t + q sin t`. -/
def trig (p q t : ℝ) : ℝ := p * Real.cos t + q * Real.sin t

/-- The leading field `Z_a`: its `i`-th component is
`a_(i,0) cos(x_(i+1)/ℓ) + a_(i,1) sin(x_(i+1)/ℓ)`, coordinates taken relative to `c`. -/
def lead (c : Phys) (ℓ : ℝ) (a : Coeff) (x : Phys) : Phys :=
  WithLp.toLp 2 fun i => trig (a (i, 0)) (a (i, 1)) (ℓ⁻¹ * (x (i + 1) - c (i + 1)))

/-- The vector potential `A_a`: its `j`-th component is
`ℓ [a_(j+1,0) sin(x_(j+2)/ℓ) − a_(j+1,1) cos(x_(j+2)/ℓ)]`, coordinates taken relative to `c`.
Its curl is `lead c ℓ a` when `ℓ ≠ 0`. -/
def pot (c : Phys) (ℓ : ℝ) (a : Coeff) (x : Phys) : Phys :=
  WithLp.toLp 2 fun j =>
    ℓ * trig (-a (j + 1, 1)) (a (j + 1, 0)) (ℓ⁻¹ * (x (j + 2) - c (j + 2)))

/-- The transport field `v_a = curl(χ_D A_a) = χ_D Z_a + ∇χ_D × A_a`, written componentwise:
`(v_a)_i = χ_D (Z_a)_i + (∂_(i+1) χ_D) (A_a)_(i+2) − (∂_(i+2) χ_D) (A_a)_(i+1)`. -/
def field (c : Phys) (D ℓ : ℝ) (a : Coeff) (x : Phys) : Phys :=
  WithLp.toLp 2 fun i =>
    cutoffAt c D x * lead c ℓ a x i
      + fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 1) 1) * pot c ℓ a x (i + 2)
      - fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 2) 1) * pot c ℓ a x (i + 1)

theorem lead_apply (c : Phys) (ℓ : ℝ) (a : Coeff) (x : Phys) (i : Fin 3) :
    lead c ℓ a x i = trig (a (i, 0)) (a (i, 1)) (ℓ⁻¹ * (x (i + 1) - c (i + 1))) := rfl

theorem pot_apply (c : Phys) (ℓ : ℝ) (a : Coeff) (x : Phys) (j : Fin 3) :
    pot c ℓ a x j = ℓ * trig (-a (j + 1, 1)) (a (j + 1, 0)) (ℓ⁻¹ * (x (j + 2) - c (j + 2))) :=
  rfl

theorem field_apply (c : Phys) (D ℓ : ℝ) (a : Coeff) (x : Phys) (i : Fin 3) :
    field c D ℓ a x i = cutoffAt c D x * lead c ℓ a x i
      + fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 1) 1) * pot c ℓ a x (i + 2)
      - fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 2) 1) * pot c ℓ a x (i + 1) := rfl

/-! ### Linearity in the coefficients -/

theorem trig_add (p q p' q' t : ℝ) : trig (p + p') (q + q') t = trig p q t + trig p' q' t := by
  unfold trig; ring

theorem trig_smul (r p q t : ℝ) : trig (r * p) (r * q) t = r * trig p q t := by
  unfold trig; ring

theorem lead_add (c : Phys) (ℓ : ℝ) (a b : Coeff) (x : Phys) :
    lead c ℓ (a + b) x = lead c ℓ a x + lead c ℓ b x := by
  ext i
  simp only [lead_apply, PiLp.add_apply, trig_add]

theorem lead_smul (c : Phys) (ℓ : ℝ) (r : ℝ) (a : Coeff) (x : Phys) :
    lead c ℓ (r • a) x = r • lead c ℓ a x := by
  ext i
  simp only [lead_apply, PiLp.smul_apply, smul_eq_mul, trig_smul]

theorem pot_smul (c : Phys) (ℓ : ℝ) (r : ℝ) (a : Coeff) (x : Phys) :
    pot c ℓ (r • a) x = r • pot c ℓ a x := by
  ext j
  simp only [pot_apply, PiLp.smul_apply, smul_eq_mul, ← mul_neg, trig_smul]
  ring

/-- The transport field is homogeneous in the coefficient vector. -/
theorem field_smul (c : Phys) (D ℓ : ℝ) (r : ℝ) (a : Coeff) (x : Phys) :
    field c D ℓ (r • a) x = r • field c D ℓ a x := by
  ext i
  simp only [field_apply, lead_smul, pot_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The coefficient map is a coisometry -/

/-- The linear map `a ↦ Z_a(x)` from `ℝ⁶` to `ℝ³`. -/
def leadL (c : Phys) (ℓ : ℝ) (x : Phys) : Coeff →L[ℝ] Phys :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => lead c ℓ a x
      map_add' := fun a b => lead_add c ℓ a b x
      map_smul' := fun r a => lead_smul c ℓ r a x }

@[simp]
theorem leadL_apply (c : Phys) (ℓ : ℝ) (x : Phys) (a : Coeff) : leadL c ℓ x a = lead c ℓ a x :=
  rfl

/-! ## Smoothness and support -/

theorem trig_contDiff (p q : ℝ) : ContDiff ℝ ∞ (trig p q) := by
  unfold trig
  fun_prop

theorem lead_contDiff (c : Phys) (ℓ : ℝ) (a : Coeff) : ContDiff ℝ ∞ (lead c ℓ a) := by
  rw [contDiff_euclidean]
  intro i
  simp only [lead_apply, trig]
  fun_prop

theorem pot_contDiff (c : Phys) (ℓ : ℝ) (a : Coeff) : ContDiff ℝ ∞ (pot c ℓ a) := by
  rw [contDiff_euclidean]
  intro j
  simp only [pot_apply, trig]
  fun_prop

/-- A directional derivative of `χ_D` is smooth. -/
theorem fderiv_cutoffAt_apply_contDiff (c : Phys) (D : ℝ) (w : Phys) :
    ContDiff ℝ ∞ fun x => fderiv ℝ (cutoffAt c D) x w :=
  ((cutoffAt_contDiff c D).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The transport field is smooth, for all values of the parameters. -/
theorem contDiff_field (c : Phys) (D ℓ : ℝ) (a : Coeff) : ContDiff ℝ ∞ (field c D ℓ a) := by
  rw [contDiff_euclidean]
  intro i
  simp only [field_apply]
  have hZ := contDiff_euclidean.1 (lead_contDiff c ℓ a)
  have hA := contDiff_euclidean.1 (pot_contDiff c ℓ a)
  exact (((cutoffAt_contDiff c D).mul (hZ i)).add
    ((fderiv_cutoffAt_apply_contDiff c D _).mul (hA (i + 2)))).sub
    ((fderiv_cutoffAt_apply_contDiff c D _).mul (hA (i + 1)))

/-- The transport field vanishes outside the open ball of radius `2D` about `c`. -/
theorem field_eq_zero {c : Phys} {D ℓ : ℝ} {a : Coeff} {x : Phys} (hD : 0 < D)
    (hx : 2 * D ≤ ‖x - c‖) : field c D ℓ a x = 0 := by
  have h0 := cutoffAt_eq_zero hD hx
  ext i
  simp [field_apply, h0, fderiv_cutoffAt_eq_zero h0]

/-! ## The field is divergence-free -/

theorem hasDerivAt_trig (p q t : ℝ) : HasDerivAt (trig p q) (trig q (-p) t) t := by
  have h : HasDerivAt (fun y => p * Real.cos y + q * Real.sin y)
      (p * -Real.sin t + q * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul p).add ((Real.hasDerivAt_sin t).const_mul q)
  have e : trig q (-p) t = p * -Real.sin t + q * Real.cos t := by
    unfold trig
    ring
  rw [e]
  exact h

/-- Derivative of a trigonometric profile of one coordinate. -/
theorem hasFDerivAt_trig_coord (p q ℓ : ℝ) (c : Phys) (j : Fin 3) (x : Phys) :
    HasFDerivAt (fun y : Phys => trig p q (ℓ⁻¹ * (y j - c j)))
      ((ℓ⁻¹ * trig q (-p) (ℓ⁻¹ * (x j - c j))) • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ)) x := by
  have hin : HasFDerivAt (fun y : Phys => ℓ⁻¹ * (y j - c j))
      (ℓ⁻¹ • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj j : Phys →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (c j)).const_mul ℓ⁻¹
  have e : (ℓ⁻¹ * trig q (-p) (ℓ⁻¹ * (x j - c j))) • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ) =
      trig q (-p) (ℓ⁻¹ * (x j - c j)) • ℓ⁻¹ • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ) := by
    rw [smul_smul, mul_comm]
  rw [e]
  exact (hasDerivAt_trig p q (ℓ⁻¹ * (x j - c j))).comp_hasFDerivAt x hin

/-- The component `(Z_a)_i` depends on `x_(i+1)` only. -/
theorem hasFDerivAt_lead_apply (c : Phys) (ℓ : ℝ) (a : Coeff) (x : Phys) (i : Fin 3) :
    HasFDerivAt (fun y => lead c ℓ a y i)
      ((ℓ⁻¹ * trig (a (i, 1)) (-a (i, 0)) (ℓ⁻¹ * (x (i + 1) - c (i + 1)))) •
        (EuclideanSpace.proj (i + 1) : Phys →L[ℝ] ℝ)) x :=
  hasFDerivAt_trig_coord _ _ ℓ c (i + 1) x

/-- `∂_(j+2) (A_a)_j = (Z_a)_(j+1)`, and the derivatives of `(A_a)_j` in the other two
coordinate directions vanish. This is `curl A_a = Z_a`. -/
theorem hasFDerivAt_pot_apply {ℓ : ℝ} (hℓ : ℓ ≠ 0) (c : Phys) (a : Coeff) (x : Phys)
    (j : Fin 3) :
    HasFDerivAt (fun y => pot c ℓ a y j)
      (lead c ℓ a x (j + 1) • (EuclideanSpace.proj (j + 2) : Phys →L[ℝ] ℝ)) x := by
  have h : HasFDerivAt (fun y => pot c ℓ a y j)
      (ℓ • (ℓ⁻¹ * trig (a (j + 1, 0)) (- -a (j + 1, 1)) (ℓ⁻¹ * (x (j + 2) - c (j + 2)))) •
        (EuclideanSpace.proj (j + 2) : Phys →L[ℝ] ℝ)) x :=
    (hasFDerivAt_trig_coord (-a (j + 1, 1)) (a (j + 1, 0)) ℓ c (j + 2) x).const_mul ℓ
  have e : j + 1 + 1 = j + 2 := by rw [add_assoc]; rfl
  have e' : lead c ℓ a x (j + 1) • (EuclideanSpace.proj (j + 2) : Phys →L[ℝ] ℝ) =
      ℓ • (ℓ⁻¹ * trig (a (j + 1, 0)) (- -a (j + 1, 1)) (ℓ⁻¹ * (x (j + 2) - c (j + 2)))) •
        (EuclideanSpace.proj (j + 2) : Phys →L[ℝ] ℝ) := by
    rw [lead_apply, e, neg_neg, smul_smul, ← mul_assoc, mul_inv_cancel₀ hℓ, one_mul]
  rw [e']
  exact h

/-- Derivative of a directional derivative of `χ_D`, in terms of the second derivative. -/
theorem hasFDerivAt_fderiv_cutoffAt_apply (c : Phys) (D : ℝ) (w x : Phys) :
    HasFDerivAt (fun y => fderiv ℝ (cutoffAt c D) y w)
      ((fderiv ℝ (fderiv ℝ (cutoffAt c D)) x).flip w) x := by
  have h : HasFDerivAt (fderiv ℝ (cutoffAt c D)) (fderiv ℝ (fderiv ℝ (cutoffAt c D)) x) x :=
    (((cutoffAt_contDiff c D).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  convert h.clm_apply (hasFDerivAt_const w x) using 1
  simp

private theorem fin3_cyc (i : Fin 3) :
    i + 1 ≠ i ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 2 = i + 1 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i := by
  revert i
  decide

/-- The diagonal coordinate derivative `∂_i (v_a)_i`. The terms `χ_D ∂_i (Z_a)_i` and
`(∂_(i+1) χ_D) ∂_i (A_a)_(i+2)` vanish, and `∂_i (A_a)_(i+1) = (Z_a)_(i+2)`. -/
theorem fderiv_field_diag {ℓ : ℝ} (hℓ : ℓ ≠ 0) (c : Phys) (D : ℝ) (a : Coeff) (x : Phys)
    (i : Fin 3) :
    fderiv ℝ (field c D ℓ a) x (EuclideanSpace.single i 1) i =
      fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single i 1) * lead c ℓ a x i
      + fderiv ℝ (fderiv ℝ (cutoffAt c D)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single (i + 1) 1) * pot c ℓ a x (i + 2)
      - fderiv ℝ (fderiv ℝ (cutoffAt c D)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single (i + 2) 1) * pot c ℓ a x (i + 1)
      - fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 2) 1) * lead c ℓ a x (i + 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fin3_cyc i
  have hχ : HasFDerivAt (cutoffAt c D) (fderiv ℝ (cutoffAt c D) x) x :=
    ((cutoffAt_contDiff c D).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => field c D ℓ a y i) _ x :=
    ((hχ.mul (hasFDerivAt_lead_apply c ℓ a x i)).add
      ((hasFDerivAt_fderiv_cutoffAt_apply c D (EuclideanSpace.single (i + 1) 1) x).mul
        (hasFDerivAt_pot_apply hℓ c a x (i + 2)))).sub
      ((hasFDerivAt_fderiv_cutoffAt_apply c D (EuclideanSpace.single (i + 2) 1) x).mul
        (hasFDerivAt_pot_apply hℓ c a x (i + 1)))
  have hF : HasFDerivAt (field c D ℓ a) (fderiv ℝ (field c D ℓ a) x) x :=
    ((contDiff_field c D ℓ a).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hproj : HasFDerivAt (fun y => field c D ℓ a y i) _ x :=
    (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).hasFDerivAt.comp x hF
  have key := congrArg (fun L : Phys →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (hproj.unique hcomp)
  simp [h1, h2, h3, h4, h5] at key
  rw [key]
  ring

/-- The transport field is divergence-free: the trace of its derivative vanishes at every
point. The hypothesis on `D` is not used. -/
theorem field_trace {c : Phys} {D ℓ : ℝ} {a : Coeff} {x : Phys} (_hD : 0 < D) (hℓ : 0 < ℓ) :
    LinearMap.trace ℝ Phys (fderiv ℝ (field c D ℓ a) x : Phys →ₗ[ℝ] Phys) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [Fin.sum_univ_three, fderiv_field_diag hℓ.ne', fderiv_field_diag hℓ.ne',
    fderiv_field_diag hℓ.ne']
  have hs : ∀ v w : Phys, fderiv ℝ (fderiv ℝ (cutoffAt c D)) x v w =
      fderiv ℝ (fderiv ℝ (cutoffAt c D)) x w v := fun v w =>
    (((cutoffAt_contDiff c D).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w
  have e01 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have e02 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have e12 := hs (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have a11 : (1 : Fin 3) + 1 = 2 := rfl
  have a12 : (1 : Fin 3) + 2 = 0 := rfl
  have a21 : (2 : Fin 3) + 1 = 0 := rfl
  have a22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [zero_add, a11, a12, a21, a22]
  linear_combination pot c ℓ a x 2 * e01 - pot c ℓ a x 1 * e02 + pot c ℓ a x 0 * e12

/-! ## Functions with derivative bounds at a scale -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is smooth and its derivatives of order `n ≤ 2` are bounded by `K * r ^ n`. -/
private def ScaleBdd (f : Phys → F) (K r : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ K * r ^ n

private theorem ScaleBdd.contDiffAt {f : Phys → F} {K r : ℝ} (h : ScaleBdd f K r) (n : ℕ)
    (x : Phys) : ContDiffAt ℝ n f x :=
  (h.1.of_le (mod_cast le_top)).contDiffAt

private theorem ScaleBdd.mono {f : Phys → F} {K K' r : ℝ} (h : ScaleBdd f K r) (hK : K ≤ K')
    (hr : 0 ≤ r) : ScaleBdd f K' r :=
  ⟨h.1, fun n hn x => (h.2 n hn x).trans (by gcongr)⟩

private theorem ScaleBdd.add {f g : Phys → F} {K K' r : ℝ} (hf : ScaleBdd f K r)
    (hg : ScaleBdd g K' r) : ScaleBdd (fun x => f x + g x) (K + K') r := by
  refine ⟨hf.1.add hg.1, fun n hn x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt n x) (hg.contDiffAt n x), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 n hn x) (hg.2 n hn x))

private theorem ScaleBdd.sub {f g : Phys → F} {K K' r : ℝ} (hf : ScaleBdd f K r)
    (hg : ScaleBdd g K' r) : ScaleBdd (fun x => f x - g x) (K + K') r := by
  refine ⟨hf.1.sub hg.1, fun n hn x => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt n x) (hg.contDiffAt n x), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 n hn x) (hg.2 n hn x))

private theorem ScaleBdd.const_mul {f : Phys → ℝ} {K r : ℝ} (hf : ScaleBdd f K r) (b : ℝ) :
    ScaleBdd (fun x => b * f x) (|b| * K) r := by
  refine ⟨contDiff_const.mul hf.1, fun n hn x => ?_⟩
  have e : iteratedFDeriv ℝ n (fun x => b • f x) x = b • iteratedFDeriv ℝ n f x :=
    iteratedFDeriv_const_smul_apply' (hf.contDiffAt n x)
  have e' : iteratedFDeriv ℝ n (fun x => b * f x) x = b • iteratedFDeriv ℝ n f x := e
  rw [e', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 n hn x) (abs_nonneg b)

private theorem ScaleBdd.smul_const {g : Phys → ℝ} {K r : ℝ} (hg : ScaleBdd g K r) (w : F) :
    ScaleBdd (fun x => g x • w) (K * ‖w‖) r := by
  refine ⟨hg.1.smul contDiff_const, fun n hn x => ?_⟩
  have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).norm_iteratedFDeriv_comp_left
    (hg.contDiffAt n x) le_rfl
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul] at h
  calc ‖iteratedFDeriv ℝ n (fun x => g x • w) x‖ ≤ ‖w‖ * ‖iteratedFDeriv ℝ n g x‖ := h
    _ ≤ ‖w‖ * (K * r ^ n) := mul_le_mul_of_nonneg_left (hg.2 n hn x) (norm_nonneg w)
    _ = K * ‖w‖ * r ^ n := by ring

/-- Leibniz bound: a scalar function at scale `s ≤ r` times a function at scale `r`. -/
private theorem ScaleBdd.smul {g : Phys → ℝ} {f : Phys → F} {G K s r : ℝ} (hg : ScaleBdd g G s)
    (hf : ScaleBdd f K r) (hG : 0 ≤ G) (hK : 0 ≤ K) (hs : 0 ≤ s) (hsr : s ≤ r) :
    ScaleBdd (fun x => g x • f x) (4 * G * K) r := by
  refine ⟨hg.1.smul hf.1, fun n hn x => ?_⟩
  have hr : 0 ≤ r := hs.trans hsr
  have h2 : (2 : ℝ) ^ n ≤ 4 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hn
      _ = 4 := by norm_num
  calc ‖iteratedFDeriv ℝ n (fun y => g y • f y) x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
          ‖iteratedFDeriv ℝ (n - i) f x‖ :=
        norm_iteratedFDeriv_smul_le hg.1 hf.1 x (mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (G * K * r ^ n) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hg.2 i (hin.trans hn) x
        have h2 := hf.2 (n - i) ((Nat.sub_le n i).trans hn) x
        have h3 : s ^ i ≤ r ^ i := pow_le_pow_left₀ hs hsr i
        have h4 : r ^ n = r ^ i * r ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖
            ≤ (G * s ^ i) * (K * r ^ (n - i)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hG (pow_nonneg hs i))
          _ ≤ (G * r ^ i) * (K * r ^ (n - i)) := by gcongr
          _ = G * K * r ^ n := by rw [h4]; ring
    _ = 2 ^ n * (G * K * r ^ n) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 4 * (G * K * r ^ n) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg hG hK) (pow_nonneg hr n))
    _ = 4 * G * K * r ^ n := by ring

/-- A vector field on `Phys` is bounded at a scale if its three components are. -/
private theorem ScaleBdd.euclidean {f : Phys → Phys} {K r : ℝ}
    (h : ∀ i, ScaleBdd (fun x => f x i) K r) : ScaleBdd f (3 * K) r := by
  have h3 := (((h 0).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((h 1).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    ((h 2).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have e : f = fun x => f x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      f x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      f x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext x
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (f x)
    simpa [Fin.sum_univ_three] using this.symm
  have eK : 3 * K = K * ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ +
      K * ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ +
      K * ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ := by
    simp
    ring
  rw [e, eK]
  exact h3

private theorem ScaleBdd.comp_sub {f : Phys → F} {K r : ℝ} (h : ScaleBdd f K r) (c : Phys) :
    ScaleBdd (fun x => f (x - c)) K r := by
  have hc : ContDiff ℝ ∞ fun x : Phys => x - c := by fun_prop
  refine ⟨h.1.comp hc, fun n hn x => ?_⟩
  rw [iteratedFDeriv_comp_sub]
  exact h.2 n hn _

/-- The bounds of orders `0`, `1`, `2` in terms of `fderiv`. -/
private theorem ScaleBdd.bounds {f : Phys → F} {K r : ℝ} (h : ScaleBdd f K r) (x : Phys) :
    ‖f x‖ ≤ K ∧ ‖fderiv ℝ f x‖ ≤ K * r ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K * r ^ 2 := by
  refine ⟨by simpa using h.2 0 (by norm_num) x, by simpa using h.2 1 (by norm_num) x, ?_⟩
  have h2 := h.2 2 le_rfl x
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2

/-! ## The building blocks -/

private theorem norm_iteratedFDeriv_trig_le (p q : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (trig p q) t‖ ≤ |p| + |q| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction n generalizing p q with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs]
    calc |p * Real.cos t + q * Real.sin t| ≤ |p * Real.cos t| + |q * Real.sin t| := abs_add_le _ _
      _ = |p| * |Real.cos t| + |q| * |Real.sin t| := by rw [abs_mul, abs_mul]
      _ ≤ |p| * 1 + |q| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg p))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg q))
      _ = |p| + |q| := by ring
  | succ n ih =>
    have hd : deriv (trig p q) = trig q (-p) := funext fun t => (hasDerivAt_trig p q t).deriv
    rw [iteratedDeriv_succ', hd]
    simpa [add_comm] using ih q (-p)

private theorem norm_proj_le (j : Fin 3) : ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simpa using PiLp.norm_apply_le y j

/-- A trigonometric profile of one coordinate, at scale `1/ℓ`. -/
private theorem scaleBdd_trig_coord (p q : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Phys) (j : Fin 3) :
    ScaleBdd (fun y : Phys => trig p q (ℓ⁻¹ * (y j - c j))) (|p| + |q|) ℓ⁻¹ := by
  set L : Phys →L[ℝ] ℝ := ℓ⁻¹ • (EuclideanSpace.proj j : Phys →L[ℝ] ℝ) with hL
  have hLn : ‖L‖ ≤ ℓ⁻¹ := by
    rw [hL, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hℓ.le) (norm_proj_le j)
  have h0 : ScaleBdd (trig p q ∘ L) (|p| + |q|) ℓ⁻¹ := by
    refine ⟨(trig_contDiff p q).comp L.contDiff, fun n _ y => ?_⟩
    rw [L.iteratedFDeriv_comp_right (trig_contDiff p q) y (mod_cast le_top)]
    calc ‖(iteratedFDeriv ℝ n (trig p q) (L y)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ n (trig p q) (L y)‖ * ∏ _i : Fin n, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ n (trig p q) (L y)‖ * ‖L‖ ^ n := by simp
      _ ≤ (|p| + |q|) * ℓ⁻¹ ^ n :=
          mul_le_mul (norm_iteratedFDeriv_trig_le p q n _) (pow_le_pow_left₀ (norm_nonneg L) hLn n)
            (pow_nonneg (norm_nonneg L) n) (add_nonneg (abs_nonneg p) (abs_nonneg q))
  have e : (fun y : Phys => trig p q (ℓ⁻¹ * (y j - c j))) = fun y => (trig p q ∘ L) (y - c) := by
    funext y
    simp [hL]
  rw [e]
  exact h0.comp_sub c

private theorem abs_coeff_le (a : Coeff) (p : Fin 3 × Fin 2) : |a p| ≤ ‖a‖ := by
  simpa using PiLp.norm_apply_le a p

private theorem scaleBdd_lead_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Phys) (a : Coeff) (i : Fin 3) :
    ScaleBdd (fun y => lead c ℓ a y i) (2 * ‖a‖) ℓ⁻¹ :=
  (scaleBdd_trig_coord (a (i, 0)) (a (i, 1)) hℓ c (i + 1)).mono
    (by linarith [abs_coeff_le a (i, 0), abs_coeff_le a (i, 1)]) (inv_nonneg.2 hℓ.le)

private theorem scaleBdd_pot_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (c : Phys) (a : Coeff) (j : Fin 3) :
    ScaleBdd (fun y => pot c ℓ a y j) (ℓ * (2 * ‖a‖)) ℓ⁻¹ := by
  have h := (scaleBdd_trig_coord (-a (j + 1, 1)) (a (j + 1, 0)) hℓ c (j + 2)).const_mul ℓ
  rw [abs_of_pos hℓ, abs_neg] at h
  exact h.mono (mul_le_mul_of_nonneg_left
    (by linarith [abs_coeff_le a (j + 1, 0), abs_coeff_le a (j + 1, 1)]) hℓ.le)
    (inv_nonneg.2 hℓ.le)

/-- The derivatives of the fixed cutoff of orders at most `3` are bounded. -/
private theorem exists_cutoff_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, n ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ n cutoff x‖ ≤ M := by
  have h : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n cutoff x‖ ≤ C := fun n =>
    (cutoff_contDiff.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (cutoff_hasCompactSupport.iteratedFDeriv n)
  choose C hC using h
  refine ⟨∑ n ∈ Finset.range 4, |C n|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun n hn x => ?_⟩
  calc ‖iteratedFDeriv ℝ n cutoff x‖ ≤ C n := hC n x
    _ ≤ |C n| := le_abs_self _
    _ ≤ ∑ m ∈ Finset.range 4, |C m| :=
      Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))

section Cutoff

variable {M : ℝ} (hM : ∀ n : ℕ, n ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ n cutoff x‖ ≤ M)
include hM

/-- The `n`-th derivative of `χ_D` is of size `D⁻ⁿ`. -/
private theorem norm_iteratedFDeriv_cutoffAt_le {D : ℝ} (hD : 0 < D) (c : Phys) (n : ℕ)
    (hn : n ≤ 3) (x : Phys) : ‖iteratedFDeriv ℝ n (cutoffAt c D) x‖ ≤ M * D⁻¹ ^ n := by
  have e1 : iteratedFDeriv ℝ n (cutoffAt c D) x =
      iteratedFDeriv ℝ n (fun y => cutoff (D⁻¹ • y)) (x - c) :=
    iteratedFDeriv_comp_sub (f := fun y => cutoff (D⁻¹ • y)) n c x
  have e2 := congrFun (iteratedFDeriv_comp_const_smul (f := cutoff) (i := n) D⁻¹
    (cutoff_contDiff.of_le (mod_cast le_top))) (x - c)
  rw [e1, e2, norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hD.le), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM n hn _) (pow_nonneg (inv_nonneg.2 hD.le) n)

private theorem scaleBdd_cutoffAt {D : ℝ} (hD : 0 < D) (c : Phys) :
    ScaleBdd (cutoffAt c D) M D⁻¹ :=
  ⟨cutoffAt_contDiff c D, fun n hn x =>
    norm_iteratedFDeriv_cutoffAt_le hM hD c n (by omega) x⟩

/-- A directional derivative of `χ_D` is of size `1/D`, at scale `1/D`. -/
private theorem scaleBdd_fderiv_cutoffAt {D : ℝ} (hD : 0 < D) (c w : Phys) :
    ScaleBdd (fun x => fderiv ℝ (cutoffAt c D) x w) (M * D⁻¹ * ‖w‖) D⁻¹ := by
  refine ⟨fderiv_cutoffAt_apply_contDiff c D w, fun n hn x => ?_⟩
  have hc : ContDiff ℝ ∞ (fderiv ℝ (cutoffAt c D)) :=
    (cutoffAt_contDiff c D).fderiv_right (m := ∞) (by simp)
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := w) (n := n) hc.contDiffAt (x := x)
    (mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  have h2 := norm_iteratedFDeriv_cutoffAt_le hM hD c (n + 1) (by omega) x
  calc ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ (cutoffAt c D) x w) x‖
      ≤ ‖w‖ * ‖iteratedFDeriv ℝ (n + 1) (cutoffAt c D) x‖ := h1
    _ ≤ ‖w‖ * (M * D⁻¹ ^ (n + 1)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
    _ = M * D⁻¹ * ‖w‖ * D⁻¹ ^ n := by ring

end Cutoff

/-! ## Bounds for the transport field -/

/-- The localized vector-potential correction `∇χ_D × A_a = v_a − χ_D Z_a`. -/
private def corr (c : Phys) (D ℓ : ℝ) (a : Coeff) (x : Phys) : Phys :=
  field c D ℓ a x - cutoffAt c D x • lead c ℓ a x

private theorem corr_apply (c : Phys) (D ℓ : ℝ) (a : Coeff) (x : Phys) (i : Fin 3) :
    corr c D ℓ a x i =
      fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 1) 1) * pot c ℓ a x (i + 2)
      - fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single (i + 2) 1) * pot c ℓ a x (i + 1) := by
  simp only [corr, PiLp.sub_apply, PiLp.smul_apply, field_apply, smul_eq_mul]
  ring

/-- The correction is of size `ℓ/D`, at scale `1/ℓ`. -/
private theorem scaleBdd_corr {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, n ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ n cutoff x‖ ≤ M) {D ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓD : ℓ ≤ D) (c : Phys) (a : Coeff) :
    ScaleBdd (corr c D ℓ a) (48 * M * ‖a‖ * (ℓ * D⁻¹)) ℓ⁻¹ := by
  have hD : 0 < D := hℓ.trans_le hℓD
  have hinv : D⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ hℓD
  have hterm : ∀ j k : Fin 3,
      ScaleBdd (fun x => fderiv ℝ (cutoffAt c D) x (EuclideanSpace.single j 1) * pot c ℓ a x k)
        (8 * M * ‖a‖ * (ℓ * D⁻¹)) ℓ⁻¹ := fun j k => by
    have h := (scaleBdd_fderiv_cutoffAt hM hD c (EuclideanSpace.single j 1)).smul
      (scaleBdd_pot_apply hℓ c a k) (by positivity) (by positivity) (inv_nonneg.2 hD.le) hinv
    have e : 4 * (M * D⁻¹ * ‖EuclideanSpace.single j (1 : ℝ)‖) * (ℓ * (2 * ‖a‖)) =
        8 * M * ‖a‖ * (ℓ * D⁻¹) := by
      simp
      ring
    rw [e] at h
    exact h
  have h3 : ScaleBdd (corr c D ℓ a)
      (3 * (8 * M * ‖a‖ * (ℓ * D⁻¹) + 8 * M * ‖a‖ * (ℓ * D⁻¹))) ℓ⁻¹ :=
    ScaleBdd.euclidean fun i => by
      simp only [corr_apply]
      exact (hterm (i + 1) (i + 2)).sub (hterm (i + 2) (i + 1))
  have e : 48 * M * ‖a‖ * (ℓ * D⁻¹) =
      3 * (8 * M * ‖a‖ * (ℓ * D⁻¹) + 8 * M * ‖a‖ * (ℓ * D⁻¹)) := by ring
  rw [e]
  exact h3

/-- One nonnegative constant for the derivative bounds of the field and for the size of the
correction. -/
private theorem exists_scaleBdd_field : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff), 0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 →
      ScaleBdd (field c D ℓ a) C ℓ⁻¹ ∧
        ∀ x, ‖field c D ℓ a x - cutoffAt c D x • lead c ℓ a x‖ ≤ C * ℓ / D := by
  obtain ⟨M, hM0, hM⟩ := exists_cutoff_bound
  refine ⟨72 * M, by positivity, fun c D ℓ a hℓ hℓD ha => ?_⟩
  have hD : 0 < D := hℓ.trans_le hℓD
  have hinv : D⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ hℓD
  have hℓD1 : ℓ * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hD).2 hℓD
  have hℓD0 : 0 ≤ ℓ * D⁻¹ := mul_nonneg hℓ.le (inv_nonneg.2 hD.le)
  have h1 : M * ‖a‖ ≤ M := mul_le_of_le_one_right hM0 ha
  have h2 : M * ‖a‖ * (ℓ * D⁻¹) ≤ M * (ℓ * D⁻¹) := mul_le_mul_of_nonneg_right h1 hℓD0
  have h3 : M * (ℓ * D⁻¹) ≤ M := mul_le_of_le_one_right hM0 hℓD1
  have hcorr := scaleBdd_corr hM0 hM hℓ hℓD c a
  have hlead : ScaleBdd (lead c ℓ a) (3 * (2 * ‖a‖)) ℓ⁻¹ :=
    ScaleBdd.euclidean (scaleBdd_lead_apply hℓ c a)
  have hmain := (scaleBdd_cutoffAt hM hD c).smul hlead hM0 (by positivity)
    (inv_nonneg.2 hD.le) hinv
  have e : field c D ℓ a = fun x => cutoffAt c D x • lead c ℓ a x + corr c D ℓ a x := by
    funext x
    simp [corr]
  constructor
  · rw [e]
    exact (hmain.add hcorr).mono (by nlinarith) (inv_nonneg.2 hℓ.le)
  · intro x
    calc ‖field c D ℓ a x - cutoffAt c D x • lead c ℓ a x‖ = ‖corr c D ℓ a x‖ := rfl
      _ ≤ 48 * M * ‖a‖ * (ℓ * D⁻¹) := (hcorr.bounds x).1
      _ ≤ 72 * M * ℓ / D := by
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg hM0 hℓD0]

/-- Uniform bounds (C6) for the transport field and its first two derivatives: `‖v_a‖ ≤ C`,
`‖D v_a‖ ≤ C/ℓ` and `‖D² v_a‖ ≤ C/ℓ²` whenever `0 < ℓ ≤ D` and `‖a‖ ≤ 1`. The constant does not
depend on the centre, the scales or the coefficient vector. -/
theorem field_bounds : ∃ C : ℝ, ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff), 0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 →
    ∀ x, ‖field c D ℓ a x‖ ≤ C ∧ ‖fderiv ℝ (field c D ℓ a) x‖ ≤ C / ℓ ∧
      ‖fderiv ℝ (fderiv ℝ (field c D ℓ a)) x‖ ≤ C / ℓ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_scaleBdd_field
  refine ⟨C, fun c D ℓ a hℓ hℓD ha x => ?_⟩
  obtain ⟨h0, h1, h2⟩ := (hC c D ℓ a hℓ hℓD ha).1.bounds x
  refine ⟨h0, ?_, ?_⟩
  · rwa [div_eq_mul_inv]
  · rwa [div_eq_mul_inv, ← inv_pow]

/-! ## Displacement along integral curves -/

/-- Displacement bound (C7): along any integral curve `γ` of the transport field, the position
at time `t` differs from the first-order reference point `γ(0) + t χ_D(γ(0)) Z_a(γ(0))` by at
most `C (|t| ℓ/D + t²/ℓ)`. The first term is the correction `v_a − χ_D Z_a` at the starting
point, the second is the variation of `v_a` along the curve. -/
theorem displacement_bound : ∃ C : ℝ, ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff), 0 < ℓ → ℓ ≤ D →
    ‖a‖ ≤ 1 → ∀ γ : ℝ → Phys, (∀ s, HasDerivAt γ (field c D ℓ a (γ s)) s) → ∀ t : ℝ,
      ‖γ t - (γ 0 + (t * cutoffAt c D (γ 0)) • lead c ℓ a (γ 0))‖ ≤
        C * (|t| * ℓ / D + t ^ 2 / ℓ) := by
  obtain ⟨C, hC0, hC⟩ := exists_scaleBdd_field
  refine ⟨C + C ^ 2, fun c D ℓ a hℓ hℓD ha γ hγ t => ?_⟩
  obtain ⟨hS, hsub⟩ := hC c D ℓ a hℓ hℓD ha
  have hD : 0 < D := hℓ.trans_le hℓD
  have hv0 : ∀ x, ‖field c D ℓ a x‖ ≤ C := fun x => (hS.bounds x).1
  have hv1 : ∀ x, ‖fderiv ℝ (field c D ℓ a) x‖ ≤ C * ℓ⁻¹ := fun x => (hS.bounds x).2.1
  have hCℓ : 0 ≤ C * ℓ⁻¹ := mul_nonneg hC0 (inv_nonneg.2 hℓ.le)
  -- the curve moves at speed at most `C`
  have h1 : ∀ s, ‖γ s - γ 0‖ ≤ C * |s| := fun s => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ)
      (f' := fun s => field c D ℓ a (γ s)) (s := Set.univ)
      (fun x _ => (hγ x).hasDerivWithinAt) (fun x _ => hv0 (γ x)) convex_univ
      (Set.mem_univ 0) (Set.mem_univ s)
    simpa using h
  -- the field is Lipschitz with constant `C/ℓ`
  have h2 : ∀ p q, ‖field c D ℓ a p - field c D ℓ a q‖ ≤ C * ℓ⁻¹ * ‖p - q‖ := fun p q =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun x _ => (hS.1.differentiable (by simp)).differentiableAt) (fun x _ => hv1 x)
      convex_univ (Set.mem_univ q) (Set.mem_univ p)
  obtain ⟨w, hw⟩ : ∃ w, w = field c D ℓ a (γ 0) := ⟨_, rfl⟩
  -- the curve minus its straight-line approximation with velocity `w`
  have hg : ∀ s, HasDerivAt (fun s => γ s - s • w) (field c D ℓ a (γ s) - w) s := fun s => by
    have h : HasDerivAt (fun s => γ s - s • w) (field c D ℓ a (γ s) - (1 : ℝ) • w) s :=
      (hγ s).fun_sub ((hasDerivAt_id s).smul_const w)
    rwa [one_smul] at h
  have h3 : ‖(γ t - t • w) - (γ 0 - (0 : ℝ) • w)‖ ≤ C * ℓ⁻¹ * (C * |t|) * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => γ s - s • w)
      (f' := fun s => field c D ℓ a (γ s) - w) (s := Set.uIcc 0 t)
      (fun s _ => (hg s).hasDerivWithinAt) (fun s hs => ?_) (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hst : |s| ≤ |t| := by
      rcases Set.mem_uIcc.1 hs with ⟨h0, ht⟩ | ⟨ht, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans ht)]
        exact ht
      · rw [abs_of_nonpos h0, abs_of_nonpos (ht.trans h0)]
        linarith
    calc ‖field c D ℓ a (γ s) - w‖ ≤ C * ℓ⁻¹ * ‖γ s - γ 0‖ := by rw [hw]; exact h2 _ _
      _ ≤ C * ℓ⁻¹ * (C * |s|) := mul_le_mul_of_nonneg_left (h1 s) hCℓ
      _ ≤ C * ℓ⁻¹ * (C * |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hC0) hCℓ
  have hsub0 : ‖w - cutoffAt c D (γ 0) • lead c ℓ a (γ 0)‖ ≤ C * ℓ / D := by
    rw [hw]
    exact hsub (γ 0)
  have key : γ t - (γ 0 + (t * cutoffAt c D (γ 0)) • lead c ℓ a (γ 0)) =
      ((γ t - t • w) - (γ 0 - (0 : ℝ) • w)) +
        t • (w - cutoffAt c D (γ 0) • lead c ℓ a (γ 0)) := by
    rw [zero_smul, sub_zero, smul_sub, mul_smul]
    abel
  have hA : 0 ≤ |t| * ℓ / D := by positivity
  have hB : 0 ≤ t ^ 2 / ℓ := by positivity
  rw [key]
  calc ‖(γ t - t • w) - (γ 0 - (0 : ℝ) • w) + t • (w - cutoffAt c D (γ 0) • lead c ℓ a (γ 0))‖
      ≤ ‖(γ t - t • w) - (γ 0 - (0 : ℝ) • w)‖ +
          ‖t • (w - cutoffAt c D (γ 0) • lead c ℓ a (γ 0))‖ := norm_add_le _ _
    _ ≤ C * ℓ⁻¹ * (C * |t|) * |t| + |t| * (C * ℓ / D) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsub0 (abs_nonneg t))
        simpa using h3
    _ = C ^ 2 * (t ^ 2 / ℓ) + C * (|t| * ℓ / D) := by
        rw [← sq_abs t]
        ring
    _ ≤ (C + C ^ 2) * (|t| * ℓ / D + t ^ 2 / ℓ) := by
        nlinarith [mul_nonneg hC0 hB, mul_nonneg (sq_nonneg C) hA]

end ThermalCrystals.Ground.Transport
