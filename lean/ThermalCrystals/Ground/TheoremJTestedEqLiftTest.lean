import ThermalCrystals.Ground.TheoremJTestedEqLiftAverage
import ThermalCrystals.Ground.AngularHardy

/-! # Transferring a radial chart test to a physical solid-harmonic test

A test `χ` on the joint chart `Chart d` that is radial in its first factor restricts, through
an isometric embedding `ι : ℝ³ → ℝ^{2d+3}` of the first factor, to the physical test
`ψ(x, y) = χ(ι x, y) Y(x)` on `Chart 0`, where `Y = sphHarm d a` is the solid harmonic.
Away from `x = 0` the chart Laplacian of `ψ` is the chart Laplacian of `χ` times `Y`: the
missing `2d` transverse directions of `ℝ^{2d+3}` are compensated by the Euler identity
`x · ∇Y = d Y` and `ΔY = 0`.
-/

noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground.AxisBootstrap

/-! ## Functions radial in the first factor -/

section Radial

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {χ : E × P → ℝ}

/-- Rotating `X` towards an orthogonal direction of the same length leaves a radial function
fixed; the first and second derivatives along that circle give the two radial identities. -/
theorem radial_circle (hχ : ContDiff ℝ ∞ χ)
    (rad : ∀ (X X' : E) (y : P), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y))
    {X u : E} (hXu : ⟪X, u⟫_ℝ = 0) (hn : ‖u‖ = ‖X‖) (y : P) :
    fderiv ℝ χ (X, y) (u, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ χ) (X, y) (u, 0) (u, 0) = fderiv ℝ χ (X, y) (X, 0) := by
  let c : ℝ → E × P := fun t => (Real.cos t • X + Real.sin t • u, y)
  let c' : ℝ → E × P := fun t => (-Real.sin t • X + Real.cos t • u, 0)
  have hc (t : ℝ) : HasDerivAt c (c' t) t :=
    (((Real.hasDerivAt_cos t).smul_const X).add ((Real.hasDerivAt_sin t).smul_const u)).prodMk
      (hasDerivAt_const t y)
  have hnorm (t : ℝ) : ‖Real.cos t • X + Real.sin t • u‖ = ‖X‖ := by
    have h2 : ‖Real.cos t • X + Real.sin t • u‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hXu, hn, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hconst (t : ℝ) : χ (c t) = χ (X, y) := rad _ _ _ (hnorm t)
  have first (t : ℝ) : fderiv ℝ χ (c t) (c' t) = 0 := by
    have h1 := ((hχ.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t (hc t)
    have h2 : HasDerivAt (χ ∘ c) 0 t := by
      have : χ ∘ c = fun _ => χ (X, y) := funext hconst
      rw [this]
      exact hasDerivAt_const t _
    exact h1.unique h2
  let gX := fun z : E × P => fderiv ℝ χ z (X, 0)
  let gU := fun z : E × P => fderiv ℝ χ z (u, 0)
  have key (t : ℝ) : fderiv ℝ χ (c t) (c' t) = -Real.sin t * gX (c t) + Real.cos t * gU (c t) := by
    have e : c' t = (-Real.sin t) • ((X, 0) : E × P) + Real.cos t • (u, 0) := by simp [c']
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hX := ((contDiff_fderiv_dir hχ (X, 0)).differentiable (by simp)
    (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have hU := ((contDiff_fderiv_dir hχ (u, 0)).differentiable (by simp)
    (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have hsum := ((Real.hasDerivAt_sin 0).neg.mul hX).add ((Real.hasDerivAt_cos 0).mul hU)
  have hzero : HasDerivAt (fun t => -Real.sin t * gX (c t) + Real.cos t * gU (c t)) 0 0 := by
    have : (fun t => -Real.sin t * gX (c t) + Real.cos t * gU (c t)) = fun _ => 0 :=
      funext fun t => (key t).symm.trans (first t)
    rw [this]
    exact hasDerivAt_const 0 _
  have h := hsum.unique hzero
  have e0 : c 0 = (X, y) := by simp [c]
  have e1 : c' 0 = (u, 0) := by simp [c']
  refine ⟨by simpa [e0, e1] using first 0, ?_⟩
  simp only [Function.comp_apply, e0, e1, Pi.neg_apply, Real.sin_zero, Real.cos_zero, neg_zero,
    zero_mul, one_mul, zero_add] at h
  rw [fderiv_fderiv_dir hχ (X, y) (u, 0) (u, 0)] at h
  linarith

/-- The first-factor derivative of a radial function vanishes orthogonally to `X`. -/
theorem radial_fderiv_perp (hχ : ContDiff ℝ ∞ χ)
    (rad : ∀ (X X' : E) (y : P), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y))
    {X u : E} (hX : X ≠ 0) (hXu : ⟪X, u⟫_ℝ = 0) (y : P) : fderiv ℝ χ (X, y) (u, 0) = 0 := by
  by_cases hu : u = 0
  · subst hu
    rw [Prod.mk_zero_zero, map_zero]
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  let s := ‖X‖ / ‖u‖
  have hs : s ≠ 0 := (div_pos hXn hun).ne'
  have h := (radial_circle hχ rad (u := s • u) (by rw [real_inner_smul_right, hXu, mul_zero])
    (by rw [norm_smul, Real.norm_of_nonneg (div_pos hXn hun).le, div_mul_cancel₀ _ hun.ne']) y).1
  have e : ((s • u, 0) : E × P) = s • (u, 0) := by simp
  rw [e, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hs

/-- The first-factor gradient of a radial function is parallel to `X`. -/
theorem radial_fderiv_eq (hχ : ContDiff ℝ ∞ χ)
    (rad : ∀ (X X' : E) (y : P), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y))
    {X : E} (hX : X ≠ 0) (u : E) (y : P) :
    fderiv ℝ χ (X, y) (u, 0) = ⟪u, X⟫_ℝ / ‖X‖ ^ 2 * fderiv ℝ χ (X, y) (X, 0) := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  let c := ⟪u, X⟫_ℝ / ‖X‖ ^ 2
  have hw : ⟪X, u - c • X⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    simp only [c]
    field_simp
    ring
  have e : ((u, 0) : E × P) = (u - c • X, 0) + c • (X, 0) := by simp
  rw [e, map_add, radial_fderiv_perp hχ rad hX hw, map_smul, smul_eq_mul, zero_add]

/-- The second derivative of a radial function in a unit direction orthogonal to `X`. -/
theorem radial_fderiv2_perp (hχ : ContDiff ℝ ∞ χ)
    (rad : ∀ (X X' : E) (y : P), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y))
    {X u : E} (hX : X ≠ 0) (hXu : ⟪X, u⟫_ℝ = 0) (hu : ‖u‖ = 1) (y : P) :
    fderiv ℝ (fderiv ℝ χ) (X, y) (u, 0) (u, 0) = fderiv ℝ χ (X, y) (X, 0) / ‖X‖ ^ 2 := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h := (radial_circle hχ rad (u := ‖X‖ • u) (by rw [real_inner_smul_right, hXu, mul_zero])
    (by rw [norm_smul, hu, mul_one, norm_norm]) y).2
  have e : ((‖X‖ • u, 0) : E × P) = ‖X‖ • (u, 0) := by simp
  rw [e, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at h
  rw [eq_div_iff (by positivity), ← h]
  ring

end Radial

/-! ## The coordinate embedding of the physical factor -/

variable {d : ℕ}

/-- The first three coordinates of `ℝ^{2d+3}`. -/
def tagIndex (d : ℕ) : Fin 3 → Fin (2*d+1+2) := Fin.castLE (by omega)

theorem tagIndex_injective (d : ℕ) : Function.Injective (tagIndex d) := Fin.castLE_injective _

/-- The isometric embedding `ℝ³ → ℝ^{2d+3}` onto the first three coordinates. -/
def tagEmbed (d : ℕ) : Phys →L[ℝ] Dim (2*d+1) :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (tagIndex d i) (1 : ℝ))

theorem tagEmbed_apply (x : Phys) :
    tagEmbed d x = ∑ i : Fin 3, x i • EuclideanSpace.single (tagIndex d i) (1 : ℝ) := by
  simp [tagEmbed]

theorem tagEmbed_coord (x : Phys) (k : Fin (2*d+1+2)) :
    tagEmbed d x k = ∑ i : Fin 3, if k = tagIndex d i then x i else 0 := by
  rw [tagEmbed_apply]
  simp [Pi.single_apply]

theorem tagEmbed_coord_tag (x : Phys) (j : Fin 3) : tagEmbed d x (tagIndex d j) = x j := by
  rw [tagEmbed_coord]
  simp [(tagIndex_injective d).eq_iff]

theorem tagEmbed_coord_off (x : Phys) {k : Fin (2*d+1+2)} (hk : k ∉ range (tagIndex d)) :
    tagEmbed d x k = 0 := by
  rw [tagEmbed_coord]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact ite_eq_right_iff.2 fun h => (hk ⟨i, h.symm⟩).elim

theorem inner_tagEmbed (x v : Phys) : ⟪tagEmbed d x, tagEmbed d v⟫_ℝ = ⟪x, v⟫_ℝ := by
  conv_lhs => rw [tagEmbed_apply x]
  simp only [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    tagEmbed_coord_tag]
  simp [PiLp.inner_apply, mul_comm]

theorem norm_tagEmbed (x : Phys) : ‖tagEmbed d x‖ = ‖x‖ := by
  have h := inner_tagEmbed (d := d) x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem tagEmbed_single (i : Fin 3) :
    tagEmbed d (EuclideanSpace.single i 1) = EuclideanSpace.single (tagIndex d i) 1 := by
  rw [tagEmbed_apply]
  simp [PiLp.single_apply]

/-- The embedding on both factors of the physical chart. -/
def tagJoin (d : ℕ) : Chart 0 →L[ℝ] Chart d :=
  (tagEmbed d).prodMap (ContinuousLinearMap.id ℝ (Dim 1))

theorem tagJoin_apply (p : Chart 0) : tagJoin d p = (tagEmbed d p.1, p.2) := rfl

theorem norm_tagJoin (p : Chart 0) : ‖tagJoin d p‖ = ‖p‖ := by
  simp only [tagJoin_apply, Prod.norm_def, norm_tagEmbed]

/-! ## The transferred test -/

/-- The physical test `ψ(x, y) = χ(ι x, y) Y_{d,a}(x)`. -/
def liftTest (d : ℕ) (a : Fin (2*d+1)) (χ : Chart d → ℝ) (p : Chart 0) : ℝ :=
  χ (tagJoin d p) * sphHarm d a p.1

theorem liftTest_contDiff (a : Fin (2*d+1)) {χ : Chart d → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (liftTest d a χ) :=
  (hχ.comp (tagJoin d).contDiff).mul
    ((contDiff_peval (sphHarmPoly d a)).comp contDiff_fst)

/-- Compact support in a centred ball transfers to the physical chart. -/
theorem liftTest_tsupport (a : Fin (2*d+1)) {χ : Chart d → ℝ} (hc : HasCompactSupport χ)
    {ρ : ℝ} (hin : tsupport χ ⊆ ball 0 ρ) :
    HasCompactSupport (liftTest d a χ) ∧ tsupport (liftTest d a χ) ⊆ ball 0 ρ := by
  have hs : Function.support (liftTest d a χ) ⊆ tagJoin d ⁻¹' tsupport χ := fun p hp =>
    subset_tsupport χ (left_ne_zero_of_mul hp)
  have ht : tsupport (liftTest d a χ) ⊆ tagJoin d ⁻¹' tsupport χ :=
    closure_minimal hs ((isClosed_tsupport χ).preimage (tagJoin d).continuous)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Chart d)).mp hc.isBounded
  have hb : tagJoin d ⁻¹' tsupport χ ⊆ closedBall 0 R := fun p hp => by
    have := hR hp
    simpa [mem_closedBall, norm_tagJoin] using this
  refine ⟨(isCompact_closedBall (0 : Chart 0) R).of_isClosed_subset (isClosed_tsupport _)
    (ht.trans hb), fun p hp => ?_⟩
  have := hin (ht hp)
  simpa [mem_ball, norm_tagJoin] using this

/-! ## The Laplacian of the transferred test -/

/-- Product rule for the second directional derivative. -/
theorem fderiv_dir2_mul {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f g : Q → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z v : Q) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => f y * g y) x v) z v =
      fderiv ℝ (fun x => fderiv ℝ f x v) z v * g z + 2 * (fderiv ℝ f z v * fderiv ℝ g z v) +
        f z * fderiv ℝ (fun x => fderiv ℝ g x v) z v := by
  have e : (fun x => fderiv ℝ (fun y => f y * g y) x v) =
      fun x => fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    funext x
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 := ((contDiff_fderiv_dir hf v).differentiable (by simp) z).hasFDerivAt.mul
    (hg.differentiable (by simp) z).hasFDerivAt
  have h2 := (hf.differentiable (by simp) z).hasFDerivAt.mul
    ((contDiff_fderiv_dir hg v).differentiable (by simp) z).hasFDerivAt
  rw [e, show (fun x => fderiv ℝ f x v * g x + f x * fderiv ℝ g x v) =
    ((fun x => fderiv ℝ f x v) * g + f * fun x => fderiv ℝ g x v) from rfl, (h1.add h2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `ΔY = 0` for the solid harmonic, in the coordinate form of the chart Laplacian. -/
theorem sum_fderiv2_sphHarm (a : Fin (2*d+1)) (x : Phys) :
    ∑ i : Fin 3, fderiv ℝ (fun w => fderiv ℝ (sphHarm d a) w (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0 := by
  have h (i : Fin 3) : (fun w => fderiv ℝ (sphHarm d a) w (EuclideanSpace.single i 1)) =
      peval (pderiv i (sphHarmPoly d a)) := funext fun w => fderiv_peval_single _ w i
  simp only [h, fderiv_peval_single]
  have hδ := congrArg (fun q => peval q x) (polyLap_sphHarmPoly d a)
  simpa only [polyLap_apply, peval_sum, peval_zero] using hδ

/-- Euler's identity for the solid harmonic, in derivative form. -/
theorem sum_coord_fderiv_sphHarm (a : Fin (2*d+1)) (x : Phys) :
    ∑ i : Fin 3, x i * fderiv ℝ (sphHarm d a) x (EuclideanSpace.single i 1) =
      d * sphHarm d a x := by
  change ∑ i : Fin 3, x i * fderiv ℝ (peval (sphHarmPoly d a)) x (EuclideanSpace.single i 1) =
    d * peval (sphHarmPoly d a) x
  simp only [fderiv_peval_single]
  exact peval_euler (isHomogeneous_sphHarmPoly d a) x

/-- Away from `x = 0`, the chart Laplacian of the transferred test is the transferred chart
Laplacian of a test radial in its first factor. -/
theorem laplacian_liftTest (a : Fin (2*d+1)) {χ : Chart d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (rad : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y))
    {p : Chart 0} (hp : p.1 ≠ 0) :
    laplacian (liftTest d a χ) p = laplacian χ (tagJoin d p) * sphHarm d a p.1 := by
  set J := tagJoin d with hJ
  set x : Phys := p.1 with hx0
  set q := J p with hq
  set Y := sphHarm d a with hYdef
  set D1 := fderiv ℝ χ q with hD1
  set D2 := fderiv ℝ (fderiv ℝ χ) q with hD2
  have hY : ContDiff ℝ ∞ Y := contDiff_peval (sphHarmPoly d a)
  let fst0 : Chart 0 →L[ℝ] Phys := ContinuousLinearMap.fst ℝ (Dim (2*0+1)) (Dim 1)
  have hF : ContDiff ℝ ∞ (fun w : Chart 0 => χ (J w)) := hχ.comp J.contDiff
  have hG : ContDiff ℝ ∞ (fun w : Chart 0 => Y (fst0 w)) := hY.comp fst0.contDiff
  have term (v : Chart 0) : fderiv ℝ (fun z => fderiv ℝ (liftTest d a χ) z v) p v =
      D2 (J v) (J v) * Y x + 2 * (D1 (J v) * fderiv ℝ Y x v.1) +
        χ q * fderiv ℝ (fun w => fderiv ℝ Y w v.1) x v.1 := by
    rw [show liftTest d a χ = fun y => χ (J y) * Y (fst0 y) from rfl, fderiv_dir2_mul hF hG p v,
      fderiv_dir2_comp_clm J hχ, fderiv_fderiv_dir hχ,
      fderiv_dir_comp_clm J (hχ.differentiable (by simp)),
      fderiv_dir_comp_clm fst0 (hY.differentiable (by simp)), fderiv_dir2_comp_clm fst0 hY]
    rfl
  have term' (v : Chart d) : fderiv ℝ (fun w => fderiv ℝ χ w v) q v = D2 v v :=
    fderiv_fderiv_dir hχ q v v
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hp
  have hιx : tagEmbed d x ≠ 0 := by
    rw [← norm_pos_iff, norm_tagEmbed]
    exact hxn
  have hqx : q = (tagEmbed d x, p.2) := rfl
  -- the three identities
  have hrad := radial_fderiv_eq hχ rad hιx
  have hgrad : ∑ i : Fin 3, D1 (EuclideanSpace.single (tagIndex d i) 1, 0) *
      fderiv ℝ Y x (EuclideanSpace.single i 1) = D1 (tagEmbed d x, 0) / ‖x‖ ^ 2 * (d * Y x) := by
    rw [← sum_coord_fderiv_sphHarm a x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD1, hqx, hrad, EuclideanSpace.inner_single_left, tagEmbed_coord_tag, norm_tagEmbed]
    simp only [map_one, one_mul]
    ring
  have hperp (k : Fin (2*d+1+2)) (hk : k ∉ range (tagIndex d)) :
      D2 (EuclideanSpace.single k 1, 0) (EuclideanSpace.single k 1, 0) =
        D1 (tagEmbed d x, 0) / ‖x‖ ^ 2 := by
    rw [hD2, hD1, hqx, radial_fderiv2_perp hχ rad hιx, norm_tagEmbed]
    · rw [real_inner_comm, EuclideanSpace.inner_single_left, tagEmbed_coord_off x hk]
      simp
    · simp
  have hsplit :
      ∑ k : Fin (2*d+1+2), D2 (EuclideanSpace.single k 1, 0) (EuclideanSpace.single k 1, 0) =
      ∑ i : Fin 3, D2 (EuclideanSpace.single (tagIndex d i) 1, 0)
        (EuclideanSpace.single (tagIndex d i) 1, 0) + 2 * d * (D1 (tagEmbed d x, 0) / ‖x‖ ^ 2) := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.image (tagIndex d)),
      Finset.sum_image (fun i _ j _ h => tagIndex_injective d h)]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => D1 (tagEmbed d x, 0) / ‖x‖ ^ 2) fun k hk => hperp k
      (by simpa using hk), Finset.sum_const, Finset.card_compl,
      Finset.card_image_of_injective _ (tagIndex_injective d), Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, show 2*d+1+2-3 = 2*d by omega]
    push_cast
    ring
  have hharm := sum_fderiv2_sphHarm a x
  -- expand both Laplacians
  have L1 : laplacian (liftTest d a χ) p = ∑ i : Coord 0, (D2 (J (axis i)) (J (axis i)) * Y x +
      2 * (D1 (J (axis i)) * fderiv ℝ Y x (axis i).1) +
        χ q * fderiv ℝ (fun w => fderiv ℝ Y w (axis i).1) x (axis i).1) :=
    Finset.sum_congr rfl fun i _ => term _
  have L2 : laplacian χ q = ∑ i : Coord d, D2 (axis i) (axis i) :=
    Finset.sum_congr rfl fun i _ => term' _
  rw [L1, L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hl (i : Fin (2*0+3)) : J (axis (Sum.inl i : Coord 0)) =
      (EuclideanSpace.single (tagIndex d i) 1, 0) := by
    rw [hJ, tagJoin_apply]
    simp only [axis, EuclideanSpace.basisFun_apply]
    exact congrArg (·, (0 : Dim 1)) (tagEmbed_single i)
  have hr (j : Fin 3) : J (axis (Sum.inr j : Coord 0)) = axis (Sum.inr j : Coord d) := by
    rw [hJ, tagJoin_apply]
    simp [axis]
  simp only [hl, hr]
  simp only [axis, EuclideanSpace.basisFun_apply, map_zero, mul_zero, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination (2 : ℝ) * hgrad + χ q * hharm - Y x * hsplit

end ThermalCrystals.Ground.AxisBootstrap
