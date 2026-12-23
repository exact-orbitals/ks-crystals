module

public import ThermalCrystals.Ground.LocalTwistGeometry
public import ThermalCrystals.Ground.LocalFlowEnergies

/-! # The velocity field of the local rotation -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.AveragedRotation
open Transport

/-- The generator of the rotations about the third axis. -/
def twistJ : Phys →L[ℝ] Phys :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z : Phys => !₂[-z 1, z 0, 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp; ring
      map_smul' := by
        intro r x
        ext i
        fin_cases i <;> simp }

theorem twistJ_apply (z : Phys) : twistJ z = !₂[-z 1, z 0, 0] := rfl

theorem localTwist_zero (ℓ : ℝ) (f : Phys → ℝ) (z : Phys) : localTwist ℓ 0 f z = z := by
  ext i
  fin_cases i <;> simp [localTwist]

/-- The twist preserves the distance from the origin. -/
theorem localTwist_norm (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) :
    ‖localTwist ℓ t f z‖ = ‖z‖ := by
  let α := (t / ℓ) * f z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  change (Real.cos α * z 0 - Real.sin α * z 1) ^ 2 +
    (Real.sin α * z 0 + Real.cos α * z 1) ^ 2 + z 2 ^ 2 = _
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.sin_sq_add_cos_sq α

/-- The time derivative of the twist at a fixed point. -/
theorem localTwist_deriv (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) :
    HasDerivAt (fun s => localTwist ℓ s f z)
      ((1 / ℓ * f z) • twistJ (localTwist ℓ t f z)) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  let p := fun s => (fun i : Fin 3 => localTwist ℓ s f z i)
  let v := (1 / ℓ * f z) • twistJ (localTwist ℓ t f z)
  have h : HasDerivAt p (fun i => v i) t := by
    have hα := ((hasDerivAt_id' t).div_const ℓ).mul_const (f z)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun s => Real.cos (s / ℓ * f z) * z 0 -
        Real.sin (s / ℓ * f z) * z 1) ((1 / ℓ * f z) *
          (-(Real.sin (t / ℓ * f z) * z 0 + Real.cos (t / ℓ * f z) * z 1))) t
      convert (hα.cos.mul_const (z 0)).sub (hα.sin.mul_const (z 1)) using 1
      ring
    · change HasDerivAt (fun s => Real.sin (s / ℓ * f z) * z 0 +
        Real.cos (s / ℓ * f z) * z 1) ((1 / ℓ * f z) *
          (Real.cos (t / ℓ * f z) * z 0 - Real.sin (t / ℓ * f z) * z 1)) t
      convert (hα.sin.mul_const (z 0)).add (hα.cos.mul_const (z 1)) using 1
      ring
    · change HasDerivAt (fun _ : ℝ => z 2) ((1 / ℓ * f z) * 0) t
      rw [mul_zero]
      exact hasDerivAt_const _ _
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- The velocity field of the twist with the angle profile `f`. -/
def twistGenerator (f : Phys → ℝ) (z : Phys) := f z • twistJ z

private theorem twistJ_trace : LinearMap.trace ℝ Phys twistJ.toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_left, map_one, one_mul, Fin.sum_univ_three]
  simp [twistJ_apply, EuclideanSpace.single]

/-- The velocity field of the twist with a radial angle profile has zero divergence. -/
theorem twistGenerator_trace {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y) (z : Phys) :
    LinearMap.trace ℝ Phys (fderiv ℝ (twistGenerator f) z).toLinearMap = 0 := by
  have hdf := (hf.differentiable (by norm_num) z).hasFDerivAt
  have ht : HasDerivAt (fun s => localTwist 1 s (fun _ => 1) z) (twistJ z) 0 := by
    simpa only [localTwist_zero, div_one, mul_one, one_smul] using
      localTwist_deriv 1 0 (fun _ => 1) z
  have hc : HasDerivAt (fun _ : ℝ => f z) (fderiv ℝ f z (twistJ z)) 0 := by
    have hdf' := (hf.differentiable (by norm_num)
      (localTwist 1 0 (fun _ => 1) z)).hasFDerivAt
    have h := hdf'.comp_hasDerivAt 0 ht
    have he : f ∘ (fun s => localTwist 1 s (fun _ => 1) z) = (fun _ : ℝ => f z) :=
      funext fun s => hrad _ _ (localTwist_norm _ _ _ _)
    rw [he, localTwist_zero] at h
    exact h
  have hz := hc.unique (hasDerivAt_const (0 : ℝ) (f z))
  have hd : fderiv ℝ (twistGenerator f) z =
      f z • twistJ + (fderiv ℝ f z).smulRight (twistJ z) :=
    (hdf.smul twistJ.hasFDerivAt).fderiv
  rw [hd]
  change LinearMap.trace ℝ Phys (f z • twistJ.toLinearMap +
    (fderiv ℝ f z).toLinearMap.smulRight (twistJ z)) = 0
  rw [map_add, map_smul, LinearMap.trace_smulRight, twistJ_trace, smul_zero, zero_add]
  exact hz

/-- The velocity field of the rotation with centre `a`, scale `ℓ` and orientation `rotDir`. -/
def twistVelocity (ℓ : ℝ) (f : Phys → ℝ) (a : Phys) (rotDir : RotationGroup) (x : Phys) :=
  rotationAction rotDir (twistGenerator f (ℓ⁻¹ • (rotationAction rotDir).symm (x - a)))

/-- The velocity field vanishes outside the ball of radius `ℓ` about `a`. -/
theorem twistVelocity_support {f : Phys → ℝ} (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Phys) (rotDir : RotationGroup) (x : Phys) (hx : ℓ ≤ ‖x - a‖) :
    twistVelocity ℓ f a rotDir x = 0 := by
  have hz : 1 ≤ ‖ℓ⁻¹ • (rotationAction rotDir).symm (x - a)‖ := by
    rw [norm_smul, (rotationAction rotDir).symm.norm_map, Real.norm_of_nonneg (by positivity),
      le_inv_mul_iff₀ hℓ, mul_one]
    exact hx
  rw [twistVelocity, twistGenerator, hoff _ hz, zero_smul, map_zero]

set_option maxHeartbeats 1400000 in
private theorem twist_scaled_deriv (U : Phys ≃ₗᵢ[ℝ] Phys) (ℓ : ℝ) (a : Phys)
    (F : Phys → Phys) (hF : ContDiff ℝ 2 F) (x u : Phys) :
    fderiv ℝ (fun p : Phys => U (F (ℓ⁻¹ • U.symm (p - a)))) x u =
      U (fderiv ℝ F (ℓ⁻¹ • U.symm (x - a)) (ℓ⁻¹ • U.symm u)) := by
  let A : Phys →L[ℝ] Phys := U.toContinuousLinearEquiv.toContinuousLinearMap
  let B : Phys →L[ℝ] Phys := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : Phys →L[ℝ] Phys := ℓ⁻¹ • B
  let y : Phys → Phys := fun p => L (p - a)
  have htrans : HasFDerivAt (fun p : Phys => p - a) (ContinuousLinearMap.id ℝ Phys) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have hy : HasFDerivAt y L x :=
    (L.hasFDerivAt.comp x htrans).congr_fderiv (ContinuousLinearMap.comp_id L)
  have hdy : HasFDerivAt (F ∘ y) ((fderiv ℝ F (y x)).comp L) x :=
    ((hF.differentiable (by norm_num) (y x)).hasFDerivAt.comp x hy)
  have hd : HasFDerivAt (A ∘ (F ∘ y)) (A.comp ((fderiv ℝ F (y x)).comp L)) x :=
    A.hasFDerivAt.comp x hdy
  exact congrArg (fun D : Phys →L[ℝ] Phys => D u) hd.fderiv

set_option maxHeartbeats 1400000 in
private theorem twist_scaled_norm (U : Phys ≃ₗᵢ[ℝ] Phys) {ℓ C : ℝ}
    (hℓ : 0 < ℓ) (hC : 0 ≤ C) (D L : Phys →L[ℝ] Phys)
    (hd : ∀ u, D u = U (L (ℓ⁻¹ • U.symm u))) (hL : ‖L‖ ≤ C) :
    ‖D‖ ≤ C / ℓ := by
  refine D.opNorm_le_bound (div_nonneg hC hℓ.le) ?_
  intro u
  rw [hd u, U.norm_map]
  refine (L.le_of_opNorm_le hL (ℓ⁻¹ • U.symm u)).trans_eq ?_
  rw [norm_smul, U.symm.norm_map, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),
    div_eq_mul_inv, mul_assoc]

set_option maxHeartbeats 1400000 in
private theorem twist_scaled_trace (U : Phys ≃ₗᵢ[ℝ] Phys) (ℓ : ℝ) (D L : Phys →L[ℝ] Phys)
    (hd : ∀ u, D u = U (L (ℓ⁻¹ • U.symm u)))
    (hL : LinearMap.trace ℝ Phys L.toLinearMap = 0) :
    LinearMap.trace ℝ Phys D.toLinearMap = 0 := by
  have he : D.toLinearMap = ℓ⁻¹ • U.toLinearEquiv.conj L.toLinearMap := by
    apply LinearMap.ext
    intro u
    change D u = ℓ⁻¹ • U (L (U.symm u))
    rw [hd u, map_smul, map_smul]
  rw [he, map_smul, LinearMap.trace_conj', hL, smul_zero]

set_option maxHeartbeats 800000 in
private theorem twist_compact_derivative_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ B : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ B :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by norm_num))

set_option maxHeartbeats 800000 in
private theorem twist_compact_flowField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {K : ℝ} (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v)
    (hb : ∀ x, ‖fderiv ℝ v x‖ ≤ K) : ∃ K₂ : ℝ, FlowField v K K₂ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  obtain ⟨K₂, hb₂⟩ := twist_compact_derivative_bound (fderiv ℝ v) hd (hc.fderiv ℝ)
  exact ⟨K₂, hv, hb, hb₂⟩

set_option maxHeartbeats 800000 in
private theorem twist_scaled_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (F : E → E) (hF : ContDiff ℝ 2 F) (ℓ : ℝ) (a : E) :
    ContDiff ℝ 2 (fun x : E => U (F (ℓ⁻¹ • U.symm (x - a)))) := by
  have hU : ContDiff ℝ 2 (fun x : E => U x) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hB : ContDiff ℝ 2 (fun x : E => U.symm x) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hy : ContDiff ℝ 2 (fun x : E => U.symm (x - a)) :=
    hB.comp (contDiff_id.sub (contDiff_const (c := a)))
  have hs : ContDiff ℝ 2 (fun x : E => ℓ⁻¹ • U.symm (x - a)) := hy.const_smul (ℓ⁻¹)
  exact hU.comp (hF.comp hs)

private theorem twist_velocity_compact {f : Phys → ℝ} (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Phys) (rotDir : RotationGroup) :
    HasCompactSupport (twistVelocity ℓ f a rotDir) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a ℓ) ?_
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  by_contra! h
  exact hx (twistVelocity_support hoff hℓ a rotDir x h.le)

set_option maxHeartbeats 800000 in
/-- One constant bounds the first derivative of the velocity for all centres and orientations, with
the scaling in `ℓ`. -/
theorem twistVelocity_bounds {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y) (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0) :
    ∃ C ≥ (0 : ℝ), ∀ ℓ > (0 : ℝ), ∀ a rotDir, ∃ K₂ : ℝ,
      let v := twistVelocity ℓ f a rotDir
      FlowField v (C / ℓ) K₂ ∧
      ∀ x, LinearMap.trace ℝ Phys (fderiv ℝ v x : Phys →ₗ[ℝ] Phys) = 0 := by
  let F := twistGenerator f
  have hF : ContDiff ℝ 2 F := hf.smul twistJ.contDiff
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) 1) ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    exact hz (by simp only [F, twistGenerator, hoff z h.le, zero_smul])
  obtain ⟨C, hC⟩ := (hFc.fderiv ℝ).exists_bound_of_continuous
    (hF.continuous_fderiv (by norm_num))
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC₀, ?_⟩
  intro ℓ hℓ a rotDir
  let U := rotationAction rotDir
  let y : Phys → Phys := fun x => ℓ⁻¹ • U.symm (x - a)
  let v := twistVelocity ℓ f a rotDir
  have hd (x u : Phys) : fderiv ℝ v x u =
      U (fderiv ℝ F (y x) (ℓ⁻¹ • U.symm u)) :=
    twist_scaled_deriv U ℓ a F hF x u
  have hbound (x : Phys) : ‖fderiv ℝ v x‖ ≤ C / ℓ :=
    twist_scaled_norm U hℓ hC₀ (fderiv ℝ v x) (fderiv ℝ F (y x)) (hd x) (hC (y x))
  have htrace (x : Phys) : LinearMap.trace ℝ Phys (fderiv ℝ v x).toLinearMap = 0 :=
    twist_scaled_trace U ℓ (fderiv ℝ v x) (fderiv ℝ F (y x)) (hd x)
      (twistGenerator_trace hf hrad (y x))
  obtain ⟨K₂, hfield⟩ := twist_compact_flowField (v := v) (K := C / ℓ)
    (twist_scaled_smooth U F hF ℓ a) (twist_velocity_compact hoff hℓ a rotDir) hbound
  exact ⟨K₂, hfield, htrace⟩

/-- The local rotations are the flow of the velocity field. -/
theorem compactTwist_isFlowOf {f : Phys → ℝ}
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Phys) (rotDir : RotationGroup) :
    IsFlowOf (twistVelocity ℓ f a rotDir)
      (fun t x => x + rotationAction rotDir (twistDisplacement ℓ t f
        (ℓ⁻¹ • (rotationAction rotDir).symm (x - a)))) := by
  constructor
  · intro x
    simp only [twistDisplacement, localTwist_zero, sub_self, smul_zero, map_zero, add_zero]
  intro t x
  let U := rotationAction rotDir
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  let z := ℓ⁻¹ • U.symm (x - a)
  let w := localTwist ℓ t f z
  have hw : ℓ⁻¹ • U.symm ((x + U (twistDisplacement ℓ t f z)) - a) = w := by
    rw [show (x + U (twistDisplacement ℓ t f z)) - a =
      (x - a) + U (twistDisplacement ℓ t f z) by abel,
      map_add, U.symm_apply_apply, smul_add, twistDisplacement, inv_smul_smul₀ hℓ.ne']
    change z + (w - z) = w
    abel
  have he : twistVelocity ℓ f a rotDir (x + U (twistDisplacement ℓ t f z)) =
      A (ℓ • ((1 / ℓ * f z) • twistJ w)) := by
    change U (twistGenerator f (ℓ⁻¹ • U.symm ((x + U (twistDisplacement ℓ t f z)) - a))) =
      U (ℓ • ((1 / ℓ * f z) • twistJ w))
    rw [hw, twistGenerator, hrad w z (localTwist_norm ℓ t f z),
      smul_smul, ← mul_assoc, one_div, mul_inv_cancel₀ hℓ.ne', one_mul]
  have hd := ((localTwist_deriv ℓ t f z).sub_const z).const_smul ℓ
  change HasDerivAt (fun s => x + U (twistDisplacement ℓ s f z))
    (twistVelocity ℓ f a rotDir (x + U (twistDisplacement ℓ t f z))) t
  rw [he]
  exact (A.hasFDerivAt.comp_hasDerivAt t hd).const_add x

/-- The local rotations form a volume-preserving local flow supported in every ball that contains
the ball of radius `ℓ` about the centre. -/
theorem compactTwist_localFlow {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y) (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0) :
    ∃ C ≥ (0 : ℝ), ∀ ℓ > (0 : ℝ), ∀ a rotDir, ∃ K₂ : ℝ,
      ∀ (c : Phys) (R : ℝ), ‖a - c‖ + ℓ ≤ R →
        LocalFlow c R (C / ℓ) K₂ (twistVelocity ℓ f a rotDir)
          (fun t x => x + rotationAction rotDir (twistDisplacement ℓ t f
            (ℓ⁻¹ • (rotationAction rotDir).symm (x - a)))) := by
  obtain ⟨C, hC, h⟩ := twistVelocity_bounds hf hrad hoff
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ a rotDir
  obtain ⟨K₂, hfield, htrace⟩ := h ℓ hℓ a rotDir
  refine ⟨K₂, ?_⟩
  intro c R hR
  refine ⟨hfield, compactTwist_isFlowOf hrad hℓ a rotDir, htrace, ?_⟩
  intro x hx
  apply twistVelocity_support hoff hℓ
  linarith [norm_sub_le_norm_sub_add_norm_sub x a c]

end ThermalCrystals.Ground.AveragedRotation
