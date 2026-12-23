module

public import ThermalCrystals.Ground.PeriodizedColumnCompactWeak
public import ThermalCrystals.Ground.GaussianScaledColumnEnergy

/-!
# The weak gradient of the periodized column

Every test is handled with a cutoff equal to one near its support, so no global square integrability
is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem fderiv_eq_zero_outside_tsupport {f : Phys → ℝ} {x : Phys}
    (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 := by
  have hf : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hf.fderiv_eq, fderiv_const_apply]

/-- The periodized partial derivatives are the weak partial derivatives of the periodized column. -/
theorem GroundCell.periodizedColumn_weakGradient (E : GroundCell M l hl) :
    HasHilbertWeakGradient ((Λ.supercell l hl).lift E.column)
      (fun k => (Λ.supercell l hl).lift (E.columnGrad k)) := by
  intro φ hφ hφc v
  obtain ⟨R,hR⟩ := hφc.isCompact.isBounded.subset_ball (0 : Phys)
  let A := max R 1 + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_right R 1]
  have hRA : R < A := by dsimp [A]; linarith [le_max_left R 1]
  let χ : ContDiffBump (0 : Phys) := ⟨A,A+1,hA,by linarith⟩
  have hχ1 {y : Phys} (hy : y ∈ ball (0 : Phys) A) : χ y = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hχGrad {y : Phys} (hy : y ∈ ball (0 : Phys) A) : gradient χ y = 0 := by
    have he : (fun _ : Phys => (1 : ℝ)) =ᶠ[𝓝 y] χ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact (hχ1 hz).symm
    have hconst : HasGradientAt (fun _ : Phys => (1 : ℝ)) 0 y :=
      hasGradientAt_const (x := y) (c := (1 : ℝ))
    have hχ : HasGradientAt (fun z : Phys => χ z) 0 y :=
      hconst.congr_of_eventuallyEq he.symm
    exact hχ.gradient
  have hplateau : tsupport φ ⊆ ball (0 : Phys) A := hR.trans (ball_subset_ball hRA.le)
  let S := Λ.supercell l hl
  have hw := (E.periodizedColumn_compact_weakGradient χ χ.contDiff χ.hasCompactSupport).2.2
  have h := hw φ hφ hφc v
  have hleft : (∫ y : Phys, fderiv ℝ φ y v • S.lift E.column y) =
      ∫ y : Phys, fderiv ℝ φ y v • (χ y • S.lift E.column y) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change fderiv ℝ φ y v • S.lift E.column y = fderiv ℝ φ y v • (χ y • S.lift E.column y)
    by_cases hy : y ∈ tsupport φ
    · rw [hχ1 (hplateau hy), one_smul]
    · simp only [fderiv_eq_zero_outside_tsupport hy, zero_apply, zero_smul]
  have hright : (∫ y : Phys, φ y • ∑ k, v k • (gradient χ y k • S.lift E.column y +
      χ y • S.lift (E.columnGrad k) y)) =
      ∫ y : Phys, φ y • ∑ k, v k • S.lift (E.columnGrad k) y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only [hχ1 (hplateau hy), hχGrad (hplateau hy), PiLp.zero_apply, zero_smul, zero_add,
        one_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  exact hleft.trans (h.trans (congrArg Neg.neg hright))

private theorem hasFDerivAt_affine_arg (t : ℝ) (c y : Phys) :
    HasFDerivAt (fun z : Phys => t • (z - c))
      (t • ContinuousLinearMap.id ℝ Phys) y :=
  ((hasFDerivAt_id y).sub_const c).const_smul t

set_option maxHeartbeats 600000 in
private theorem fderiv_affine_scalar_at {φ : Phys → ℝ} (t : ℝ) (c y : Phys)
    (hφ : DifferentiableAt ℝ φ (t • (y - c))) :
    fderiv ℝ (fun z : Phys => φ (t • (z - c))) y =
      (fderiv ℝ φ (t • (y - c))).comp (t • ContinuousLinearMap.id ℝ Phys) :=
  (hφ.hasFDerivAt.comp y (hasFDerivAt_affine_arg t c y)).fderiv

set_option maxHeartbeats 600000 in
private theorem fderiv_affine_inverse_apply {φ : Phys → ℝ} (hφ : Differentiable ℝ φ)
    (c : Phys) {r : ℝ} (hr : 0 < r) (x v : Phys) :
    fderiv ℝ (fun y : Phys => φ (r⁻¹ • (y - c))) (c + r • x) v =
      r⁻¹ * fderiv ℝ φ x v := by
  let y : Phys := c + r • x
  let z : Phys := r⁻¹ • (y - c)
  have hz : z = x := by
    simp only [z, y, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let L : Phys →L[ℝ] Phys := r⁻¹ • ContinuousLinearMap.id ℝ Phys
  have hv : L v = r⁻¹ • v := by
    simp only [L, _root_.smul_apply, ContinuousLinearMap.id_apply]
  have hf : fderiv ℝ (fun w : Phys => φ (r⁻¹ • (w - c))) y =
      (fderiv ℝ φ z).comp L :=
    fderiv_affine_scalar_at r⁻¹ c y (hφ z)
  change fderiv ℝ (fun w : Phys => φ (r⁻¹ • (w - c))) y v = _
  calc
    _ = ((fderiv ℝ φ z).comp L) v :=
      congrArg (fun A : Phys →L[ℝ] ℝ => A v) hf
    _ = fderiv ℝ φ z (r⁻¹ • v) :=
      congrArg (fun w : Phys => fderiv ℝ φ z w) hv
    _ = r⁻¹ * fderiv ℝ φ z v := by rw [map_smul, smul_eq_mul]
    _ = r⁻¹ * fderiv ℝ φ x v :=
      congrArg (fun w : Phys => r⁻¹ * fderiv ℝ φ w v) hz

/-- The chain rule for a translation, a dilation and a scalar factor. -/
private theorem hilbertWeakGradient_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : Phys → H} {D : Fin 3 → Phys → H}
    (hw : HasHilbertWeakGradient F D) (c : Phys) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasHilbertWeakGradient (fun x => α • F (c + r • x))
      (fun k x => (r * α) • D k (c + r • x)) := by
  intro φ hφ hφc v
  let ψ : Phys → ℝ := fun y => φ (r⁻¹ • (y - c))
  have hψ : ContDiff ℝ ∞ ψ :=
    hφ.comp ((contDiff_const_smul _).comp (contDiff_id.sub contDiff_const))
  have hψc : HasCompactSupport ψ :=
    (hφc.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph (Homeomorph.subRight c)
  have hpsi (x : Phys) : ψ (c + r • x) = φ x := by
    simp only [ψ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hdev (x : Phys) : fderiv ℝ ψ (c + r • x) v = r⁻¹ * fderiv ℝ φ x v :=
    fderiv_affine_inverse_apply (hφ.differentiable (by simp)) c hr x v
  let X : Phys → H := fun y => fderiv ℝ ψ y v • F y
  let Y : Phys → H := fun y => ψ y • ∑ k, v k • D k y
  have hw' : (∫ y : Phys, X y) = -(∫ y : Phys, Y y) := hw ψ hψ hψc v
  have hJac (B : Phys → H) : (∫ x : Phys, B (c + r • x)) =
      (r ^ 3)⁻¹ • ∫ y : Phys, B y := by
    have hh := Measure.integral_comp_smul (volume : Measure Phys) (fun x => B (c + x)) r
    rw [show Module.finrank ℝ Phys = 3 by simp, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hh
    exact hh.trans (congrArg (fun y : H => (r ^ 3)⁻¹ • y) (integral_add_left_eq_self B c))
  have hXY : (∫ x : Phys, X (c + r • x)) = -(∫ x : Phys, Y (c + r • x)) := by
    rw [hJac X, hJac Y, hw', smul_neg]
  calc
    (∫ x : Phys, fderiv ℝ φ x v • (α • F (c + r • x))) =
        (r * α) • ∫ x : Phys, X (c + r • x) := by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change fderiv ℝ φ x v • (α • F (c + r • x)) =
        (r * α) • (fderiv ℝ ψ (c + r • x) v • F (c + r • x))
      rw [hdev, smul_smul, smul_smul]
      congr 1
      field_simp [hr.ne']
    _ = -(∫ x : Phys, (r * α) • Y (c + r • x)) := by rw [hXY, smul_neg, integral_smul]
    _ = _ := by
      apply congrArg Neg.neg
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (r * α) • (ψ (c + r • x) • ∑ k, v k • D k (c + r • x)) =
        φ x • ∑ k, v k • ((r * α) • D k (c + r • x))
      rw [hpsi]
      simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun a : ℝ => a • D k (c + r • x)) (by ring)

/-- The weak gradient of the rescaled column. -/
theorem GroundCell.scaledColumn_weakGradient (E : GroundCell M l hl) (c : Phys) {r : ℝ}
    (hr : 0 < r) :
    HasHilbertWeakGradient (E.scaledColumn c r) (E.scaledColumnGradient c r) :=
  hilbertWeakGradient_affine E.periodizedColumn_weakGradient c hr _

end ThermalCrystals.Ground
