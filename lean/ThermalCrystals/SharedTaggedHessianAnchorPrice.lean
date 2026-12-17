import ThermalCrystals.SharedTaggedHessianAnchorWave
import ThermalCrystals.PhysicalSpectatorLocalDonorHamiltonian

/-! Exact scaling of the graph price used by the physical canonical packet
construction, including all three diagonal physical derivatives. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary.TaggedHessian
open PhysicalSpectator

private theorem smooth_anchor {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) (r : ℝ) :
    ContDiff ℝ ∞ (anchorWave b z r) := by
  let T : Phys →L[ℝ] Phys := r⁻¹ • ContinuousLinearMap.id ℝ Phys
  let H := (b ∘ T) ∘ (fun x : Phys => x-z)
  change ContDiff ℝ ∞ ((fun _ : Phys => (Real.sqrt (r^3))⁻¹) * H)
  exact contDiff_const.mul ((hb.comp T.contDiff).comp (contDiff_id.sub contDiff_const))

theorem anchorWave_axis {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) (r : ℝ) (j : Fin 3) :
    packetAxisDerivative (anchorWave b z r) j = r⁻¹ • anchorWave (packetAxisDerivative b j) z r := by
  let T : Phys →L[ℝ] Phys := r⁻¹ • ContinuousLinearMap.id ℝ Phys
  let H (x : Phys) := T (x-z)
  let a := (Real.sqrt (r^3))⁻¹
  funext x
  have hd : HasFDerivAt H T x := by
    exact (T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).congr_fderiv (ContinuousLinearMap.comp_id T)
  have d := (((hb.differentiable (by simp)) (H x)).hasFDerivAt.comp x hd).const_smul a
  change fderiv ℝ (a • (b ∘ H)) x (EuclideanSpace.single j 1) = _
  rw [d.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,T,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,
    Pi.smul_apply,anchorWave,packetAxisDerivative,H]
  ring

theorem anchorWave_graphPrice {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) {r : ℝ} (hr : 0 < r) :
    packetGraphPrice (anchorWave b z r) = r⁻¹^2 * packetGraphPrice b := by
  let B j := packetAxisDerivative b j
  have hs (j) : ContDiff ℝ ∞ (B j) := (hb.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  let D j := packetAxisDerivative (B j) j
  have e (j) (x) : packetAxisDerivative (packetAxisDerivative (anchorWave b z r) j) j x =
      r⁻¹^2 * anchorWave (D j) z r x := by
    rw [anchorWave_axis hb]
    let f := anchorWave (B j) z r
    change fderiv ℝ (r⁻¹ • f) x (EuclideanSpace.single j 1) = _
    rw [fderiv_const_smul ((smooth_anchor (hs j) z r).differentiable (by simp) x)]
    change r⁻¹*packetAxisDerivative f j x = _
    rw [show packetAxisDerivative f j = _ from anchorWave_axis (hs j) z r j]
    change r⁻¹*(r⁻¹*_) = r⁻¹^2*_
    ring
  unfold packetGraphPrice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [e,mul_pow,integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),anchorWave_square_integral _ _ hr]

end ThermalCrystals.PhysicalBoundary.TaggedHessian
