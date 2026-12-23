module

public import ThermalCrystals.TaggedHessianAnchorWave
public import ThermalCrystals.SpectatorLocalOrbitalHamiltonian

/-! # Kinetic energy of a scaled orbital -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Interacting.TaggedHessian
open Spectator

private theorem smooth_anchor {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) (r : ℝ) :
    ContDiff ℝ ∞ (anchorWave b z r) := by
  let T : Phys →L[ℝ] Phys := r⁻¹ • ContinuousLinearMap.id ℝ Phys
  let H := (b ∘ T) ∘ (fun x : Phys => x-z)
  change ContDiff ℝ ∞ ((fun _ : Phys => (Real.sqrt (r^3))⁻¹) * H)
  exact contDiff_const.mul ((hb.comp T.contDiff).comp (contDiff_id.sub contDiff_const))

/-- The derivative of the scaled orbital. -/
theorem anchorWave_axis {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) (r : ℝ) (j : Fin 3) :
    cutoffPartial (anchorWave b z r) j = r⁻¹ • anchorWave (cutoffPartial b j) z r := by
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
    Pi.smul_apply,anchorWave,cutoffPartial,H]
  ring

/-- The kinetic bound `localOrbitalGraphConst` of the orbital scaled to radius `r` is `r⁻²` times
that of `b`. -/
theorem anchorWave_graph_bound {b : Phys → ℝ} (hb : ContDiff ℝ ∞ b) (z : Phys) {r : ℝ} (hr : 0 < r) :
    localOrbitalGraphConst (anchorWave b z r) = r⁻¹^2 * localOrbitalGraphConst b := by
  let B j := cutoffPartial b j
  have hs (j) : ContDiff ℝ ∞ (B j) := (hb.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  let D j := cutoffPartial (B j) j
  have e (j) (x) : cutoffPartial (cutoffPartial (anchorWave b z r) j) j x =
      r⁻¹^2 * anchorWave (D j) z r x := by
    rw [anchorWave_axis hb]
    let f := anchorWave (B j) z r
    change fderiv ℝ (r⁻¹ • f) x (EuclideanSpace.single j 1) = _
    rw [fderiv_const_smul ((smooth_anchor (hs j) z r).differentiable (by simp) x)]
    change r⁻¹*cutoffPartial f j x = _
    rw [show cutoffPartial f j = _ from anchorWave_axis (hs j) z r j]
    change r⁻¹*(r⁻¹*_) = r⁻¹^2*_
    ring
  unfold localOrbitalGraphConst
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [e,mul_pow,integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),anchorWave_square_integral _ _ hr]

end ThermalCrystals.Interacting.TaggedHessian
