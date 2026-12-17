import ThermalCrystals.PhysicalSpectatorFoldedReadout
import ThermalCrystals.SharedCountBall
import ThermalCrystals.GreenLocalRepresentative

/-! # Uniform overlap of a physical patch under primitive translations

A single fixed smooth radial majorant covers the projected physical ball.
Its primitive periodization bounds the full sum of translates even across
supercell seams. This bound does not grow with the number of electrons.
-/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open ClampedCopies
private theorem majorant {R : ℝ} (hr : 0≤R) :
    ∃ η : NeutralSmear, ∃ d>0, ∀ v∈closedBall (0:Phys) R, d≤η.profile v := by
  let f (x : Phys) := Real.smoothTransition ((R+2)^2-‖x‖^2)
  have smooth : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have flat (v : Phys) (hv : v∈closedBall 0 R) : f v=1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hv) 2,hr]
  have compact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+2))
    intro x nz
    by_contra hx
    apply nz
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    have far : R+2 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    exact pow_le_pow_left₀ (by linarith : 0 ≤ R+2) far.le 2
  let m := ∫ x, f x
  have pos : 0 < m := smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compact
    (fun _ => Real.smoothTransition.nonneg _) (x:=0) (by rw [flat 0 (mem_closedBall_self hr)]; norm_num)
  let η : NeutralSmear := {
    profile := fun x => m⁻¹*f x
    smooth := contDiff_const.mul smooth
    compact := compact.mul_left
    radial := fun x y eq => by simp only [f,eq]
    nonneg := fun _ => mul_nonneg (inv_nonneg.mpr pos.le) (Real.smoothTransition.nonneg _)
    mass := by rw [integral_const_mul,show (∫ x, f x)=m from rfl,inv_mul_cancel₀ pos.ne'] }
  exact ⟨η,m⁻¹,inv_pos.mpr pos,fun v hv => by simp only [η,flat v hv,mul_one,le_refl]⟩

private theorem lower_single (S : Lattice) (η : NeutralSmear) (v : Phys) :
    η.profile v ≤ periodizedSmear S η.profile (greenProjection S v) := by
  change _ ≤ periodizedSmear S η.profile (toCell (toCoord S v))
  rw [periodizedSmear_toCell]
  have ub := (summable_smear_translates S η (toCoord S v)).le_tsum (0 : Fin 3 → ℤ) (fun _ _ => η.nonneg _)
  calc η.profile v = η.profile (fromCoord S (toCoord S v + fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ))) := by
        have z : (fun i : Fin 3 => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
        rw [z, add_zero, fromCoord_toCoord]
    _ ≤ _ := ub

/-- Arbitrary bounded nonnegative squared tag weights supported inside a fixed
physical ball have a common overlap constant. The weights may see all the
remaining positions and spins. -/
theorem primitive_patch_overlap {Λ : Lattice} (M : NeutralMotif Λ) {R : ℝ} (hr : 0≤R) :
    ∃ K ≥ (0:ℝ), ∀ l (hl : 1≤l) {n : ℕ} (i : Fin n) (g : SectorConfig n → ℝ),
      (∀ q, (g q)^2 ≤ 1) →
      (∀ q, (q i).1 ∉ radialCoreBall (Λ.supercell l hl) 0 R → g q=0) →
      ∀ q, (∑ b : Fin 3 → Fin l, (g (translateConfig (copyPoint l b) q))^2) ≤ K := by
  obtain ⟨η,d,hd,pos⟩ := majorant hr
  let H : C(Cell,ℝ) := ⟨_,continuous_of_isSmoothCell (periodizedSmear_smooth Λ η.smooth η.compact)⟩
  refine ⟨‖H‖/d,div_nonneg (norm_nonneg _) hd.le,?_⟩
  intro l hl n i g bound outside q
  let S := Λ.supercell l hl
  let t := -(q i).1
  have point (b : Fin 3 → Fin l) :
      d*(g (translateConfig (copyPoint l b) q))^2 ≤ periodizedSmear S η.profile (t-copyPoint l b) := by
    let v := translateConfig (copyPoint l b) q
    change d*(g v)^2 ≤ _
    by_cases hit : (v i).1∈radialCoreBall S 0 R
    · obtain ⟨x,hx,hproj⟩ := hit
      have minus : greenProjection S (-x) = t - copyPoint l b := by
        change toCell (toCoord S (-x)) = _
        rw [show toCoord S (-x) = -toCoord S x from Matrix.mulVec_neg _ _]
        change -toCell (toCoord S x) = _
        rw [show toCell (toCoord S x) = _ from hproj]
        change -((q i).1+copyPoint l b) = -(q i).1 - copyPoint l b
        abel
      have h := lower_single S η (-x)
      rw [minus,η.even] at h
      exact (mul_le_mul_of_nonneg_left (bound v) hd.le).trans ((mul_one d).le.trans ((pos x hx).trans h))
    · rw [outside v hit,zero_pow (by decide),mul_zero]
      change 0 ≤ ∑' _ : Fin 3 → ℤ, _
      exact tsum_nonneg fun _ => η.nonneg _
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm,Finset.mul_sum]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => point b)
  rw [← primitive_smear_fold M l hl η t] at sum
  exact sum.trans ((le_abs_self _).trans ((H.norm_coe_le_norm _)))

end ThermalCrystals.PhysicalBoundary
