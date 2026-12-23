module

public import ThermalCrystals.SpectatorMollifierFold
public import ThermalCrystals.CountBall
public import ThermalCrystals.GreenLocalRepresentative

/-!
# The translates of a ball overlap boundedly

The number of primitive translates of a fixed ball that contain a given point is bounded uniformly
in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Interacting
open ClampedCopies
private theorem majorant {R : ℝ} (hr : 0≤R) :
    ∃ η : NeutralSmear, ∃ d>0, ∀ v∈closedBall (0:Phys) R, d≤η.profile v := by
  obtain ⟨η,d,hη,hd,flat⟩ := exists_flat_smear hr (lt_add_one R)
  exact ⟨hη.toNeutral,d,hd,fun v hv => (flat v (mem_closedBall_zero_iff.1 hv)).ge⟩

private theorem lower_single (S : Lattice) (η : NeutralSmear) (v : Phys) :
    η.profile v ≤ periodizedSmear S η.profile (greenProjection S v) := by
  change _ ≤ periodizedSmear S η.profile (toCell (toCoord S v))
  rw [periodizedSmear_toCell]
  have ub := (summable_smear_translates S η (toCoord S v)).le_tsum (0 : Fin 3 → ℤ) (fun _ _ => η.nonneg _)
  calc η.profile v = η.profile (fromCoord S (toCoord S v + fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ))) := by
        have z : (fun i : Fin 3 => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
        rw [z, add_zero, fromCoord_toCoord]
    _ ≤ _ := ub

/-- Let `g² ≤ 1`, and let `g` vanish unless electron `i` lies in a fixed ball. The sum of `g²`
over the primitive translations of the configuration is bounded by a constant that depends neither
on the supercell nor on the number of electrons. -/
theorem primitive_patch_overlap {Λ : Lattice} (M : NeutralMotif Λ) {R : ℝ} (hr : 0≤R) :
    ∃ K ≥ (0:ℝ), ∀ l (hl : 1≤l) {n : ℕ} (i : Fin n) (g : SectorConfig n → ℝ),
      (∀ q, (g q)^2 ≤ 1) →
      (∀ q, (q i).1 ∉ torusBall (Λ.supercell l hl) 0 R → g q=0) →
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
    by_cases hit : (v i).1∈torusBall S 0 R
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

end ThermalCrystals.Interacting
