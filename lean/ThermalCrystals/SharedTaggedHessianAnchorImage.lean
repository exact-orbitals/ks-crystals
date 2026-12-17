import ThermalCrystals.DirectCountChartProfile
import ThermalCrystals.GreenLocalRepresentative

/-! A compact physical anchor smaller than the injectivity radius has only
one periodic representative. Its translated spin profile keeps the same
support ball after projection, including on the seams of the torus. -/
noncomputable section
open MeasureTheory Metric Set
namespace ThermalCrystals.PhysicalBoundary.TaggedHessian

theorem greenProjection_sub (S : Lattice) (x y : Phys) : greenProjection S (x-y)=greenProjection S x-greenProjection S y := by
  apply eq_sub_of_add_eq
  rw [←projection_sum,sub_add_cancel]

theorem projected_ball_unique (S : Lattice) (z : Phys) {r : ℝ} (small : r<greenInjectivityRadius S) :
    InjOn (greenProjection S) (closedBall z r) := by
  intro x hx y hy eqn
  have diff : greenProjection S (x-y)=0 := (greenProjection_sub S x y).trans (sub_eq_zero.mpr eqn)
  have coord (j : Fin 3) : ∃ m : ℤ, toCoord S (x-y) j = m := by
    have h := congrFun diff j
    change ((toCoord S (x-y) j : ℝ):UnitAddCircle)=0 at h
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    exact ⟨m,by simpa only [zsmul_eq_mul,mul_one] using hm.symm⟩
  choose k hk using coord
  have rep : x-y=greenLatticeVector S k := by
    rw [←fromCoord_toCoord S (x-y),show toCoord S (x-y) = (fun j => (k j:ℝ)) from funext hk]
    rfl
  by_contra ne
  have nz : k ≠ 0 := by
    intro h
    have zero : greenLatticeVector S 0 = 0 := by
      change WithLp.toLp 2 (S.A.mulVec (0 : Fin 3 → ℝ)) = 0
      simp
    rw [h,zero] at rep
    exact ne (sub_eq_zero.mp rep)
  have sep := (greenInjectivityRadius_spec S).2.2 k nz
  rw [←rep,←dist_eq_norm] at sep
  exact (not_lt_of_ge sep) (lt_of_le_of_lt (dist_triangle_right x y z) (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]))

theorem translated_anchor_image (S : Lattice) {f : Phys → ℝ} {r : ℝ} (small : r<greenInjectivityRadius S)
    (supp : tsupport f ⊆ closedBall 0 r) (z : Phys) (θ : Cell) :
    (periodizedSmear S f (greenProjection S z-θ) ≠ 0 →
      ∃ x∈closedBall 0 r, f x = periodizedSmear S f (greenProjection S z-θ) ∧
        greenProjection S (z-x)=θ ∧ (z-x)∈closedBall z r) := by
  classical
  let D := closedBall (0:Phys) r
  let L := Function.invFunOn (greenProjection S) D
  have inv (x) (hx : x∈D) : L (greenProjection S x)=x :=
    (projected_ball_unique S 0 small).leftInvOn_invFunOn hx
  let a := greenProjection S z - θ
  have eqn := chart_periodized S L inv supp a
  intro ne
  have hit : a∈greenProjection S '' D := by
    by_contra h
    exact ne (eqn.trans (indicator_of_notMem h _))
  have h := eqn.trans (indicator_of_mem hit _)
  obtain ⟨x,hx,hp⟩ := hit
  refine ⟨x,hx,?_,?_,?_⟩
  · change f x = periodizedSmear S f a
    rw [h,←hp,inv x hx]
  · rw [greenProjection_sub,hp]
    dsimp only [a]
    abel
  · change dist (z-x) z ≤ r
    rw [dist_eq_norm,show z-x-z = -x by abel,norm_neg]
    simpa only [dist_zero_right] using mem_closedBall.mp hx

end ThermalCrystals.PhysicalBoundary.TaggedHessian
