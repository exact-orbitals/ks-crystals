module

public import ThermalCrystals.BoxModeCounting
public import ThermalCrystals.CubePartition

/-! # Disjoint small balls next to a cube

Near a cube of side `h` there are `J` disjoint balls of radius comparable to `h / J^{1/3}`. The
new orbitals of the tagged electron are supported in these balls. -/

@[expose] public noncomputable section
open Set Metric
namespace ThermalCrystals.Interacting.TaggedHessian
open CubePartition

/-- The radius of the small balls. -/
def anchorRadius (J : ℕ) (h : ℝ) := h / (12 * boxModeSide J)

/-- There are `J` disjoint balls of this radius inside the ball of radius `4h` about the centre
`c`. -/
theorem anchor_grid (J : ℕ) (hJ : 0 < J) (h : ℝ) (hh : 0 < h) (c : Phys) :
    ∃ z : Fin J → Phys, 0 < anchorRadius J h ∧
      Pairwise (fun j k => Disjoint (closedBall (z j) (anchorRadius J h)) (closedBall (z k) (anchorRadius J h))) ∧
      ∀ j x, x ∈ closedBall (z j) (anchorRadius J h) →
        x ∈ closedBall c (4*h) := by
  classical
  let D := boxModeSide J
  have dn : 0 < D := by
    have H := boxModeSide_card J
    by_contra! off
    have z : boxModeSide J = 0 := Nat.eq_zero_of_le_zero off
    simp [z] at H
    omega
  have dp : 0 < (D:ℝ) := by exact_mod_cast dn
  have d1 : 1 ≤ (D:ℝ) := by exact_mod_cast dn
  let t := h / (4 * D)
  have tp : 0<t := by dsimp [t]; positivity
  let r := anchorRadius J h
  have tr : t=3*r := by dsimp [t,r,anchorRadius,D]; ring
  have th : t*(D:ℝ)=h/4 := by dsimp [t]; field_simp
  have rs : r ≤ h/12 := by nlinarith [mul_le_mul_of_nonneg_left d1 tp.le]
  obtain ⟨idx⟩ := exists_box_mode_packing J
  let off (d : Fin 3) := if d=0 then (5/2:ℝ)*h else 0
  let z (i : Fin J) : Phys := WithLp.toLp 2 (fun d => c d + off d + t*(idx i d : ℕ))
  refine ⟨z,by change 0<r; linarith,?_,?_⟩
  · intro i j ne
    have de : idx i ≠ idx j := idx.injective.ne ne
    obtain ⟨d,hd⟩ := Function.ne_iff.mp de
    have div : 1 ≤ |(((idx i d).val:ℝ) - ((idx j d).val:ℝ))| := by
      have neq : (idx i d).val ≠ (idx j d).val := fun e => hd (Fin.ext e)
      rcases lt_or_gt_of_ne neq with low|high
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast low.le))]
        have gap : (idx i d).val+1 ≤ (idx j d).val := low
        linarith only [show ((idx i d).val:ℝ)+1 ≤ (idx j d).val by exact_mod_cast gap]
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast high.le))]
        have gap : (idx j d).val+1 ≤ (idx i d).val := high
        linarith only [show ((idx j d).val:ℝ)+1 ≤ (idx i d).val by exact_mod_cast gap]
    have sep : t ≤ dist (z i) (z j) := by
      have bound := PiLp.norm_apply_le (z i-z j) d
      change |c d+off d+t*((idx i d).val:ℝ)-(c d+off d+t*((idx j d).val:ℝ))| ≤ _ at bound
      rw [show c d+off d+t*((idx i d).val:ℝ)-(c d+off d+t*((idx j d).val:ℝ)) =
        t*(((idx i d).val:ℝ)-((idx j d).val:ℝ)) by ring,abs_mul,abs_of_pos tp] at bound
      rw [dist_eq_norm]
      exact (le_mul_of_one_le_right tp.le div).trans bound
    apply Set.disjoint_left.mpr
    intro x hi hj
    have triangle := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at triangle
    change dist x (z i) ≤ r at hi
    change dist x (z j) ≤ r at hj
    linarith
  · intro j x hx
    change dist x (z j) ≤ r at hx
    rw [dist_eq_norm] at hx
    have b (d : Fin 3) : |x d - z j d| ≤ r := (PiLp.norm_apply_le (x-z j) d).trans hx
    have step (d) : 0 ≤ t*((idx j d).val:ℝ) ∧ t*((idx j d).val:ℝ) ≤ h/4 :=
      ⟨mul_nonneg tp.le (Nat.cast_nonneg _),
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (idx j d).isLt.le) tp.le).trans_eq th⟩
    have coord (d : Fin 3) : off d -r ≤ x d-c d ∧ x d-c d ≤ off d+h/4+r := by
      have eq : z j d = c d+off d+t*((idx j d).val:ℝ) := rfl
      have H := abs_le.mp (b d)
      rw [eq] at H
      constructor <;> linarith [(step d).1,(step d).2]
    have c0 := coord 0
    have c1 := coord 1
    have c2 := coord 2
    norm_num [off] at c0 c1 c2
    have n0 : |x 0-c 0| ≤ 3*h := abs_le.mpr ⟨by linarith,by linarith⟩
    have n1 : |x 1-c 1| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
    have n2 : |x 2-c 2| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
    have H := EuclideanSpace.real_norm_sq_eq (x-c)
    simp only [Fin.sum_univ_three] at H
    change ‖x-c‖^2 = (x 0-c 0)^2+(x 1-c 1)^2+(x 2-c 2)^2 at H
    change dist x c ≤ 4*h
    rw [dist_eq_norm]
    nlinarith [abs_le.mp n0,abs_le.mp n1,abs_le.mp n2,
      pow_le_pow_left₀ (abs_nonneg _) n0 2,pow_le_pow_left₀ (abs_nonneg _) n1 2,pow_le_pow_left₀ (abs_nonneg _) n2 2,
      sq_abs (x 0-c 0),sq_abs (x 1-c 1),sq_abs (x 2-c 2),sq_nonneg h,norm_nonneg (x-c)]

end ThermalCrystals.Interacting.TaggedHessian
