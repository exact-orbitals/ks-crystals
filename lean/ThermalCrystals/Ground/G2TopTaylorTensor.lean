import ThermalCrystals.Ground.G2TopLowerReceiver
import ThermalCrystals.Ground.G1ReceiverRayRow

/-! # The signed Taylor tensor for every lower band

Only the n Cartesian displacements contribute a minus sign. Receiver
letters are prepended, so even the highest row uses order n+2 with
the same divisor n! as the scalar Taylor coefficient.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private g1_dirWord_contDiffOn g1_dirWord_eq_iteratedFDeriv
  from ThermalCrystals.Ground.G1ReceiverRayRow
open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative
open private mem_greenOffPole_of_toCoord_le from ThermalCrystals.Ground.FieldWeightedJetWeights

/-- Signed scalar rows in the ordered receiver product. -/
def g2TaylorPairRow (L : Phys → ℝ) (b : Phys) {n : ℕ} (ι : Fin n → Fin 3)
    (w : List (Fin 3)) (y : Phys) : ℝ :=
  ((-1:ℝ)^n / n.factorial) * g1DirectionalWord
    ((w ++ List.ofFn ι).map (fun i => EuclideanSpace.single i (1:ℝ))) L (b+y)

/-- One pre-cell threshold and Green bound for 1 ≤ n ≤ m, including
both weak-product successors. Take b = R - c on the original chart. -/
theorem g2_top_taylor_tensor (Λ : Lattice) {b : Phys} (hne : b ≠ 0) (m : ℕ) :
    ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ {G : Cell → ℝ},
    IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (n : ℕ), 0 < n → n ≤ m →
    ∀ ι : Fin n → Fin 3,
      let L := (Λ.supercell l hl).lift g.value
      let Y := ball (0 : Phys) (‖b‖/2)
      let P := g2TaylorPairRow L b ι
      (∀ w : List (Fin 3), w.length ≤ 2 → ContDiffOn ℝ ∞ (P w) Y) ∧
      (∀ w : List (Fin 3), w.length ≤ 2 → ∀ y ∈ Y, |P w y| ≤ C / n.factorial) ∧
      (∀ w : List (Fin 3), w.length < 2 → ∀ y ∈ Y, ∀ i,
        fderiv ℝ (P w) y (EuclideanSpace.single i 1) = P (i::w) y) ∧
      (∀ y ∈ Y, pairCoeffs (fun z => pairTaylorFn L (b+z)) n ι y / n.factorial = P [] y) ∧
      ∀ i j : Fin 3, ∀ y ∈ Y, P [i,j] y =
        ((-1:ℝ)^n / n.factorial) * iteratedFDeriv ℝ (n+2) L (b+y) (unitVecs (Fin.cons i (Fin.cons j ι))) := by
  obtain ⟨Lpair,C,hC,pairs⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ hne (m+2)
  obtain ⟨Lc,coord⟩ := supercell_toCoord_small Λ b
  refine ⟨max Lpair Lc,C,hC,?_⟩
  intro l hl hl₀ G hG g n hn hnm ι L Y P
  let S := Λ.supercell l hl
  let V := greenOffPole S
  have hV : IsOpen V := isOpen_greenOffPole S
  have hL : ContDiffOn ℝ ∞ L V := g.smooth
  have hb := norm_pos_iff.mpr hne
  have hy (y : Phys) (h : y ∈ Y) : b+y ∈ V := by
    have hys := mem_ball_zero_iff.mp h
    have hp : b+y ≠ 0 := by
      intro hz
      have e : y = -b := by rw [← zero_sub b,← hz]; abel
      rw [e,norm_neg] at hys
      linarith
    exact mem_greenOffPole_of_toCoord_le S hp (coord l hl (max_le_iff.mp hl₀).2 _
      ((norm_add_le b y).trans (by linarith only [hys,hb])))
  have tensor (y : Phys) (h : y ∈ Y) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m+2) :
      ‖iteratedFDeriv ℝ j L (b+y)‖ ≤ C := by
    refine (pairs l hl (max_le_iff.mp hl₀).1 hG g j hj hj' _ ?_).2
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact mem_ball_zero_iff.mp h
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let a := fun w : List (Fin 3) => w ++ List.ofFn ι
  let F := fun w => g1DirectionalWord ((a w).map e) L
  have smooth (w) (y) (h : y ∈ Y) : ContDiffAt ℝ ∞ (F w) (b+y) :=
    (g1_dirWord_contDiffOn hV hL _).contDiffAt (hV.mem_nhds (hy y h))
  have read (w : List (Fin 3)) {p : ℕ} (v : Fin p → Fin 3) (hv : List.ofFn v = a w)
      (y : Phys) (h : y ∈ Y) :
      F w (b+y) = iteratedFDeriv ℝ p L (b+y) (unitVecs v) := by
    have he : List.ofFn (unitVecs v) = (a w).map e := by
      rw [← hv,List.map_ofFn] <;> rfl
    rw [← g1_dirWord_eq_iteratedFDeriv hV hL p _ _ (hy y h),he] <;> rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w _ y h
    change ContDiffWithinAt ℝ ∞ (fun z : Phys => ((-1:ℝ)^n / n.factorial) * F w (b+z)) Y y
    exact (contDiffAt_const.mul
      ((smooth w y h).comp y (contDiffAt_const.add contDiffAt_id))).contDiffWithinAt
  · intro w hw y h
    have hlo : 1 ≤ (a w).length := by
      simp only [a,List.length_append,List.length_ofFn]
      omega
    have hhi : (a w).length ≤ m+2 := by
      simp only [a,List.length_append,List.length_ofFn]
      omega
    have hF : |F w (b+y)| ≤ C := by
      rw [read w (a w).get (List.ofFn_get _) y h]
      exact (norm_apply_unitVecs_le _ _).trans (tensor y h _ hlo hhi)
    change |((-1:ℝ)^n / n.factorial) * F w (b+y)| ≤ C / n.factorial
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hF (Nat.cast_nonneg _)
  · intro w _ y h i
    have shift := (hasFDerivAt_id (𝕜 := ℝ) y).const_add b
    have hd := ((smooth w y h).differentiableAt (by simp)).hasFDerivAt.comp y shift
    have eq : fderiv ℝ (P w) y = ((-1:ℝ)^n / n.factorial) • fderiv ℝ (F w) (b+y) := by
      change fderiv ℝ (fun z : Phys => ((-1:ℝ)^n / n.factorial) * F w (b+z)) y = _
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
        (hd.const_mul ((-1:ℝ)^n / n.factorial)).fderiv
    rw [eq] <;> rfl
  · intro y h
    have hpair : ContDiffAt ℝ n L (b+y) :=
      (hL.contDiffAt (hV.mem_nhds (hy y h))).of_le (by simp)
    change iteratedFDeriv ℝ n (pairTaylorFn L (b+y)) 0 (unitVecs ι) / n.factorial =
      ((-1:ℝ)^n / n.factorial) * F [] (b+y)
    rw [iteratedFDeriv_pairTaylorFn_zero hn.ne' hpair ι,read [] ι rfl y h,div_mul_eq_mul_div]
  · intro i j y h
    exact congrArg (fun x : ℝ => ((-1:ℝ)^n / n.factorial) * x)
      (read [i,j] (Fin.cons i (Fin.cons j ι)) (by rw [List.ofFn_cons,List.ofFn_cons] <;> rfl) y h)

end ThermalCrystals.Ground
