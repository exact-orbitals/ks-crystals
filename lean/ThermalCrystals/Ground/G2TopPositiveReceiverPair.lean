import ThermalCrystals.Ground.G1RungTwoJointTaylorModel
import ThermalCrystals.Ground.G1RungTwoCompactShellPair
import ThermalCrystals.Ground.G1ReceiverEulerShell
import ThermalCrystals.Ground.G1FirstTagMatrixCollar
import ThermalCrystals.Ground.TheoremJBSourcePhysPair
import ThermalCrystals.Ground.TheoremJPairDerivBridge

/-! # Selected-pair Euler bounds for the first and second receiver derivatives -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol
open private g1_pairRemainder_polar_eq_cartesian g1_pairRemainder_cartesian_contDiffOn
  from ThermalCrystals.Ground.G1PositiveReceiverDilation
open private g1_pair_cartesian_joint_smooth from ThermalCrystals.Ground.G1RungTwoJointTaylorModel
open private g1_jointFirstEuler_contDiffOn from ThermalCrystals.Ground.G1JointEulerMeasurability

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 65000 in
/-- The nonempty receiver words see only the selected pair. The scalar
factor J₀/F is independent of x and y. Both receiver orders retain the
same power m through every requested Euler order, on the full shell. -/
theorem g2_top_positive_receiver_pair {Λ : Lattice} (M : NeutralMotif Λ)
    (c R : Phys) (hRc : R ≠ c) (m N : ℕ) :
    ∃ L₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile →
    ∀ (Z ζ o δ s T r D : ℝ), 0 < r → r ≤ 1 → r ≤ T/4 → s ≤ T/4 →
    s + T ≤ ‖R-c‖/2 → ‖toCoordCLM Λ‖ * (T + T) < 2 * (δ/2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → T + T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    let S := Λ.supercell l hl
    let n := M.q*l^3-2
    ∀ (E : GroundCell M l hl), 4 * ((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green) (t : ℝ), 0 < t → t ≤ r/2 →
    ∀ (h : ℕ), 0 < h → h ≤ 2 → ∀ v : Fin h → Phys, (∀ i, ‖v i‖ ≤ 1) →
    let b (j : ℕ) (z : Phys × Phys) (p : ColumnIndex' n) :=
      g1EulerSymbol j (fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ
        0 m (List.ofFn v) z.2 x p) z.1
    ∀ j < N, G1RungTwoShellPair S n (g1RungTwoAnnulus t) (ball 0 s)
      (B * t ^ m) (b j) (b (j+1)) := by
  obtain ⟨L₀,C,hC,hpair⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ
    (sub_ne_zero.mpr hRc) (2 + max 1 (max m N))
  let B := ((N:ℝ)+1)^N * (((m:ℝ)+1)*C)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨L₀,B*2^m,by positivity,?_⟩
  intro η ρ hη Z ζ o δ s T r D hr hr₁ hrT hsT hsep hfit hnuc hD l hl hl₀
    S n E hdist g t ht htr h hpos htwo v hv b j hj
  have hT : 0 < T := by linarith only [hr,hrT]
  let X := ball (0 : Phys) (T/4)
  let Y := ball (0 : Phys) s
  let O := g1RungTwoAnnulus t
  let V := greenOffPole S
  let L := S.lift g.value
  let w := List.ofFn v
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
  let a₀ := fun p : ColumnIndex' n =>
    twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8*δ)/(2:ℝ)^0)/(l:ℝ)) n p /
      E.twoHoleFieldSymbol η c R Z ζ o p
  let a := A.indicator a₀
  let P := fun z : Phys × Phys => g1PairReceiverRemainderWord L m 1 (-z.1) w (R-c+z.2)
  obtain ⟨_,_,hV,hxy,ha⟩ := E.g1_firstTag_matrix_collar_holds η hη c R Z ζ o δ 0
    hT hfit hnuc hD hdist
  have ha' : BddSymbol a := ha
  have hL : ContDiffOn ℝ ∞ L V := g.smooth
  have hX : IsOpen X := isOpen_ball
  have hY : IsOpen Y := isOpen_ball
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOX : O ⊆ X := fun _ hx => mem_ball_zero_iff.mpr
    (hx.2.trans_le (show 2*t ≤ T/4 by linarith only [htr,hrT]))
  have hxy' (x : Phys) (hx : x ∈ X) (y : Phys) (hy : y ∈ Y) : R-c+y-x ∈ V :=
    hxy y (ball_subset_ball hsT hy) x hx
  have hy' (y : Phys) (hy : y ∈ Y) : R-c+y ∈ V := by
    have hzero : (0 : Phys) ∈ X := mem_ball_self (hr.trans_le hrT)
    simpa only [sub_zero] using hxy' 0 hzero y hy
  have hw : w ≠ [] := by
    intro e
    have hlen := congrArg List.length e
    simp only [w,List.length_ofFn,List.length_nil] at hlen
    omega
  have he (y : Phys) (hy : y ∈ Y) (p : ColumnIndex' n) :
      (fun x => b 0 (x,y) p) = fun x => a p * P (x,y) := by
    funext x
    change E.g1NormalizedReceiverRayRow g η c R Z ζ o δ 0 m ‖x‖ (‖x‖⁻¹ • x) w y p = _
    have hb : E.g1NormalizedReceiverRayRow g η c R Z ζ o δ 0 m ‖x‖ (‖x‖⁻¹ • x) w y p =
        a₀ p * A.indicator (fun _ => P (x,y)) p := by
      dsimp only [GroundCell.g1NormalizedReceiverRayRow]
      rw [if_neg hw, zero_add, g1_pairRemainder_polar_eq_cartesian hV hL m w _ (hy' y hy)] <;> rfl
    rw [hb]
    change a₀ p * A.indicator (fun _ => P (x,y)) p = A.indicator a₀ p * P (x,y)
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp,mul_zero,zero_mul]
  have cap (i : ℕ) (hi : i ≤ N) (z : Phys × Phys) (hz : z ∈ O ×ˢ Y) (p : ColumnIndex' n) :
      |b i z p| ≤ B * 2^m * t^m := by
    let x := z.1
    let y := z.2
    let u := ‖x‖⁻¹ • x
    have hx : t/2 < ‖x‖ ∧ ‖x‖ < 2*t := hz.1
    have hx₀ : 0 < ‖x‖ := (half_pos ht).trans hx.1
    have hxr : ‖x‖ < r := hx.2.trans_le (by linarith only [htr])
    have hu : ‖u‖ = 1 := by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx₀),inv_mul_cancel₀ hx₀.ne']
    have hchart (q : ℝ) (hq : q ∈ ball (0 : ℝ) (T/4)) : R-c+y-q • u ∈ V :=
      hxy' _ (mem_ball_zero_iff.mpr (by rw [norm_smul,hu,mul_one]; exact mem_ball_zero_iff.mp hq)) y hz.2
    have bounds (a : ℕ) (ha₁ : 1 ≤ a) (ha₂ : a ≤ h + max 1 (max m N))
        (q : ℝ) (hq : q ∈ Icc (0 : ℝ) ‖x‖) :
        ‖iteratedFDeriv ℝ a L (R-c+y-q • u)‖ ≤ C := by
      have hq' : ‖q • u‖ ≤ T := by
        rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hq.1]
        exact hq.2.trans (hxr.le.trans (by linarith only [hrT,hT]))
      have hdist' : R-c+y-q • u ∈ ball (R-c) (‖R-c‖/2) := by
        rw [mem_ball,dist_eq_norm,show R-c+y-q • u-(R-c) = y-q • u by abel]
        exact (norm_sub_le _ _).trans_lt
          ((add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp hz.2) hq').trans_le hsep)
      exact (hpair l hl hl₀ E.cell.green_eq g a ha₁ (by omega) _ hdist').2
    have hsm : ContDiffOn ℝ ∞ (fun x => b 0 (x,y) p) X := by
      rw [he y hz.2 p]
      exact contDiffOn_const.mul
        (g1_pairRemainder_cartesian_contDiffOn hV hL m w _ (hy' y hz.2) (fun x hx => hxy' x hx y hz.2))
    have hlog := E.g1_normalizedReceiverRayRow_log_bound_holds g η c R Z ζ o δ 0 m N
      u y hu.le h v hv hV hL hx₀ (hxr.le.trans hr₁) (hxr.trans_le hrT) hC (le_refl (0:ℝ))
      hchart bounds p i hi ‖x‖ ⟨hx₀,le_rfl⟩
      (fun e => (hpos.ne' e).elim) (fun e => (hpos.ne' e).elim)
    have hray := E.g1_receiver_euler_ray_holds g η c R Z ζ o δ 0 m w y p hX hsm i x
      (hOX hz.1) (norm_pos_iff.mp hx₀)
    have hp : ((N:ℝ)+1)^i ≤ ((N:ℝ)+1)^N :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hi
    calc
      _ ≤ ((N:ℝ)+1)^i * (((m:ℝ)+1)*C) * ‖x‖^m := by
        refine le_trans (congrArg abs hray).le ?_
        simpa only [if_neg hpos.ne',zero_add] using hlog
      _ ≤ B * ‖x‖^m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ ≤ B * (2*t)^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx.2.le _) hB
      _ = _ := by rw [mul_pow,← mul_assoc]
  let q := fun _ : ColumnIndex' n => ()
  let F := fun z => P z • (1 : C(Unit,ℝ))
  have hP : ContDiffOn ℝ ∞ P (X ×ˢ Y) :=
    g1_pair_cartesian_joint_smooth hV hL (R-c) m w hy' hxy'
  have hF : ContDiffOn ℝ ∞ F (X ×ˢ Y) := hP.smul contDiffOn_const
  have hq : Measurable q := measurable_const
  obtain ⟨hf,_⟩ := g1_joint_euler_measurability_holds hX hY q hq a ha'.meas F hF
  have hval (z : Phys × Phys) (hz : z ∈ X ×ˢ Y) (p : ColumnIndex' n) :
      b j z p = a p * g1JointFirstEuler j F z (q p) := by
    have e : (fun x => b 0 (x,z.2) p) = fun x => a p * g1JointFirstEuler 0 F (x,z.2) (q p) := by
      rw [he z.2 hz.2 p]
      funext x
      simp [F,g1JointFirstEuler]
    change g1EulerSymbol j (fun x => b 0 (x,z.2) p) z.1 = _
    rw [e]
    exact hf j p z.2 hz.2 z.1 hz.1
  exact g1_rungTwo_compact_shell_pair_holds hX hY q hq a ha' (g1JointFirstEuler j F)
    (g1_jointFirstEuler_contDiffOn (hX.prod hY) hF j) (b j) hval
    hO.measurableSet hY.measurableSet hOX Subset.rfl (B * 2^m * t^m)
    (fun z hz p => ⟨cap j hj.le z hz p,cap (j+1) hj z hz p⟩)

end ThermalCrystals.Ground
