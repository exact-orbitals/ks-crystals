import ThermalCrystals.Ground.G2TopRemainderSymbol
import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements
import ThermalCrystals.Ground.G1PhysicalOneTagRay
import ThermalCrystals.Ground.G1EulerRemainder
import ThermalCrystals.Ground.TheoremJBSourcePhysPair
import ThermalCrystals.Ground.TheoremJPairDerivBridge
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # Uniform Euler bounds after subtracting through the critical degree -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative
open private mem_greenOffPole_of_toCoord_le from ThermalCrystals.Ground.FieldWeightedJetWeights
open private g1RayTaylor_smooth from ThermalCrystals.Ground.G1EulerRemainder

/-- The multiplier for the upper source has a shell gain of order m at
every requested Euler order. Choose m = k-d+1 on the d-th paid row,
including m = 1 on the tail. The constants precede the volume, geometry
of the subchart, and Green representative. -/
theorem g2_top_remainder_cap {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (hRc : R ≠ c)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (m N : ℕ) :
    ∃ L₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (ζ o δ s T r D : ℝ), 0 < r → r ≤ 1 → r < T →
    s + T ≤ ‖R-c‖ / 2 → r + ρ < T → r + ρ ≤ o →
    ‖toCoordCLM Λ‖ * (T + ρ) < 2 * (δ / 2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → T + ρ ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → 2 ≤ M.q * l ^ 3 →
    let S := Λ.supercell l hl
    ∀ (E : GroundCell M l hl), max T ρ < greenInjectivityRadius S →
    ∀ (g : GreenLocalRepresentative S E.cell.green),
    ∀ t : ℝ, 0 < t → t ≤ r/2 →
    ∀ y ∈ ball (0 : Phys) s, ∀ x ∈ g1RungTwoAnnulus t,
    ∀ p : ColumnIndex' (M.q * l ^ 3 - 2),
      let b (z : Phys) := E.g1ReceiverCartesianSymbol g η c R (centreCharge M c) ζ o δ
        0 m [] y z p
      ∀ j ≤ N, |g1EulerSymbol j b x| ≤ B * t ^ m := by
  obtain ⟨LP,C,hC,hpair⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ
    (sub_ne_zero.mpr hRc) (max 1 (max m N))
  obtain ⟨LG,hcoord⟩ := supercell_toCoord_small Λ (R-c)
  obtain ⟨A,hA,HA⟩ := g1_physical_oneTag_ray_remainder_budget_holds hη m N
  let P := ((N:ℝ)+1)^N
  let A₀ := P * (((m:ℝ)+1)*A)
  let B₀ := A₀ + P * (((m:ℝ)+1)*C)
  have hP : 0 ≤ P := by unfold P; positivity
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  refine ⟨max LP LG, B₀ * 2^m, by positivity, ?_⟩
  intro ζ o δ s T r D hr hr₁ hrT hsep hrρ hobs hfit hnuc hD l hl hl₀ hN S E hi
    g t ht htr y hy x hx p b j hj
  have hT := hr.trans hrT
  change t/2 < ‖x‖ ∧ ‖x‖ < 2*t at hx
  have hx₀ : 0 < ‖x‖ := (half_pos ht).trans hx.1
  have hxr : ‖x‖ ≤ r := hx.2.le.trans (by linarith only [htr])
  have hn : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := (Nat.sub_add_cancel hN).symm
  let U := ball (0 : Phys) T
  let V := greenOffPole S
  let L := S.lift g.value
  let u := ‖x‖⁻¹ • x
  let tag (z : Phys) := twoHoleOneTagIncrement M l hl g (cellPoint S c) z p.2.2.2
  let F := E.twoHoleFieldSymbol η c R (centreCharge M c) ζ o p
  let W := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) (M.q * l ^ 3 - 2)
  have hV : IsOpen V := isOpen_greenOffPole S
  have hL : ContDiffOn ℝ ∞ L V := g.smooth
  have hU : IsOpen U := isOpen_ball
  have hxU : x ∈ U := mem_ball_zero_iff.mpr (hxr.trans_lt hrT)
  have hnormu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx₀), inv_mul_cancel₀ hx₀.ne']
  have hxu : ‖x‖ • u = x := by simp only [u,smul_smul,mul_inv_cancel₀ hx₀.ne',one_smul]
  have hw (z : Phys) (hz : z ∈ U) :
      R-c+y-z ∈ V ∧ ∀ i, 1 ≤ i → i ≤ max 1 (max m N) →
        ‖iteratedFDeriv ℝ i L (R-c+y-z)‖ ≤ C := by
    let w := R-c+y-z
    have hdist : ‖w - (R-c)‖ < ‖R-c‖/2 := by
      rw [show w - (R-c) = y-z by dsimp only [w]; abel]
      exact (norm_sub_le y z).trans_lt
        ((add_lt_add (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hz)).trans_le hsep)
    have hsmall : ‖w‖ ≤ 2 * ‖R-c‖ := by
      linarith only [norm_le_norm_add_norm_sub' w (R-c), hdist, norm_nonneg (R-c)]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg] at hdist
      linarith only [hdist, norm_nonneg (R-c)]
    refine ⟨mem_greenOffPole_of_toCoord_le S hw0
      (hcoord l hl ((le_max_right LP LG).trans hl₀) w hsmall), ?_⟩
    intro i hi₁ hi₂
    exact (hpair l hl ((le_max_left LP LG).trans hl₀) E.cell.green_eq g i hi₁ hi₂ w
      (by rw [mem_ball,dist_eq_norm]; exact hdist)).2
  have hsm : ContDiffOn ℝ ∞ b U :=
    (E.g2_top_remainder_symbol hN g η hη c R (centreCharge M c) ζ o hT hfit hnuc hD hi
      y hV hL (fun z hz => (hw z hz).1) m p).1
  have hNP (hp : p ∈ W) : ContDiffOn ℝ ∞ tag U := by
    have h := g1_oneTag_eq_regular_on_support_holds M l hl E.cell.green_eq g η hη hn
      c R hT hfit hnuc hD hi p hp
    exact (((normingRegularTag_smooth M l hl E.cell.green_eq η hη
      (greenProjection S c) p.2.2.2).sub contDiff_const).contDiffOn).congr h
  have hchart (q : ℝ) (hq : q ∈ ball (0 : ℝ) T) : R-c+y-q • u ∈ V := by
    have hz : q • u ∈ U := mem_ball_zero_iff.mpr (by
      rw [norm_smul,hnormu,mul_one]; exact mem_ball_zero_iff.mp hq)
    exact (hw _ hz).1
  have hbound (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ 0 + max 1 (max m N))
      (q : ℝ) (hq : q ∈ Icc (0 : ℝ) r) : ‖iteratedFDeriv ℝ i L (R-c+y-q • u)‖ ≤ C := by
    have hz : q • u ∈ U := mem_ball_zero_iff.mpr (by
      rw [norm_smul,hnormu,mul_one,Real.norm_of_nonneg hq.1]
      exact hq.2.trans_lt hrT)
    exact (hw _ hz).2 i hi₁ (by simpa only [zero_add] using hi₂)
  let Q (q : ℝ) := tag (Real.exp q • u) - g1RayTaylor m (fun a => tag (a • u)) (Real.exp q)
  have hQsm (hp : p ∈ W) : ContDiffAt ℝ ∞ Q (Real.log ‖x‖) := by
    have hh : Real.exp (Real.log ‖x‖) • u ∈ U := by rw [Real.exp_log hx₀,hxu]; exact hxU
    have hpath : ContDiffAt ℝ ∞ (fun q : ℝ => Real.exp q • u) (Real.log ‖x‖) :=
      Real.contDiff_exp.contDiffAt.smul contDiffAt_const
    have he : ContDiffAt ℝ ∞ (fun q : ℝ => tag (Real.exp q • u)) (Real.log ‖x‖) :=
      ContDiffAt.fun_comp (f := fun q : ℝ => Real.exp q • u) (g := tag) (Real.log ‖x‖)
        ((hNP hp).contDiffAt (hU.mem_nhds hh)) hpath
    exact he.sub (((g1RayTaylor_smooth m (fun a => tag (a • u))).comp Real.contDiff_exp).contDiffAt)
  have hpow : ((N:ℝ)+1)^j ≤ P :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N]) hj
  have hQ (hp : p ∈ W) : |iteratedDeriv j Q (Real.log ‖x‖)| ≤ (A₀ * ‖x‖^m)*F := by
    have h := HA M l hl E.cell.green_eq g η hη le_rfl hn c R ζ o hT hfit hnuc hD hi p hp u hnormu.le
      hr hr₁ hrT le_rfl hrρ hobs j hj ‖x‖ ⟨hx₀,hxr⟩
    have h' : |iteratedDeriv j Q (Real.log ‖x‖)| ≤
        ((N:ℝ)+1)^j * (((m:ℝ)+1)*(A*F)) * ‖x‖^m := by
      simpa only [Q,tag,F,S,cellPoint_eq_greenProjection,GroundCell.twoHoleFieldSymbol,twoHoleSiteCharge_greenProjection] using h
    have hF : 0 ≤ F := zero_le_one.trans (E.one_le_twoHoleFieldFn _ _ _ _ _ _ _)
    calc
      _ ≤ P * (((m:ℝ)+1)*(A*F)) * ‖x‖^m := h'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
      _ = _ := by unfold A₀; ring
  rw [E.g1_receiver_euler_ray_holds g η c R (centreCharge M c) ζ o δ 0 m [] y p hU
    hsm j x hxU (norm_pos_iff.mp hx₀)]
  have hlog := E.g1_normalizedReceiverRayRow_log_bound_holds g η c R (centreCharge M c) ζ o δ
    0 m N u y hnormu.le 0 (fun _ => (0:Phys)) (by simp) hV hL hr hr₁ hrT hC hA₀ hchart hbound
    p j hj ‖x‖ ⟨hx₀,hxr⟩ (fun _ hp => hQsm hp) (fun _ hp => hQ hp)
  calc
    _ ≤ (A₀ + ((N:ℝ)+1)^j * (((m:ℝ)+1)*C)) * ‖x‖^m := by
      simpa only [u,List.ofFn_zero,ite_true] using hlog
    _ ≤ B₀ * ‖x‖^m := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow (by positivity))) (by positivity)
    _ ≤ B₀ * (2*t)^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx.2.le _) hB₀
    _ = _ := by rw [mul_pow, ← mul_assoc]

end ThermalCrystals.Ground
