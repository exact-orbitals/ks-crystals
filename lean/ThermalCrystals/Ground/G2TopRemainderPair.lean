import ThermalCrystals.Ground.G2TopRemainderCap
import ThermalCrystals.Ground.G1FirstTagMatrixCollar
import ThermalCrystals.Ground.G1RungTwoJointTaylorModel
import ThermalCrystals.Ground.G1RungTwoCompactShellPair

/-! # Joint shell matrices for the upper-source multiplier at depth zero -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol

open private g1_jointFirstEuler_contDiffOn from ThermalCrystals.Ground.G1JointEulerMeasurability
open private g1_emptyEuler_congr g1_emptyEuler_zero from ThermalCrystals.Ground.G1EmptyReceiverDilation

/-- The same outer mask can be imposed after evaluating the compact
model at depth two. This changes only the fixed spectator amplitude. -/
private theorem g2_top_remask {u v : ℝ} (h : u*v = u) (F z : ℝ) :
    (u / F) * z = u * ((v / F) * z) := by
  rw [← mul_assoc, ← mul_div_assoc,h]

/-- Every adjacent Euler pair needed by the G2 top source has jointly
measurable symbols, the exact weak test matrices and a uniform cap.
The same collar and amplitude work for both members of every pair. -/
theorem g2_top_remainder_pair {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (hRc : R ≠ c)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (m N : ℕ) :
    ∃ L₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (ζ o δ s T r D : ℝ), 0 < δ → 0 < r → r ≤ 1 → r ≤ T/4 → s ≤ T/4 →
    s + T ≤ ‖R-c‖ / 2 → r + ρ < T → r + ρ ≤ o →
    ‖toCoordCLM Λ‖ * (T + T) < 2 * (δ / 2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → T + T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → 2 ≤ M.q * l ^ 3 →
    let S := Λ.supercell l hl
    let n := M.q * l ^ 3 - 2
    ∀ (E : GroundCell M l hl), T < greenInjectivityRadius S →
    4 * ((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green),
    ∀ t : ℝ, 0 < t → t ≤ r/2 →
    let b (j : ℕ) (z : Phys × Phys) (p : ColumnIndex' n) := g1EulerSymbol j
      (fun x => E.g1ReceiverCartesianSymbol g η c R (centreCharge M c) ζ o δ 0 m [] z.2 x p) z.1
    ∀ j < N, G1RungTwoShellPair S n (g1RungTwoAnnulus t) (ball 0 s)
      (B * t ^ m) (b j) (b (j+1)) := by
  classical
  obtain ⟨L₀,B,hB,hcap⟩ := g2_top_remainder_cap M c R hRc η hη m N
  refine ⟨L₀,B,hB,?_⟩
  intro ζ o δ s T r D hδ hr hr₁ hrT hsT hsep hrρ hobs hfit hnuc hD l hl hl₀ hN
    S n E hinj hdist g t ht htr b j hj
  have hT : 0 < T := by linarith only [hr,hrT]
  have hρT : ρ ≤ T := by linarith only [hr,hrρ]
  have hTρ : T + ρ ≤ T + T := add_le_add le_rfl hρT
  have hfitρ := (mul_le_mul_of_nonneg_left hTρ (norm_nonneg (toCoordCLM Λ))).trans_lt hfit
  have hinjρ : max T ρ < greenInjectivityRadius S := by simpa only [max_eq_left hρT] using hinj
  let Z := centreCharge M c
  let X := ball (0 : Phys) (T/4)
  let Y := ball (0 : Phys) s
  let O := g1RungTwoAnnulus t
  let V := greenOffPole S
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
  let D₀ := twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ))
  let J (i : ℕ) := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8*δ)/(2:ℝ)^i)/(l:ℝ)) n
  let H := E.twoHoleFieldSymbol η c R Z ζ o
  let a := A.indicator (fun p => J 0 p / H p)
  obtain ⟨hc,hn,hV,hxy,ha⟩ := E.g1_firstTag_matrix_collar_holds η hη c R Z ζ o δ 0
    hT hfit hnuc hD hdist
  have hXY (x : Phys) (hx : x ∈ X) (y : Phys) (hy : y ∈ Y) : R-c+y-x ∈ V :=
    hxy y (ball_subset_ball hsT hy) x hx
  have hyV (y : Phys) (hy : y ∈ Y) : R-c+y ∈ V := by
    simpa only [sub_zero] using hXY 0 (mem_ball_self (div_pos hT (by norm_num))) y hy
  have hX : IsOpen X := isOpen_ball
  have hY : IsOpen Y := isOpen_ball
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOX : O ⊆ X := fun _ hx => mem_ball_zero_iff.mpr
    (hx.2.trans_le (show 2*t ≤ T/4 by linarith only [htr,hrT]))
  have hBz (z : Phys × Phys) (hz : z ∈ O ×ˢ Y) (p : ColumnIndex' n) :
      |b j z p| ≤ B*t^m ∧ |b (j+1) z p| ≤ B*t^m := by
    have hb := hcap ζ o δ s T r D hr hr₁ (by linarith only [hr,hrT]) hsep hrρ hobs
      hfitρ hnuc (hTρ.trans hD) l hl hl₀ hN E hinjρ g t ht htr z.2 hz.2 z.1 hz.1 p
    exact ⟨hb j hj.le,hb (j+1) hj⟩
  obtain ⟨F,hF,hval,hzero⟩ := E.g1_rungTwo_joint_taylor_model_holds g η c R Z ζ o δ m []
    hT hinj.le hc hn hV g.smooth hyV hXY
  have hmask (p : ColumnIndex' n) : J 0 p * J 2 p = J 0 p := by
    have hs : 2 * (((8*δ)/(2:ℝ)^2)/(l:ℝ)) ≤ ((8*δ)/(2:ℝ)^0)/(l:ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num <;> linarith) (by positivity)
    exact twoHoleSmooth_mul_of_two_le (by positivity) hs p
  have he (z : Phys × Phys) (p : ColumnIndex' n) :
      b 0 z p = J 0 p * E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 m [] z.2 z.1 p := by
    change J 0 p / H p * A.indicator _ p = J 0 p * (J 2 p / H p * A.indicator _ p)
    exact g2_top_remask (hmask p) _ _
  by_cases hA : A.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hA
    let q₀ : D₀ := ⟨p₀.2.2.2,hp₀⟩
    let q (p : ColumnIndex' n) : D₀ := if hp : p ∈ A then ⟨p.2.2.2,hp⟩ else q₀
    have hqin : Measurable (fun p : A => (⟨p.val.2.2.2,p.property⟩ : D₀)) :=
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_subtype_coe).subtype_mk
    have hq : Measurable q :=
      hqin.dite (measurable_const : Measurable (fun _ : (Aᶜ : Set (ColumnIndex' n)) => q₀))
        (measurableSet_twoHoleSupport _ _ _ _)
    have ha' : BddSymbol a := ha
    have hval₀ (z : Phys × Phys) (hz : z ∈ X ×ˢ Y) (p : ColumnIndex' n) :
        b 0 z p = a p * F z (q p) := by
      rw [he]
      unfold a
      by_cases hp : p ∈ A
      · have hqv : q p = (⟨p.2.2.2,hp⟩ : D₀) := dif_pos hp
        simp only [indicator_of_mem hp, hqv]
        calc
          _ = J 0 p * (J 2 p / H p * F z (⟨p.2.2.2, hp⟩ : D₀)) :=
            congrArg (fun t : ℝ => J 0 p * t) (hval z hz p hp)
          _ = _ := (g2_top_remask (hmask p) (H p) _).symm
      · have hz' : E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 m [] z.2 z.1 p = 0 :=
          hzero z p hp
        rw [indicator_of_notMem hp, hz', mul_zero, zero_mul]
    obtain ⟨hFibre,_⟩ := g1_joint_euler_measurability_holds hX hY q hq a ha'.meas F hF
    have hvalj (z : Phys × Phys) (hz : z ∈ X ×ˢ Y) (p : ColumnIndex' n) :
        b j z p = a p * g1JointFirstEuler j F z (q p) := by
      have hzX : z.1 ∈ X := hz.1
      have hzY : z.2 ∈ Y := hz.2
      have eq : EqOn (fun x => b 0 (x,z.2) p) (fun x => a p * F (x,z.2) (q p)) X := by
        intro x hx
        have hxy : (x, z.2) ∈ X ×ˢ Y := ⟨hx, hzY⟩
        exact hval₀ (x, z.2) hxy p
      change g1EulerSymbol j (fun x => b 0 (x,z.2) p) z.1 = _
      exact (g1_emptyEuler_congr hX eq j hzX).trans (hFibre j p z.2 hzY z.1 hzX)
    exact g1_rungTwo_compact_shell_pair_holds hX hY q hq a ha' (g1JointFirstEuler j F)
      (g1_jointFirstEuler_contDiffOn (hX.prod hY) hF j) (b j) hvalj
      hO.measurableSet hY.measurableSet hOX Subset.rfl (B*t^m) hBz
  · have eb (i : ℕ) : b i = fun _ _ => 0 := by
      have e0 (y : Phys) (p : ColumnIndex' n) : (fun x => b 0 (x,y) p) = fun _ => 0 := by
        funext x
        have hz' : E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 m [] y x p = 0 :=
          hzero (x, y) p (fun hp => hA ⟨p, hp⟩)
        rw [he, hz', mul_zero]
      funext z p
      change g1EulerSymbol i (fun x => b 0 (x,z.2) p) z.1 = 0
      rw [e0, g1_emptyEuler_zero]
    rw [eb j,eb (j+1)]
    have hm := (measurable_const : Measurable (fun _ : Phys × Phys => (0 : ℝ))).indicator
      (hO.measurableSet.prod hY.measurableSet)
    refine ⟨hm.comp measurable_fst,hm.comp measurable_fst,
      fun _ _ => ⟨BddSymbol.const 0,BddSymbol.const 0⟩,?_,?_⟩
    · intro z hz p
      simpa only [eb j,eb (j+1)] using hBz z hz p
    · exact .of_forall fun y => by
        constructor
        · intro u v
          simpa only [spectatorMul'_zero, ContinuousLinearMap.zero_apply, inner_zero_right,
            Complex.zero_re] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Phys => (0 : ℝ)) O)
        · intro x hx u v
          simp only [spectatorMul'_zero, ContinuousLinearMap.zero_apply, inner_zero_right,
            Complex.zero_re, fderiv_const_apply]

end ThermalCrystals.Ground
