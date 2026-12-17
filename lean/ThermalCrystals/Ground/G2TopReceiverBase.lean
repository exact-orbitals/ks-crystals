import ThermalCrystals.Ground.G2TopReceiverProduct
import ThermalCrystals.Ground.G1ReceiverBandBridge
import ThermalCrystals.Ground.G1FirstTagMatrixCollar

/-! # Receiver weak laws of the same depth-zero product used in projection -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol
open private g1_normalized_receiver_product_fibre from ThermalCrystals.Ground.G1ReceiverBandBridge
open private g1_pairReceiver_remainder_contDiffAt from ThermalCrystals.Ground.G1ReceiverRayRow

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2
local notation "K" => ColumnSpace' S ncol

/-- The sharp amplitude uses the depth-zero mask for every letter and
every Euler order. The input of this multiplier already carries J₁. -/
def g2ReceiverSymbol (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (m : ℕ) (w : List (Fin 3)) (j : ℕ)
    (z : Phys × Phys) (p : ColumnIndex' ncol) : ℝ :=
  g1EulerSymbol j (fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 0 m
    (w.map (fun i => EuclideanSpace.single i (1:ℝ))) z.2 x p) z.1

/-- Only the empty symbol at y = 0 needs a boundedness test on each
slice. Local compactness is used here solely to identify weak derivatives.
The projected estimate uses the separate uniform scalar bounds. -/
theorem g2_receiver_base_jet (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o δ : ℝ) (m : ℕ)
    {T D rB sB s t ε C : ℝ} {j₀ d : ℕ} {f : Phys × Phys → K}
    (U : G1RungTwoRawRows f j₀ d rB sB ε C)
    (hT : 0 < T) (hs : 0 < s) (hsT : s < T/4) (hsB : s ≤ sB)
    (htr : 2*t ≤ rB) (htT : 2*t ≤ T/4)
    (hfit : ‖toCoordCLM Λ‖ * (T+T) < 2*(δ/2))
    (hnuc : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c-crystalNucleus M p‖) (hD : T+T ≤ D)
    (hdist : 4*((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R)) :
    let b := E.g2ReceiverSymbol g η c R Z ζ o δ m
    let u := fun i => U.row (List.replicate i .dilation)
    (∀ x ∈ g1RungTwoAnnulus t, BddSymbol (b [] 0 (x,0))) →
    ∀ᵐ x ∂(volume : Measure Phys).restrict (g1RungTwoAnnulus t),
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2
        (fun w y => G2Top.receiverTower b u 0 0 0 w (x,y)) := by
  intro b u hb
  let X := ball (0 : Phys) (T/4)
  let Y := ball (0 : Phys) s
  let V := greenOffPole S
  have hzero : (0 : Phys) ∈ X := mem_ball_self (div_pos hT (by norm_num))
  obtain ⟨_,_,hV,hxy,ha⟩ := E.g1_firstTag_matrix_collar_holds η hη c R Z ζ o δ 0
    hT hfit hnuc hD hdist
  have hy (y : Phys) (hy : y ∈ X) : R-c+y ∈ V := by
    simpa only [sub_zero] using hxy y hy 0 hzero
  have hO : IsOpen (g1RungTwoAnnulus t) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have sub : g1RungTwoAnnulus t ⊆ ball (0 : Phys) rB :=
    fun _ hx => mem_ball_zero_iff.mpr (hx.2.trans_le htr)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (U.receiver [] (Nat.zero_le _)),
    ae_restrict_mem hO.measurableSet] with x hx hxo
  have hxX : x ∈ X := mem_ball_zero_iff.mpr (hxo.2.trans_le htT)
  let J := fun w y => U.row [] w (x,y)
  have hJ : IsHilbertSobolevJetOn Y 2 J := by
    refine ⟨fun w hw => (hx.memLp w hw).mono_measure
      (Measure.restrict_mono (ball_subset_ball hsB) le_rfl),?_⟩
    intro w hw φ hd hc hφ v
    exact hx.weak w hw φ hd hc (hφ.trans (ball_subset_ball hsB)) v
  have hYX : Y ⊆ X := ball_subset_ball hsT.le
  have hF := g1_normalized_receiver_product_fibre E g η c R Z ζ o δ 0 m x 0
    (show IsOpen Y from isOpen_ball) hV g.smooth (fun y h => hy y (hYX h))
    (fun y h => hxy y (hYX h) x hxX) ha (hb x hxo)
  have e : (fun w y => G2Top.receiverTower b u 0 0 0 w (x,y)) =
      E.g1BandReceiverProduct g η c R Z ζ o δ 0 m x J := by
    funext w y
    rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k,w⟩⟩⟩ <;> rfl
  rw [e]
  refine hF ?_ hJ
  intro w _
  let P := g1PairReceiverRemainderWord ((S).lift g.value) m ‖x‖ (-(‖x‖⁻¹ • x))
    (w.map (fun i => EuclideanSpace.single i (1:ℝ)))
  have hu : ‖x‖ • (‖x‖⁻¹ • x) = x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have hc : ContinuousOn (fun y => P (R-c+y)) (closedBall (0 : Phys) s) := by
    intro y hy'
    have h : y ∈ X := closedBall_subset_ball hsT hy'
    have he : R-c+y + ‖x‖ • (-(‖x‖⁻¹ • x)) ∈ V := by
      simpa only [smul_neg,hu,← sub_eq_add_neg] using hxy y h x hxX
    have hP : ContDiffAt ℝ ∞ P (R-c+y) :=
      g1_pairReceiver_remainder_contDiffAt hV g.smooth m _ _ _ _ (hy y h) he
    exact (hP.comp y (contDiffAt_const.add contDiffAt_id)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨B,fun y yh => by simpa only [Real.norm_eq_abs,P] using hB y (ball_subset_closedBall yh)⟩

end ThermalCrystals.Ground.GroundCell
