import ThermalCrystals.Ground.TheoremJFormTransfer
import ThermalCrystals.Ground.G1PhysicalT2Band
import ThermalCrystals.Ground.G1RungTwoSourceBaseStatements
import ThermalCrystals.Ground.G2TopReceiverBase
import ThermalCrystals.Ground.G2TopRemainderSymbol

/-! # Recombine the last band with the tail before projecting degree k+1 -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2

/-- On the original output mask, the auxiliary and physical sharp
symbols agree as functions of x and hence in every Taylor coefficient.
The final remainder has order one, so the final two summands of the
paid split combine into one unprojected tail of degree k. -/
theorem g1_rungTwo_successor_base (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ T D : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hρ : ρ < T)
    (fit : ‖toCoordCLM Λ‖ * (T+T) < δ/4) (sep : ChartSeparated M c D)
    (clear : T+T ≤ D) (inj : T < greenInjectivityRadius S)
    (hdist : 4*(((δ/4)/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R))
    (k : ℕ) (z : Phys × Phys) (hy : z.2 ∈ ball 0 (T/4)) :
    let A := fun d : ℕ => if d < k then E.g1GaugedBand hN c R ζ d z
      else E.twoHoleGaugedAngularTail hN c R ζ k z
    let J := E.twoHolePhysicalSmoothMask c R δ
    let W := E.twoHoleWeightMul η c R Z ζ o 1 0
    let b := fun d : Fin (k+1) => E.g2ReceiverSymbol g η c R Z ζ o (δ/4) (k-d.val+1)
    (∑ d, spectatorMul' S ncol (b d [] 0 z) (J (W (A d.val)))) =
      E.g1RungTwoPaidSplit hN g η c R Z ζ o δ (k+1) z := by
  classical
  intro A J W b
  let X := cellPoint S c
  let Y := cellPoint S R
  let q := fun x => E.firstTagSymbol hN g c R (δ/2) x z.2
  let q' := fun x => E.firstTagSymbol hN g c R ((δ/4)/2) x z.2
  let j := twoHoleSmooth X Y ((2*δ)/(l:ℝ)) ncol
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let P := fun u : ColumnIndex' ncol → ℝ => spectatorMul' S ncol (fun p => j p * (u p / F p))
  have fit' : ‖toCoordCLM Λ‖ * (T+T) < 2*((δ/4)/2) := by linarith only [fit]
  have le : T/4 + ρ ≤ T+T := by linarith only [hT,hρ]
  have small := (mul_le_mul_of_nonneg_left le (norm_nonneg (toCoordCLM Λ))).trans_lt fit'
  have smallInj : max (T/4) ρ < greenInjectivityRadius S :=
    (max_le (by linarith only [hT] : T/4 ≤ T) hρ.le).trans_lt inj
  obtain ⟨_,_,hV,hxy,_⟩ := E.g1_firstTag_matrix_collar_holds η hη c R Z ζ o (δ/4) 0
    hT fit' sep clear hdist
  have width : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ha : (δ/2)/(l:ℝ) ≤ (2*δ)/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ]) width.le
  have hb : ((δ/4)/2)/(l:ℝ) ≤ (2*δ)/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ]) width.le
  have symb (d : Fin (k+1)) :
      b d [] 0 z = fun p => j p * (g1CartesianRemainder q (k-d.val+1) z.1 p / F p) := by
    funext p
    have e : b d [] 0 z p = twoHoleSmooth X Y ((8*(δ/4))/(l:ℝ)) ncol p *
        (g1CartesianRemainder q' (k-d.val+1) z.1 p / F p) :=
      (E.g2_top_remainder_symbol hN g η hη c R Z ζ o (by positivity : 0 < T/4) small
        sep (le.trans clear) smallInj z.2 hV g.smooth (hxy z.2 hy) (k-d.val+1) p).2 z.1
    rw [show 8*(δ/4) = 2*δ by ring] at e
    rw [e]
    by_cases hp : p ∈ twoHoleSupport X Y ((2*δ)/(l:ℝ)) ncol
    · have hq (x : Phys) : q' x p = q x p := by
        unfold q' q firstTagSymbol
        rw [indicator_of_mem (twoHoleSupport_anti hb ncol hp),
          indicator_of_mem (twoHoleSupport_anti ha ncol hp)]
      simp only [j,g1CartesianRemainder,g1CartesianCoeff,hq]
    · have hz : twoHoleSymbol X Y ((2*δ)/(l:ℝ)) ncol p = 0 := indicator_of_notMem hp _
      have hj := twoHoleSmooth_eq_zero (show 0 < (2*δ)/(l:ℝ) by positivity) hz
      simp only [j,hj,zero_mul]
  let H := fun d : Fin (k+1) => spectatorMul' S ncol (b d [] 0 z) (J (W (A d.val)))
  let band := fun d : ℕ => P (g1CartesianRemainder q (k+1-d) z.1)
    (J (W (E.g1GaugedBand hN c R ζ d z)))
  have term (d : Fin (k+1)) :
      H d = P (g1CartesianRemainder q (k-d.val+1) z.1) (J (W (A d.val))) := by
    unfold H
    rw [symb] <;> rfl
  have rem : g1CartesianRemainder q 1 = q := E.g2_top_tail_subtraction hN g c R δ z.2
  have last : H (Fin.last k) =
      P (q z.1) (J (W (E.twoHoleGaugedAngularTail hN c R ζ (k+1) z))) + band k := by
    have split : E.twoHoleGaugedAngularTail hN c R ζ k z =
        E.twoHoleGaugedAngularTail hN c R ζ (k+1) z + E.g1GaugedBand hN c R ζ k z := by
      rw [← E.g1_tail_sub_tail_succ hN c R ζ k z]
      abel
    rw [term]
    simp only [Fin.val_last,Nat.sub_self,zero_add,A,lt_self_iff_false,if_false,rem,band,
      show k+1-k = 1 by omega,split,map_add]
  have low : (∑ d : Fin k, H d.castSucc) = ∑ d ∈ Finset.range k, band d := by
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range band k)
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [term]
    have hd : k+1-d.val = k-d.val+1 := by have := d.isLt; omega
    simp only [Fin.val_castSucc,A,if_pos d.isLt,band,hd]
  change (∑ d, H d) = P (q z.1) (J (W (E.twoHoleGaugedAngularTail hN c R ζ (k+1) z))) +
    ∑ d ∈ Finset.range (k+1), band d
  rw [Fin.sum_univ_castSucc,low,last,Finset.sum_range_succ]
  abel

end ThermalCrystals.Ground.GroundCell
