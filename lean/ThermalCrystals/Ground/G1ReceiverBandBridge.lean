import ThermalCrystals.Ground.G1ReceiverBandBridgeStatements
import ThermalCrystals.Ground.G1ReceiverProductJet
import ThermalCrystals.Ground.G1ReceiverRayRow
import ThermalCrystals.Ground.G1PhysicalT2Band

/-! # Read the order-two product on the same conditional 2B (`twoHole_conormal_tail_2B_statement`) band witness -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine PhysicalBoundary GateKinetic Transport SpectatorSymbol

open private g1_pairReceiver_remainder_contDiffAt from ThermalCrystals.Ground.G1ReceiverRayRow
open private g1_pairReceiverRemainderWord_successor from ThermalCrystals.Ground.G1ReceiverRayRow

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

private theorem g1_normalized_receiver_product_fibre
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ) (x y₀ : Phys)
    {Y V : Set Phys} (hY : IsOpen Y) (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    (hy : ∀ y ∈ Y, R-c+y ∈ V) (hx : ∀ y ∈ Y, R-c+y-x ∈ V) :
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
    let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8 * δ)/(2:ℝ)^i)/(l:ℝ)) n
    BddSymbol (A.indicator (fun p => j p / F p)) →
    BddSymbol (E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
      ‖x‖ (‖x‖⁻¹ • x) [] y₀) →
    (∀ wy : List (Fin 3), wy.length ≤ 2 →
      ∃ B : ℝ, ∀ y ∈ Y,
        |g1PairReceiverRemainderWord ((Λ.supercell l hl).lift g.value) m ‖x‖
            (-(‖x‖⁻¹ • x)) (wy.map (fun a => EuclideanSpace.single a (1 : ℝ))) (R-c+y)| ≤ B) →
    ∀ {J : List (Fin 3) → Phys → K}, IsHilbertSobolevJetOn Y 2 J →
      IsHilbertSobolevJetOn Y 2 (E.g1BandReceiverProduct g η c R Z ζ o δ i m x J) := by
  intro F A j ha hR0 hCap J hJ
  let L := (Λ.supercell l hl).lift g.value
  let r := ‖x‖
  let u := ‖x‖⁻¹ • x
  let T (w : List (Fin 3)) (y : Phys) :=
    E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m r u
      (w.map (fun a => EuclideanSpace.single a (1 : ℝ))) y
  let a : ColumnIndex' n → ℝ := A.indicator (fun p => j p / F p)
  let P (w : List (Fin 3)) (y : Phys) := g1PairReceiverRemainderWord L m r (-u)
    (w.map (fun a => EuclideanSpace.single a (1 : ℝ))) (R-c+y)
  let Q (w : List (Fin 3)) (y : Phys) := if w = [] then P [] y - P [] y₀ else P w y
  let C₀ : K →L[ℝ] K := (spectatorMul' S n (T [] y₀)).restrictScalars ℝ
  let C₁ : K →L[ℝ] K := (spectatorMul' S n a).restrictScalars ℝ
  have hru : r • u = x := by
    by_cases h : x = 0
    · simp [r,u,h]
    · simp [r,u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hx' (y : Phys) (h : y ∈ Y) : R-c+y + r • (-u) ∈ V := by
    simpa only [smul_neg, hru, ← sub_eq_add_neg] using hx y h
  have hPsm (w : List (Fin 3)) : ContDiffOn ℝ ∞ (P w) Y := by
    intro y hyY
    have h := g1_pairReceiver_remainder_contDiffAt hV hL m r (-u)
      (w.map (fun a => EuclideanSpace.single a (1 : ℝ))) (R-c+y) (hy y hyY) (hx' y hyY)
    exact (h.comp y (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hQsm : ∀ w : List (Fin 3), w.length ≤ 2 → ContDiffOn ℝ ∞ (Q w) Y := by
    intro w _
    by_cases hw : w = []
    · simpa only [Q, hw, ite_true] using (hPsm []).sub contDiffOn_const
    · simpa only [Q, hw, ite_false] using hPsm w
  have hQcap : ∀ w : List (Fin 3), w.length ≤ 2 → ∃ B : ℝ, ∀ y ∈ Y, |Q w y| ≤ B := by
    intro w hw
    obtain ⟨B,hB⟩ := hCap w hw
    by_cases hn : w = []
    · subst w
      refine ⟨B + |P [] y₀|, fun y hyY => ?_⟩
      change |P [] y - P [] y₀| ≤ B + |P [] y₀|
      calc
        _ ≤ |P [] y| + |P [] y₀| := abs_sub _ _
        _ ≤ _ := add_le_add (hB y hyY) le_rfl
    · exact ⟨B, fun y hyY => by simpa only [Q, hn, ite_false] using hB y hyY⟩
  have hDQ : ∀ w : List (Fin 3), w.length < 2 → ∀ y ∈ Y, ∀ d,
      fderiv ℝ (Q w) y (EuclideanSpace.single d 1) = Q (d :: w) y := by
    intro w _ y hyY d
    have hshift := (hasFDerivAt_id (𝕜 := ℝ) y).const_add (R-c)
    let P₀ := g1PairReceiverRemainderWord L m r (-u)
      (w.map (fun a => EuclideanSpace.single a (1 : ℝ)))
    have hD := (g1_pairReceiver_remainder_contDiffAt hV hL m r (-u)
      (w.map (fun a => EuclideanSpace.single a (1 : ℝ))) (R-c+y) (hy y hyY) (hx' y hyY))
    have hd : fderiv ℝ (P w) y = fderiv ℝ P₀ (R-c+y) := by
      simpa only [P, Function.comp_def, ContinuousLinearMap.comp_id] using
        ((hD.differentiableAt (by simp)).hasFDerivAt.comp y hshift).fderiv
    have he : fderiv ℝ (Q w) y = fderiv ℝ (P w) y := by
      by_cases h : w = []
      · subst w
        simpa only [Q, ite_true] using (fderiv_sub_const (𝕜 := ℝ) (f := P []) (x := y) (P [] y₀))
      · simp only [Q, h, ite_false]
    rw [he, hd, g1_pairReceiverRemainderWord_successor hV hL m r (-u) _
      (EuclideanSpace.single d 1) _ (hy y hyY) (hx' y hyY)] <;> rfl
  have e0 (y : Phys) : T [] y = T [] y₀ + fun p => Q [] y * a p := by
    funext p
    by_cases hp : p ∈ A <;> simp only [A] at hp
    · simp only [T, g1NormalizedReceiverRayRow, Q, P, a, A, F, j, List.map_nil, ite_true, indicator_of_mem hp,
        Pi.add_apply]
      change (j p/F p) * (_ + _) = (j p/F p) * (_ + _) + (_ - _) * (j p/F p)
      ring
    · simp only [T, g1NormalizedReceiverRayRow, a, A, indicator_of_notMem hp, Pi.add_apply, mul_zero, add_zero]
  have epos (w : List (Fin 3)) (hw : w ≠ []) (y : Phys) : T w y = fun p => Q w y * a p := by
    have hm : w.map (fun d : Fin 3 => EuclideanSpace.single d (1 : ℝ)) ≠ [] := by simpa using hw
    funext p
    by_cases hp : p ∈ A <;> simp only [A] at hp
    · simp only [T, g1NormalizedReceiverRayRow, Q, hw, hm, P, a, A, F, j, ite_false, indicator_of_mem hp, zero_add]
      change j p / F p * P w y = P w y * (j p / F p)
      ring
    · simp only [T, g1NormalizedReceiverRayRow, a, A, indicator_of_notMem hp, mul_zero]
  have hT0 (y : Phys) (v : K) :
      E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [] v = C₀ v + Q [] y • C₁ v := by
    change spectatorMul' S n (T [] y) v = _
    rw [e0 y]
    have hb' : BddSymbol (fun p => Q [] y * a p) := ha.const_mul (Q [] y)
    rw [spectatorMul'_add (show BddSymbol (T [] y₀) from hR0) hb',
      add_apply, spectatorMul'_smul ha, smul_apply]
    change _ + (algebraMap ℝ ℂ (Q [] y)) • spectatorMul' S n a v = _
    rw [algebraMap_smul ℂ] <;> rfl
  have hTw (w : List (Fin 3)) (hw : w ≠ []) (y : Phys) (v : K) :
      E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) w v = Q w y • C₁ v := by
    change spectatorMul' S n (T w y) v = _
    rw [epos w hw y, spectatorMul'_smul ha, smul_apply]
    change (algebraMap ℝ ℂ (Q w y)) • spectatorMul' S n a v = _
    rw [algebraMap_smul ℂ] <;> rfl
  have heq : E.g1BandReceiverProduct g η c R Z ζ o δ i m x J =
      g1AffineReceiverJet2 C₀ C₁ Q J := by
    funext w y
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨k,w⟩⟩⟩
    · simp only [g1BandReceiverProduct, g1AffineReceiverJet2, hT0]
    · simp only [g1BandReceiverProduct, g1AffineReceiverJet2, hT0,
        hTw [a] (List.cons_ne_nil _ _)]
    · simp only [g1BandReceiverProduct, g1AffineReceiverJet2, hT0,
        hTw [a] (List.cons_ne_nil _ _), hTw [b] (List.cons_ne_nil _ _),
        hTw [a,b] (List.cons_ne_nil _ _)]
    · rfl
  rw [heq]
  exact g1_affine_receiver_jet2_holds hY C₀ C₁ Q hQsm hQcap hDQ J hJ

end ThermalCrystals.Ground.GroundCell
