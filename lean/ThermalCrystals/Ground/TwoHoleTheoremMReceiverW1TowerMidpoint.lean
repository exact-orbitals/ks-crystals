import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart
import ThermalCrystals.Ground.MixedJetWord
import ThermalCrystals.Ground.LiftWeakMatrixTests
import ThermalCrystals.Ground.LiftWeightedIMS
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # Recover the missing X order by pairing two measured rows -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

open private weak_slices from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private map_slices from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H

set_option maxHeartbeats 600000 in
/-- For a nonempty X word, transfer its outer derivative to the bare
row. The square of the multiplier is needed only on the predecessor.
The empty word has the same price without differentiation. -/
theorem m1_tower_midpoint (M : H →L[ℝ] H) (sym : M.toLinearMap.IsSymmetric)
    (U : List (Fin n) → Column n H) {A B : ℝ}
    (weak : ∀ a, a.length < p+2 → HasHilbertWeakGradientN (U a) (fun j => U (j::a)))
    (bare : ∀ a, a.length ≤ p+2 → ‖U a‖ ≤ A)
    (square : ∀ a, a.length ≤ p →
      ‖M.compLpL 2 volume (M.compLpL 2 volume (U a))‖ ≤ B)
    (a : List (Fin n)) (ha : a.length ≤ p+1) :
    ‖M.compLpL 2 volume (U a)‖^2 ≤ B * A := by
  let T := M.compLpL 2 (volume : Measure (Space n))
  have norm (b : List (Fin n)) :
      ‖T (U b)‖^2 = inner ℝ (T (T (U b))) (U b) :=
    (real_inner_self_eq_norm_sq (T (U b))).symm.trans
      (symmetric_column_pair M sym (T (U b)) (U b)).symm
  change ‖T (U a)‖^2 ≤ B * A
  cases a with
  | nil =>
    rw [norm]
    have h := square [] (by simp)
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul h (bare [] (by simp)) (norm_nonneg _) ((norm_nonneg _).trans h))
  | cons i b =>
    have hb : b.length ≤ p := by simpa using ha
    have d : HasHilbertWeakGradientN (T (T (U b))) (fun j => T (T (U (j::b)))) :=
      weakGradient_fiber M (T (U b)) (fun j => T (U (j::b)))
        (weakGradient_fiber M (U b) (fun j => U (j::b)) (weak b (by omega)))
    have pair := weak_rows_pair (T (T (U b))) (U (i::b))
      (fun j => T (T (U (j::b)))) (fun j => U (j::i::b)) d
      (weak (i::b) (by simp only [List.length_cons]; omega)) i
    rw [norm,pair]
    have h := square b hb
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul h (bare (i::i::b) (by simp only [List.length_cons]; omega))
        (norm_nonneg _) ((norm_nonneg _).trans h)))

private theorem midpoint_slice_sq {f : Z → H} (mf : MemLp f 2 volume) :
    ‖topZeroSlices f‖^2 = ∫ z, ‖f z‖^2 :=
  (column_norm_sq (memLp_mixedSlice mf)).trans (integral_norm_sq_mixedSlice mf)

set_option maxHeartbeats 1000000 in
/-- Apply interpolation at each receiver word after the two endpoints
have been cut on the same chart. Only the empty values must be matched.
The estimate has no multiplier norm and keeps the receiver order. -/
theorem m1_tower_midpoint_word (M : H →L[ℝ] H) (sym : M.toLinearMap.IsSymmetric)
    {U V : Sheet} {A B : ℝ}
    (bare : IsMixedSobolevJet (p+2) q U) (cu : mixedJetNormSq U (p+2) q ≤ A)
    (square : IsMixedSobolevJet p q V) (cv : mixedJetNormSq V p q ≤ B)
    (base : (fun z => M (M (U [] [] z))) =ᵐ[volume] V [] [])
    (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p+1) (hv : v.length ≤ q) :
    (∫ z, ‖M (U w v z)‖^2) ≤ Real.sqrt B * Real.sqrt A := by
  let T := M.compLpL 2 (volume : Measure Phys)
  let F := fun a => topZeroSlices (U a v)
  have sy : T.toLinearMap.IsSymmetric := fun x y => symmetric_column_pair (n := 3) M sym x y
  have d (a : List (Fin n)) (ha : a.length < p+2) :
      HasHilbertWeakGradientN (F a) (fun j => F (j::a)) :=
    weak_slices (bare.memLp a v ha.le hv)
      (fun j => bare.memLp (j::a) v (by simp only [List.length_cons]; omega) hv) (bare.weakX a v ha hv)
  have low (a : List (Fin n)) (ha : a.length ≤ p+2) : ‖F a‖ ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    exact (midpoint_slice_sq (bare.memLp a v ha hv)).trans_le
      ((mixedJetWord_normSq_le U a v ha hv).trans cu)
  have high (a : List (Fin n)) (ha : a.length ≤ p) :
      ‖T.compLpL 2 volume (T.compLpL 2 volume (F a))‖ ≤ Real.sqrt B := by
    have ha' : a.length ≤ p+2 := by omega
    have eq : (fun z => M (M (U a v z))) =ᵐ[volume] V a v := by
      simpa only [Measure.restrict_univ] using topZero_chart_words
        ((bare.map_clm M).map_clm M) square isOpen_univ (ae_restrict_of_ae base) a v ha' ha hv hv
    have mu := bare.memLp a v ha' hv
    have mm : MemLp (fun z => M (U a v z)) 2 volume := M.comp_memLp' mu
    have mm' : MemLp (fun z => M (M (U a v z))) 2 volume := M.comp_memLp' mm
    apply Real.le_sqrt_of_sq_le
    unfold F T
    rw [map_slices M mu,map_slices M mm,midpoint_slice_sq mm']
    have same : (∫ z, ‖M (M (U a v z))‖^2) = ∫ z, ‖V a v z‖^2 :=
      integral_congr_ae (eq.mono fun _ e => congrArg (fun x => ‖x‖^2) e)
    exact same.trans_le ((mixedJetWord_normSq_le V a v ha hv).trans cv)
  have m := bare.memLp w v (by omega) hv
  have mm : MemLp (fun z => M (U w v z)) 2 volume := M.comp_memLp' m
  have h := m1_tower_midpoint (p := p) T sy F d low high w hw
  unfold F T at h
  rw [map_slices M m,midpoint_slice_sq mm] at h
  exact h

end ThermalCrystals.Ground.LiftRegularity
