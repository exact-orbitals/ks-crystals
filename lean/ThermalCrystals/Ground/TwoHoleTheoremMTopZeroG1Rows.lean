import ThermalCrystals.Ground.LiftRowBounds
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphKinetic
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Receiver
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import ThermalCrystals.Ground.TwoHoleAxisLaplacian

/-! # Ordered bounds for each localized kinetic term of the field equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
open private mixedJetIntegral_shiftX from ThermalCrystals.Ground.TwoHoleAxisLaplacian

variable {n p q : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem single_shift_le
    (U : List (Fin n) → List (Fin 3) → Space n × Phys → H) (p q : ℕ) (i : Fin n) :
    mixedJetNormSq (fun w v => U (w ++ [i]) v) p q ≤ mixedJetNormSq U (p + 1) q := by
  simp only [mixedJetNormSq, mixedJetIntegral_shiftX, List.nil_append]
  let L := fun a => ∑ t ∈ Finset.range (q + 1), mixedJetIntegral U a t [] []
  calc
    _ ≤ ∑ a ∈ Finset.range (p + 1), L (a + 1) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => ?_
      simp only [mixedJetIntegral]
      exact Finset.single_le_sum (fun _ _ => mixedJetIntegral_nonneg ..) (Finset.mem_univ i)
    _ ≤ ∑ a ∈ Finset.range (p + 1 + 1), L a := by
      rw [Finset.sum_range_succ' L (p + 1)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg ..)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1350000 in
/-- Use the original kinetic cap for all three types of field columns.
The supports may be shrunk to those of either of the two derivatives
of each spatial cutoff. The form chart and the witness w are fixed. -/
theorem topZero_g1_kinetic_rows (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (χ : Cutoff n) (η : Cutoff 3)
    {V : Space n × Phys → F} (mV : MemLp V 2 volume)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet (p+1) (q+1) U)
    {C : ℝ} (hC : 0 ≤ C) (cap : mixedJetNormSq U (p+1) (q+1) ≤ C^2)
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] U [] []) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    ∀ w : energyGraph n J,
      (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → energyValue J w x y = U [] [] (x,y)) →
    ∀ (α : Cutoff n) (β : Cutoff 3),
      tsupport (⇑α) ⊆ tsupport (⇑χ) → tsupport (⇑β) ⊆ tsupport (⇑η) →
      let Y := tagCutMap (H := H) β
      let cost := topZeroBoxCost α β C
      TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume (energyValue J w))) cost ∧
      (∀ i, TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume (energyGradient J i w))) cost) ∧
      ∀ j, TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume
        (((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J w)))) cost := by
  intro R J w read α β sx sy Y cost
  have reads := topZero_g1_kinetic_read (n := n) I inj T α β
    (V := V) (f := U [] []) (dx := fun i => U [i] []) (dy := fun j => U [] [j])
    mV (jet.memLp [] [] (by simp) (by simp))
    (fun i => jet.memLp [i] [] (by simp) (by simp))
    (fun j => jet.memLp [] [j] (by simp) (by simp))
    (jet.weakX [] [] (by simp) (by simp)) (jet.weakY [] [] (by simp) (by simp))
    hO (fun _ h => sub ⟨sx h.1, sy h.2⟩) bottom w
    (read.mono fun _ h => h.mono fun _ a hx hy => a (sx hx) (sy hy))
  have main (v : List (Fin 3)) (hv : v.length ≤ q+1) :
      TopZeroHasRows p (cutColumn α (Y.compLpL 2 volume (topZeroSlices (U [] v)))) cost := by
    obtain ⟨W, base, weak, size⟩ := topZero_mixed_rows_budget α β jet v hv hC cap
    exact ⟨W, base, fun b hb => weak b (by omega), fun b hb => size b (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [reads.1]
    exact main [] (by simp)
  · intro i
    rw [reads.2.1 i]
    exact topZero_mixed_rows_budget α β (jet.shiftX [i] p (by simp)) [] (by simp)
      hC ((single_shift_le U p (q+1) i).trans cap)
  · intro j
    rw [reads.2.2 j]
    exact main [j] (by simp)

end ThermalCrystals.Ground.LiftRegularity
