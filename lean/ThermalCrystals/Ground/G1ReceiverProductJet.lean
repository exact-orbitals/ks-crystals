import ThermalCrystals.Ground.G1ReceiverProductJetStatements
import ThermalCrystals.Ground.G1PhysicalReceiverWeak

/-! # Two receiver product steps by scalar tests on the open chart -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open private g1_receiver_affine_weak from ThermalCrystals.Ground.G1PhysicalReceiverWeak

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private def g1WeakReceiver (U : Set Phys) (f : Phys → H) (g : Fin 3 → Phys → H) : Prop :=
  ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ v : Phys, (∫ y, fderiv ℝ φ y v • f y) = -∫ y, φ y • ∑ i, v i • g i y

omit [CompleteSpace H] in
private theorem g1_local_scalar_mul_memLp {U : Set Phys} (hU : IsOpen U)
    {f : Phys → H} (hf : MemLp f 2 (volume.restrict U))
    {P : Phys → ℝ} (hP : ContinuousOn P U)
    {C : ℝ} (hC : ∀ y ∈ U, |P y| ≤ C) :
    MemLp (fun y => P y • f y) 2 (volume.restrict U) := by
  have hp : AEStronglyMeasurable P (volume.restrict U) :=
    hP.aestronglyMeasurable hU.measurableSet
  refine (hf.norm.const_mul C).mono' (hp.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

private theorem g1_weakReceiver_add {U : Set Phys} (hU : IsOpen U)
    {f f' : Phys → H} {g g' : Fin 3 → Phys → H}
    (hf : MemLp f 2 (volume.restrict U)) (hf' : MemLp f' 2 (volume.restrict U))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (hg' : ∀ i, MemLp (g' i) 2 (volume.restrict U))
    (hw : g1WeakReceiver U f g) (hw' : g1WeakReceiver U f' g') :
    g1WeakReceiver U (fun y => f y + f' y) (fun i y => g i y + g' i y) := by
  intro φ hφ hc hs v
  let D : Phys → ℝ := fun y => fderiv ℝ φ y v
  have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : tsupport D ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have iF := DyadicAssembly.integrable_test_smul hU.measurableSet hf hD (hc.fderiv_apply ℝ v) hDs
  have iF' := DyadicAssembly.integrable_test_smul hU.measurableSet hf' hD (hc.fderiv_apply ℝ v) hDs
  have mG : MemLp (fun y => ∑ i, v i • g i y) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun i _ => (hg i).const_smul _
  have mG' : MemLp (fun y => ∑ i, v i • g' i y) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun i _ => (hg' i).const_smul _
  have iG := DyadicAssembly.integrable_test_smul hU.measurableSet mG hφ.continuous hc hs
  have iG' := DyadicAssembly.integrable_test_smul hU.measurableSet mG' hφ.continuous hc hs
  simp only [smul_add, Finset.sum_add_distrib]
  rw [integral_add iF iF', integral_add iG iG', hw φ hφ hc hs v, hw' φ hφ hc hs v] <;> abel

private theorem g1_affineReceiver_part {U : Set Phys} (hU : IsOpen U)
    (A B : H →L[ℝ] H) (P : Phys → ℝ) (Q : Fin 3 → Phys → ℝ)
    (hP : ContDiffOn ℝ ∞ P U)
    (hd : ∀ y ∈ U, ∀ i, fderiv ℝ P y (EuclideanSpace.single i 1) = Q i y)
    {J : List (Fin 3) → Phys → H} (hJ : IsHilbertSobolevJetOn U 2 J)
    (w : List (Fin 3)) (hw : w.length < 2) :
    g1WeakReceiver U (fun y => A (J w y) + P y • B (J w y))
      (fun i y => (A (J (i::w) y) + P y • B (J (i::w) y)) + Q i y • B (J w y)) := by
  intro φ hφ hc hs v
  have h := g1_receiver_affine_weak hU (hJ.memLp w hw.le)
    (fun i => hJ.memLp (i :: w) (Nat.succ_le_of_lt hw))
    (hJ.weak w hw) A B P hP φ hφ hc hs v
  refine h.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun y => ?_)))
  by_cases hy : y ∈ U
  · have he : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
    have hder : fderiv ℝ P y v = ∑ i, v i * Q i y := by
      conv_lhs => rw [he]
      simp only [map_sum, map_smul, hd y hy, smul_eq_mul]
    have bA : (∑ i, v i • A (J (i::w) y)) = A (∑ i, v i • J (i::w) y) := by
      simp only [map_sum, map_smul]
    have bB : (∑ i, v i • (P y • B (J (i::w) y))) =
        P y • B (∑ i, v i • J (i::w) y) := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
    have bQ : (∑ i, v i • (Q i y • B (J w y))) = fderiv ℝ P y v • B (J w y) := by
      rw [hder, Finset.sum_smul]
      simp only [smul_smul]
    simp only [smul_add, Finset.sum_add_distrib, bA, bB, bQ]
  · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    simp only [hz, zero_smul]

/-- An affine spectator family multiplies the literal 2B (`twoHole_conormal_tail_2B_statement`) receiver jet to
order two, with both product-rule terms in the second receiver derivative. -/
theorem g1_affine_receiver_jet2_holds : g1_affine_receiver_jet2_statement := by
  intro H _ _ _ U hU A B P hP hcap hd J hJ
  have ml (T : H →L[ℝ] H) (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (fun y => T (J w y)) 2 (volume.restrict U) := T.comp_memLp' (hJ.memLp _ hw)
  have mp (z w : List (Fin 3)) (hz : z.length ≤ 2) (hw : w.length ≤ 2) :
      MemLp (fun y => P z y • B (J w y)) 2 (volume.restrict U) := by
    obtain ⟨C,hC⟩ := hcap z hz
    exact g1_local_scalar_mul_memLp hU (ml B w hw) (hP z hz).continuousOn hC
  have ma (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (fun y => A (J w y) + P [] y • B (J w y)) 2 (volume.restrict U) :=
    (ml A w hw).add (mp [] w (by simp) hw)
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, w⟩⟩⟩
    · exact ma [] (by simp)
    · exact (ma [i] (by simp)).add (mp [i] [] (by simp) (by simp))
    · exact (ma [i,j] (by simp)).add
        (((mp [i] [j] (by simp) (by simp)).add (mp [j] [i] (by simp) (by simp))).add
          (mp [i,j] [] (by simp) (by simp)))
    · simp at hw
  · intro w hw
    rcases w with _ | ⟨j, _ | ⟨k, w⟩⟩
    · exact g1_affineReceiver_part hU A B (P []) (fun i => P [i])
        (hP [] (by simp)) (hd [] (by simp)) hJ [] (by simp)
    · have wa := g1_affineReceiver_part hU A B (P []) (fun i => P [i])
        (hP [] (by simp)) (hd [] (by simp)) hJ [j] (by simp)
      have wb := g1_affineReceiver_part hU (0 : H →L[ℝ] H) B (P [j]) (fun i => P [i,j])
        (hP [j] (by simp)) (hd [j] (by simp)) hJ [] (by simp)
      have wb' : g1WeakReceiver U (fun y => P [j] y • B (J [] y))
          (fun i y => P [j] y • B (J [i] y) + P [i,j] y • B (J [] y)) := by
        simpa only [ContinuousLinearMap.zero_apply, zero_add] using wb
      have h := g1_weakReceiver_add hU (ma [j] (by simp)) (mp [j] [] (by simp) (by simp))
        (fun i => (ma [i,j] (by simp)).add (mp [i] [j] (by simp) (by simp)))
        (fun i => (mp [j] [i] (by simp) (by simp)).add (mp [i,j] [] (by simp) (by simp)))
        wa wb'
      intro φ hφ hc hs v
      refine (h φ hφ hc hs v).trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun y => ?_)))
      refine congrArg (φ y • ·) (Finset.sum_congr rfl fun i _ => ?_)
      refine congrArg (v i • ·) ?_
      simp only [g1AffineReceiverJet2, Pi.add_apply, add_assoc]
    · simp at hw

end ThermalCrystals.Ground
