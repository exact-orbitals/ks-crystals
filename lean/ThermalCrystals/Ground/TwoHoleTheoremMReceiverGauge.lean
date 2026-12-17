import ThermalCrystals.Ground.TheoremJLocalJetHolder

/-! # Theorem M: globalize the ungauged axis forcing on a smaller receiver ball -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground

open LocalJetHolder

open private term_sq_le sq_add_le tsupport_hcd_subset from ThermalCrystals.Ground.TheoremJLocalJetHolder

private theorem local_receiver_norm_le {p : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {J : List (Fin 3) → Phys → K} (hJ : IsHilbertSobolevJet p J)
    (U : Set Phys) : localJetNormSq U J p ≤ hilbertJetNormSq J p := by
  have hrows : ∀ k w, k + w.length ≤ p → localJetIntegral U J k w ≤ hardyJetIntegral J k w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp only [localJetIntegral, hardyJetIntegral]
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _)
        ((hJ.memLp w (by omega)).integrable_norm_pow (by norm_num))
    | succ k ih =>
      intro w hw
      simp only [localJetIntegral, hardyJetIntegral]
      exact Finset.sum_le_sum fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
  exact Finset.sum_le_sum fun k hk => hrows k [] (by simpa using Finset.mem_range.mp hk)

private theorem cutJet_first_cost {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {s M : ℝ} {J : List (Fin 3) → Phys → K} (hJ : IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 J)
    {χ : Phys → ℝ} (hχ : tsupport χ ⊆ ball (0 : Phys) s)
    (h0 : ∀ y, ‖χ y‖ ≤ M) (h1 : ∀ i y, ‖hardyCartesianDerivative χ [i] y‖ ≤ M) :
    hardyJetIntegral (cutJet χ J) 1 [] ≤ 6 * M ^ 2 * localJetNormSq (ball (0 : Phys) s) J 2 := by
  let U := ball (0 : Phys) s
  let P (w : List (Fin 3)) := U.indicator (fun y => ‖J w y‖ ^ 2)
  let A (w : List (Fin 3)) := ∫ y in U, ‖J w y‖ ^ 2
  have hp (w : List (Fin 3)) (hw : w.length ≤ 2) : Integrable (P w) :=
    (integrable_indicator_iff measurableSet_ball).2 ((hJ.memLp w hw).integrable_norm_pow (by norm_num))
  have he (w : List (Fin 3)) : ∫ y, P w y = A w := integral_indicator measurableSet_ball
  have ha (w : List (Fin 3)) : 0 ≤ A w := integral_nonneg (fun _ => sq_nonneg _)
  have hz0 (y : Phys) (hy : y ∉ U) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hχ h))
  have hz1 (i : Fin 3) (y : Phys) (hy : y ∉ U) : hardyCartesianDerivative χ [i] y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hχ (tsupport_hcd_subset [i] h)))
  have hrow (i : Fin 3) : ∫ y, ‖cutJet χ J [i] y‖ ^ 2 ≤ 2 * M ^ 2 * (A [] + A [i]) := by
    have hbound (y : Phys) : ‖cutJet χ J [i] y‖ ^ 2 ≤ (2 * M ^ 2) * (P [] y + P [i] y) := by
      have e1 := term_sq_le (h1 i) (hz1 i) (J []) y
      have e2 := term_sq_le h0 hz0 (J [i]) y
      exact sq_add_le.trans (by linarith)
    have hI : Integrable (fun y => P [] y + P [i] y) := (hp [] (by simp)).add (hp [i] (by simp))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hI.const_mul _) (ae_of_all _ hbound)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hp [] (by simp)) (hp [i] (by simp)), he, he]
  have hnorm : localJetNormSq U J 2 = A [] + (∑ i : Fin 3, A [i]) +
      ∑ i : Fin 3, ∑ j : Fin 3, A [j, i] := by
    simp only [localJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, localJetIntegral, A]
  change (∑ i : Fin 3, ∫ y, ‖cutJet χ J [i] y‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i : Fin 3, 2 * M ^ 2 * (A [] + A [i]) := Finset.sum_le_sum fun i _ => hrow i
    _ = 2 * M ^ 2 * (3 * A [] + ∑ i : Fin 3, A [i]) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 6 * M ^ 2 * localJetNormSq U J 2 := by
      rw [hnorm]
      have hA1 : 0 ≤ ∑ i : Fin 3, A [i] := Finset.sum_nonneg fun i _ => ha _
      have hA2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A [j, i] :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha _
      nlinarith [mul_nonneg (sq_nonneg M) hA1, mul_nonneg (sq_nonneg M) hA2]

/-- Undo the receiver cusp gauge on an interior half-ball and export a global
receiver jet with the full `H²` norm, including order one. In the physical
application the LogShellTrace input is `logShellTrace_yCuspGauge_sobolevEquiv_holds`. -/
theorem twoHoleTheoremM_receiver_ungauge_jet
    (hGauge : logShellTrace_yCuspGauge_sobolevEquiv_statement.{u}) (ζ s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K] (J : List (Fin 3) → Phys → K),
      IsHilbertSobolevJet 2 J →
      ∃ J' : List (Fin 3) → Phys → K,
        IsHilbertSobolevJet 2 J' ∧
        (∀ y ∈ ball (0 : Phys) (s / 2), J' [] y = Real.exp (-ζ * ‖y‖) • J [] y) ∧
        hilbertJetNormSq J' 2 ≤ C * hilbertJetNormSq J 2 := by
  obtain ⟨Cg, hCg, hg, -⟩ := hGauge (-ζ) s hs
  obtain ⟨χ, hχ, hc, hsup, hplateau⟩ := exists_local_cutoff 3 s hs
  obtain ⟨M, _, h0, h1, h2⟩ := exists_cutoff_bounds hχ hc
  let Cc := M ^ 2 * (4 * ((3 : ℝ) + 1) ^ 2 + 1) + 6 * M ^ 2
  have hCc : 0 ≤ Cc := by dsimp [Cc]; positivity
  refine ⟨Cc * Cg, mul_nonneg hCc hCg, ?_⟩
  intro K _ _ _ _ _ J hJ
  have hloc : IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 J :=
    ⟨fun v hv => (hJ.memLp v hv).mono_measure Measure.restrict_le_self,
      fun v hv φ hφ hφc _ t => hJ.weak v hv φ hφ hφc t⟩
  obtain ⟨Jg, hval, hJg, hNg⟩ := hg K J hloc
  refine ⟨cutJet χ Jg, cutJet_isJet hJg hχ hc hsup, ?_, ?_⟩
  · intro y hy
    change χ y • Jg [] y = _
    have hy' := mem_ball_zero_iff.mp hy
    rw [hplateau y hy'.le, one_smul, hval y (mem_ball_zero_iff.mpr (by linarith))]
  · have he := cutJet_energy hJg hsup h0 h1 h2
    have h₁ := cutJet_first_cost hJg hsup h0 h1
    have hcut : hilbertJetNormSq (cutJet χ Jg) 2 ≤ Cc * localJetNormSq (ball (0 : Phys) s) Jg 2 := by
      simp only [hilbertJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Cc]
      norm_num at he ⊢
      linarith only [he, h₁]
    calc
      _ ≤ Cc * localJetNormSq (ball (0 : Phys) s) Jg 2 := hcut
      _ ≤ Cc * (Cg * localJetNormSq (ball (0 : Phys) s) J 2) := mul_le_mul_of_nonneg_left hNg hCc
      _ ≤ (Cc * Cg) * hilbertJetNormSq J 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (local_receiver_norm_le hJ _) (mul_nonneg hCc hCg)

end ThermalCrystals.Ground
