import ThermalCrystals.ProbeFree

/-!
# Riemann sums on the Γ-centred Brillouin-zone grid

The half-open cubes based at `gridPoint G j` partition `BZ`.  We estimate the difference between a
grid average and the zone integral from a uniform bound on the oscillation over each cube, then
specialize to Lipschitz functions and continuous functions on the closed unit cube.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ThermalCrystals

/-- The half-open grid cube with lower-left corner `gridPoint G j`. -/
def gridCube (G : ℕ) (j : Fin 3 → Fin G) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (gridPoint G j i) ((((j i : ℕ) : ℝ) + 1) / G)

lemma measurableSet_gridCube (G : ℕ) (j : Fin 3 → Fin G) : MeasurableSet (gridCube G j) := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma gridCube_subset_BZ {G : ℕ} (hG : 0 < G) (j : Fin 3 → Fin G) : gridCube G j ⊆ BZ := by
  intro κ hκ i _
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hκi := hκ i (Set.mem_univ i)
  refine ⟨hκi.1.trans' ?_, hκi.2.trans_le ?_⟩
  · exact (gridPoint_mem_BZ hG j i (Set.mem_univ i)).1
  · rw [div_le_one hG0]
    exact_mod_cast (j i).isLt

lemma iUnion_gridCube {G : ℕ} (hG : 0 < G) : ⋃ j, gridCube G j = BZ := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j => gridCube_subset_BZ hG j
  · intro κ hκ
    have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
    have hcoord : ∀ i, ∃ n < G, κ i ∈ Set.Ico ((n : ℝ) / G) (((n : ℝ) + 1) / G) := by
      intro i
      have hmem : κ i ∈ Set.Ico (((0 : ℕ) : ℝ) / G) (((G : ℕ) : ℝ) / G) := by
        simpa [div_self hG0.ne'] using hκ i (Set.mem_univ i)
      have hu := Ico_subset_biUnion_Ico G (fun n : ℕ => (n : ℝ) / G) hmem
      simp only [Set.mem_iUnion, Finset.mem_range] at hu
      obtain ⟨n, hn, hni⟩ := hu
      exact ⟨n, hn, by simpa using hni⟩
    choose n hnG hnκ using hcoord
    let j : Fin 3 → Fin G := fun i => ⟨n i, hnG i⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i _
    exact hnκ i

lemma pairwiseDisjoint_gridCube (G : ℕ) :
    Pairwise (fun j l => Disjoint (gridCube G j) (gridCube G l)) := by
  intro j l hjl
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ l i := by
    by_contra h
    push Not at h
    exact hjl (funext h)
  rw [Set.disjoint_left]
  intro κ hjκ hlκ
  have hj := hjκ i (Set.mem_univ i)
  have hl := hlκ i (Set.mem_univ i)
  change ((j i : ℕ) : ℝ) / G ≤ κ i ∧ κ i < ((((j i : ℕ) : ℝ) + 1) / G) at hj
  change ((l i : ℕ) : ℝ) / G ≤ κ i ∧ κ i < ((((l i : ℕ) : ℝ) + 1) / G) at hl
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (((j i : ℕ) : ℝ) + 1) / G ≤ ((l i : ℕ) : ℝ) / G := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact (not_lt_of_ge hl.1) (hj.2.trans_le hle)
  · have hle : (((l i : ℕ) : ℝ) + 1) / G ≤ ((j i : ℕ) : ℝ) / G := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hgt
    exact (not_lt_of_ge hj.1) (hl.2.trans_le hle)

lemma volume_gridCube {G : ℕ} (hG : 0 < G) (j : Fin 3 → Fin G) :
    volume (gridCube G j) = ENNReal.ofReal (((G : ℝ) ^ 3)⁻¹) := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  rw [gridCube, Real.volume_pi_Ico]
  have hterm : ∀ i : Fin 3,
      ENNReal.ofReal (((((j i : ℕ) : ℝ) + 1) / G) - gridPoint G j i) =
        ENNReal.ofReal (1 / G) := by
    intro i
    congr 1
    unfold gridPoint
    ring
  simp_rw [hterm]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / G)]
  congr 1
  rw [one_div, inv_pow]

lemma dist_gridPoint_le {G : ℕ} (hG : 0 < G) (j : Fin 3 → Fin G) {κ : Fin 3 → ℝ}
    (hκ : κ ∈ gridCube G j) : dist κ (gridPoint G j) ≤ 1 / G := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hi := hκ i (Set.mem_univ i)
  change gridPoint G j i ≤ κ i ∧ κ i < ((((j i : ℕ) : ℝ) + 1) / G) at hi
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
  have heq : (((j i : ℕ) : ℝ) + 1) / G = gridPoint G j i + 1 / G := by
    unfold gridPoint
    ring
  rw [heq] at hi
  linarith [hi.2]

lemma integrableOn_gridCube {G : ℕ} (hG : 0 < G) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IntegrableOn f BZ) (j : Fin 3 → Fin G) : IntegrableOn f (gridCube G j) :=
  hf.mono_set (gridCube_subset_BZ hG j)

lemma grid_avg_sub_integral_le_of_bound {G : ℕ} (hG : 0 < G) {f : (Fin 3 → ℝ) → ℝ}
    (hf : IntegrableOn f BZ) {C : ℝ}
    (hbound : ∀ j κ, κ ∈ gridCube G j → |f κ - f (gridPoint G j)| ≤ C) :
    |((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, f (gridPoint G j) - ∫ κ in BZ, f κ| ≤ C := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hfi : ∀ j : Fin 3 → Fin G, IntegrableOn f (gridCube G j) :=
    integrableOn_gridCube hG hf
  have hconsti : ∀ j : Fin 3 → Fin G,
      IntegrableOn (fun _ : Fin 3 → ℝ => f (gridPoint G j)) (gridCube G j) := by
    intro j
    apply integrableOn_const
    · rw [volume_gridCube hG]
      exact ENNReal.ofReal_ne_top
    · simp
  have hconst : ∀ j : Fin 3 → Fin G,
      ∫ _κ in gridCube G j, f (gridPoint G j) = ((G : ℝ) ^ 3)⁻¹ * f (gridPoint G j) := by
    intro j
    rw [setIntegral_const, Measure.real, volume_gridCube hG,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hsplit : ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, f (gridPoint G j) =
      ∑ j : Fin 3 → Fin G, ∫ _κ in gridCube G j, f (gridPoint G j) := by
    simp_rw [hconst]
    rw [Finset.mul_sum]
  have hint : ∫ κ in BZ, f κ = ∑ j : Fin 3 → Fin G, ∫ κ in gridCube G j, f κ := by
    rw [← iUnion_gridCube hG]
    exact integral_iUnion_fintype (fun j => measurableSet_gridCube G j)
      (pairwiseDisjoint_gridCube G) hfi
  rw [hsplit, hint, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin 3 → Fin G, ((∫ _κ in gridCube G j, f (gridPoint G j)) -
        ∫ κ in gridCube G j, f κ)|
        ≤ ∑ j : Fin 3 → Fin G, |(∫ _κ in gridCube G j, f (gridPoint G j)) -
          ∫ κ in gridCube G j, f κ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3 → Fin G, |∫ κ in gridCube G j, f (gridPoint G j) - f κ| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_sub (hconsti j) (hfi j)]
    _ ≤ ∑ _j : Fin 3 → Fin G, C * ((G : ℝ) ^ 3)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      calc
        |∫ κ in gridCube G j, f (gridPoint G j) - f κ| =
            ‖∫ κ in gridCube G j, f (gridPoint G j) - f κ‖ := (Real.norm_eq_abs _).symm
        _ ≤ C * volume.real (gridCube G j) := norm_setIntegral_le_of_norm_le_const_ae'
          (by rw [volume_gridCube hG]; exact ENNReal.ofReal_lt_top)
          (Eventually.of_forall fun κ hκ => by
            simpa [Real.norm_eq_abs, abs_sub_comm] using hbound j κ hκ)
        _ = C * ((G : ℝ) ^ 3)⁻¹ := by
          rw [Measure.real, volume_gridCube hG, ENNReal.toReal_ofReal (by positivity)]
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      push_cast
      ring

lemma integrableOn_BZ_of_continuousOn {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)) : IntegrableOn f BZ := by
  apply hf.integrableOn_of_subset_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
    measurableSet_BZ
  · intro κ hκ i _
    have hi := hκ i (Set.mem_univ i)
    exact ⟨hi.1, hi.2.le⟩
  · rw [volume_BZ]
    exact ENNReal.one_ne_top

/-- **Convergence of Γ-grid Riemann sums.** Continuity on the closed unit cube suffices. -/
theorem tendsto_grid_avg {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun G : ℕ => ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, f (gridPoint G j))
      atTop (𝓝 (∫ κ in BZ, f κ)) := by
  have hfi : IntegrableOn f BZ := integrableOn_BZ_of_continuousOn hf
  have hcompact : IsCompact (Set.pi (Set.univ : Set (Fin 3)) fun _ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : BZ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro κ hκ i _
    have hi := hκ i (Set.mem_univ i)
    exact ⟨hi.1, hi.2.le⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun G hGN => ?_⟩
  have hG : 0 < G := by omega
  have hGNR : (N : ℝ) + 1 ≤ G := by exact_mod_cast hGN
  have hrecip : 1 / (G : ℝ) ≤ 1 / (N + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hGNR
  have herror : |((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G, f (gridPoint G j) -
      ∫ κ in BZ, f κ| ≤ ε / 2 := by
    apply grid_avg_sub_integral_le_of_bound hG hfi
    intro j κ hκ
    have hdist : dist κ (gridPoint G j) < δ :=
      (dist_gridPoint_le hG j hκ).trans_lt (hrecip.trans_lt hN)
    have hmem : κ ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
      hclosed (gridCube_subset_BZ hG j hκ)
    have hcorner : gridPoint G j ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
      hclosed (gridPoint_mem_BZ hG j)
    have hclose := hδf κ hmem (gridPoint G j) hcorner hdist
    exact (by simpa [Real.dist_eq] using hclose.le)
  rw [Real.dist_eq]
  exact herror.trans_lt (by linarith)

end ThermalCrystals
