import ThermalCrystals.Ground.TwoHoleAxisLaplacian
import ThermalCrystals.Ground.TwoHoleLeafStatements

/-! # Theorem M: the gauged axis forcing has a bounded receiver jet

The tested axis row uses the `G2` trace plus one half of the trace of the
lifted Laplacian. This module produces its global receiver `H²` jet and
the uniform squared norm bound before the receiver gauge is undone.
-/

noncomputable section

open MeasureTheory Set Filter

universe u

namespace ThermalCrystals.Ground

open private hardyJetIntegral_sum_bound from ThermalCrystals.Ground.TwoHoleAxisLaplacian

private theorem hilbertJetNormSq_add_bound {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J D : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJet p J) (hD : IsHilbertSobolevJet p D) :
    hilbertJetNormSq (fun w y => J w y + D w y) p ≤
      2 * (hilbertJetNormSq J p + hilbertJetNormSq D p) := by
  let V : Bool → List (Fin n) → EuclideanSpace ℝ (Fin n) → H := fun i => cond i J D
  have hV : ∀ i, IsHilbertSobolevJet p (V i) := by intro i; cases i <;> assumption
  rw [hilbertJetNormSq, hilbertJetNormSq, hilbertJetNormSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hlen : e + ([] : List (Fin n)).length ≤ p := by
    simpa only [List.length_nil, add_zero, Nat.lt_succ_iff] using Finset.mem_range.mp he
  simpa only [Fintype.sum_bool, V, Bool.cond_true, Bool.cond_false, Fintype.card_bool, Nat.cast_ofNat]
    using hardyJetIntegral_sum_bound V hV e [] hlen

/-- The axial source used in the tested row, before the secondary gauge is
removed. The coefficients are taken in physical receiver `L²`. -/
def twoHoleAxisGaugedForcing {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (G U : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K) :
    Lp K 2 (volume : Measure Phys) :=
  mixedTrace G [] 0 + (1 / 2 : ℝ) • ∑ i, mixedTrace (fun w v => U (w ++ [i, i]) v) [] 0

/-- Construct the gauged forcing jet of the tested second-trace equation from the (G2) source
and the lifted-mode kinetic jet. The bound is independent of the cell and spectator Hilbert space. -/
theorem twoHoleTheoremM_axis_forcing_jet (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (G U : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K),
      IsMixedSobolevJet (d + 2) 2 G → IsMixedSobolevJet (d + 4) 2 U →
        ∃ J : List (Fin 3) → Phys → K,
          IsHilbertSobolevJet 2 J ∧
          J [] =ᵐ[(volume : Measure Phys)] ⇑(twoHoleAxisGaugedForcing G U) ∧
          hilbertJetNormSq J 2 ≤ C * (mixedJetNormSq G (d + 2) 2 + mixedJetNormSq U (d + 4) 2) := by
  obtain ⟨Cg, hCg, hg⟩ := mixed_trace.{u} (2 * d + 3) 3 (d + 2) 2 (by omega)
  obtain ⟨Cu, hCu, hu⟩ := laplacian_trace_normSq_bound.{u} d
  refine ⟨2 * max Cg Cu, mul_nonneg (by norm_num) (hCg.trans (le_max_left _ _)), ?_⟩
  intro K _ _ _ _ _ G U hG hU
  let g := fun v => (mixedTrace G v 0 : Phys → K)
  let l := fun v y => ∑ i, (mixedTrace (fun w b => U (w ++ [i, i]) b) v 0 : Phys → K) y
  let T : K →L[ℝ] K := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ K
  have hT : ‖T‖ ≤ 1 := by
    calc ‖T‖ = (1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ K‖ := by simp [T, norm_smul]
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ ≤ 1 := by norm_num
  have hgl : IsHilbertSobolevJet 2 g := ((hg K G hG).2 0).1
  have hll : IsHilbertSobolevJet 2 l := laplacian_trace_isJet d K U hU
  have hn : 0 ≤ hilbertJetNormSq l 2 := Finset.sum_nonneg fun i _ => hardyJetIntegral_nonneg _ i []
  have hlT : hilbertJetNormSq (fun v y => T (l v y)) 2 ≤ hilbertJetNormSq l 2 := by
    refine (hilbertJetNormSq_map_clm_le hll T).trans ?_
    exact mul_le_of_le_one_left hn (by simpa using pow_le_pow_left₀ (norm_nonneg T) hT 2)
  let J := fun v y => g v y + T (l v y)
  refine ⟨J, hgl.add (hll.map_clm T), ?_, ?_⟩
  · let L (i : Fin (2 * d + 3)) := mixedTrace (fun w b => U (w ++ [i, i]) b) [] 0
    change J [] =ᵐ[(volume : Measure Phys)]
      ⇑(mixedTrace G [] 0 + (1 / 2 : ℝ) • ∑ i, L i)
    filter_upwards [Lp.coeFn_add (mixedTrace G [] 0) ((1 / 2 : ℝ) • ∑ i, L i),
      Lp.coeFn_smul (1 / 2 : ℝ) (∑ i, L i), Lp.coeFn_finsetSum Finset.univ L] with y hy hs hsum
    have hsum' : (∑ i, L i) y = ∑ i, L i y := by simpa only [Finset.sum_apply] using hsum
    simp only [J, g, T, l, smul_apply, ContinuousLinearMap.id_apply]
    exact ((hy.trans (congrArg ((mixedTrace G [] 0) y + ·) (hs.trans
      (congrArg ((1 / 2 : ℝ) • ·) hsum')))).symm)
  · calc
      _ ≤ 2 * (hilbertJetNormSq g 2 + hilbertJetNormSq (fun v y => T (l v y)) 2) :=
        hilbertJetNormSq_add_bound hgl (hll.map_clm T)
      _ ≤ 2 * (Cg * mixedJetNormSq G (d + 2) 2 + Cu * mixedJetNormSq U (d + 4) 2) :=
        mul_le_mul_of_nonneg_left (add_le_add ((hg K G hG).2 0).2 (hlT.trans (hu K U hU))) (by norm_num)
      _ ≤ 2 * (max Cg Cu * mixedJetNormSq G (d + 2) 2 +
          max Cg Cu * mixedJetNormSq U (d + 4) 2) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mixedJetNormSq_nonneg _ _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (mixedJetNormSq_nonneg _ _ _))) (by norm_num)
      _ = _ := by ring

end ThermalCrystals.Ground
