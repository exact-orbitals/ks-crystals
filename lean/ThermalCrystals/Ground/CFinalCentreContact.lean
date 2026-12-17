import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements

/-!
# No promoted contact at the centre of the hole

When the centre `c` of the one-hole vector is itself a nucleus, the transport ball contains `c`.
Under `Transport.HasHole S c b v` with `2 r₀ ≤ b`, the localized slice
`s3aNuclearCutoff S hr₀ c • singleSelection S hn v` vanishes almost everywhere, so the promoted
contact at `c` is zero (`oneHolePromotedContact_centre_eq_zero`). The closing step therefore runs
over the nuclei different from `c`, where the decay statement applies.
-/

noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Under a hole of radius `b` at `c`, single selection vanishes at almost every point of the
hole. -/
theorem singleSelection_eq_zero_of_hasHole (S : Lattice) {n m : ℕ} (hn : n = m + 1) (c : Phys)
    {b : ℝ} (v : ColumnSpace S n) (hhole : Transport.HasHole S c b v) :
    ∀ᵐ θ ∂cellMeasure S, θ ∈ radialCoreBall S c b → singleSelection S hn v θ = 0 := by
  filter_upwards [ae_singleSelectionMap (S := S) hn hhole] with θ hθ hmem
  by_cases hm : MemLp (singleSelectionFun S hn v θ) 2 (columnMeasure' S m)
  · apply Lp.ext
    filter_upwards [coeFn_curryL2 hm, hθ, Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := columnMeasure' S m)] with p hsel hp hz0
    rw [hz0]
    refine hsel.trans ?_
    unfold singleSelectionFun
    by_cases hvz : v (singleSelectionMap hn (θ, p)) = 0
    · rw [hvz, mul_zero]; rfl
    · exfalso
      have hcount := hp hvz
      have hpos : (0 : ℝ) < taggedCount (radialCoreBall S c b)
          (singleSelectionMap hn (θ, p)).2.2 := by
        classical
        unfold taggedCount regionTagCount
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨Fin.cast hn.symm 0, ?_⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [singleSelectionMap]
        rw [tagJoin_apply]
        simpa using hmem
      linarith
  · exact curryL2_of_not_memLp hm

/-- **No promoted contact at the hole centre.** -/
theorem oneHolePromotedContact_centre_eq_zero (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (hb : 2 * r₀ ≤ b) (c : Phys) (v : ColumnSpace S n)
    (hhole : Transport.HasHole S c b v) :
    oneHolePromotedContact S hn hr₀ c v = 0 := by
  have hae : ∀ᵐ θ ∂cellMeasure S,
      (s3aNuclearCutoff S hr₀ c θ : ℂ) • singleSelection S hn v θ = 0 := by
    filter_upwards [singleSelection_eq_zero_of_hasHole S hn c v hhole] with θ hθ
    by_cases hin : ‖Transport.chartPoint S c θ - c‖ < 2 * r₀
    · rw [hθ ⟨Transport.chartPoint S c θ, by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith,
        Transport.cellPoint_chartPoint S c θ⟩, smul_zero]
    · have h0 : s3aNuclearCutoff S hr₀ c θ = 0 :=
        (s3aChartBump hr₀).zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hin)
      rw [h0, Complex.ofReal_zero, zero_smul]
  have hae_μ := (ae_cellMeasure_iff S).mp hae
  have hco : UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ c θ : ℂ) • singleSelection S hn v θ) = 0 := by
    funext k
    unfold UnitAddTorus.mFourierCoeff
    rw [Pi.zero_apply]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hae_μ] with θ hθ
    rw [hθ, smul_zero]
  unfold oneHolePromotedContact spectatorPointTrace spectatorPointValue
  rw [hco]
  simp

end ThermalCrystals.Ground
