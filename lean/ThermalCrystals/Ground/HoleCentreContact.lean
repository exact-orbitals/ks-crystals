module

public import ThermalCrystals.Ground.NuclearCutoffDefs

/-!
# The contact vanishes at the centre of the hole

If the column vanishes when one of the spectators is within distance `b` of `c`, and `2 r₀ ≤ b`,
then the column localized to the ball of radius `2 r₀` about `c` in the position of one spectator
vanishes, and so does its trace at `c`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground

open Interacting

/-- Under a hole of radius `b` about `c`, the column as a function of the position of one
spectator vanishes at almost every point of the hole. -/
theorem holdOneMoreL2_eq_zero_of_hasHole (S : Lattice) {n m : ℕ} (hn : n = m + 1) (c : Phys)
    {b : ℝ} (v : ColumnSpace S n) (hhole : Transport.HasHole S c b v) :
    ∀ᵐ θ ∂cellMeasure S, θ ∈ torusBall S c b → holdOneMoreL2 S hn v θ = 0 := by
  filter_upwards [ae_holdOneMore (S := S) hn hhole] with θ hθ hmem
  by_cases hm : MemLp (holdOneMoreFun S hn v θ) 2 (twoTagColumnMeasure S m)
  · apply Lp.ext
    filter_upwards [coeFn_curryL2 hm, hθ, Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := twoTagColumnMeasure S m)] with p hsel hp hz0
    rw [hz0]
    refine hsel.trans ?_
    unfold holdOneMoreFun
    by_cases hvz : v (holdOneMore hn (θ, p)) = 0
    · rw [hvz, mul_zero]; rfl
    · exfalso
      have hcount := hp hvz
      have hpos : (0 : ℝ) < electronCount (torusBall S c b)
          (holdOneMore hn (θ, p)).2.2 := by
        classical
        unfold electronCount
        refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨Fin.cast hn.symm 0, ?_⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [holdOneMore]
        rw [tagJoin_apply]
        simpa using hmem
      linarith
  · exact curryL2_of_not_memLp hm

/-- The trace of the localized column at the centre of the hole is zero. -/
theorem secondElectronDensity_centre_eq_zero (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (hb : 2 * r₀ ≤ b) (c : Phys) (v : ColumnSpace S n)
    (hhole : Transport.HasHole S c b v) :
    secondElectronDensity S hn hr₀ c v = 0 := by
  have hae : ∀ᵐ θ ∂cellMeasure S,
      (nuclearChartCutoff S hr₀ c θ : ℂ) • holdOneMoreL2 S hn v θ = 0 := by
    filter_upwards [holdOneMoreL2_eq_zero_of_hasHole S hn c v hhole] with θ hθ
    by_cases hin : ‖Transport.chartPoint S c θ - c‖ < 2 * r₀
    · rw [hθ ⟨Transport.chartPoint S c θ, by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith,
        Transport.reducePosition_chartPoint S c θ⟩, smul_zero]
    · have h0 : nuclearChartCutoff S hr₀ c θ = 0 :=
        (nuclearChartBump hr₀).zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hin)
      rw [h0, Complex.ofReal_zero, zero_smul]
  have hae_μ := (ae_cellMeasure_iff S).mp hae
  have hco : UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr₀ c θ : ℂ) • holdOneMoreL2 S hn v θ) = 0 := by
    funext k
    unfold UnitAddTorus.mFourierCoeff
    rw [Pi.zero_apply]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hae_μ] with θ hθ
    rw [hθ, smul_zero]
  unfold secondElectronDensity spectatorPointTrace spectatorPointValue
  rw [hco]
  simp

end ThermalCrystals.Ground
