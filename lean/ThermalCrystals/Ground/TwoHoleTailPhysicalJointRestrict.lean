import ThermalCrystals.Ground.TwoHoleTailPhysicalJointPayment

/-! The physical trace requires the dilation even for a zero x-word
allowance. Restrict just the legal indices of the paid data, leaving
the root and both joint representatives unchanged. -/

noncomputable section

namespace ThermalCrystals.Ground.ColumnEngine

theorem PhysicalJointOutput.restrict {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {ev : Q →L[ℂ] K} {root : ℕ → ℕ → ℝ → ℝ → Phys × Phys → K}
    {m₀ j₀ j : ℕ} {qmax ε r s price : ℝ}
    (paid : PhysicalJointOutput ev root m₀ j qmax ε r s price) (hj : j₀ ≤ j) :
    PhysicalJointOutput ev root m₀ j₀ qmax ε r s price := by
  intro k hk i hi p q hp hp₂ hq hqm
  obtain ⟨c, u, v, base, mem, read, value, rows, jet, bound⟩ := paid k hk i hi p q hp hp₂ hq hqm
  exact ⟨c, u, v, base,
    fun σ w hσ => mem σ w (hσ.trans hj),
    fun σ w hσ => read σ w (hσ.trans hj),
    fun σ w hσ => value σ w (hσ.trans hj),
    fun σ X w hσ => rows σ X w (lt_of_lt_of_le hσ hj),
    fun σ hσ => jet σ (hσ.trans hj),
    fun σ w hσ => bound σ w (hσ.trans hj)⟩

end ThermalCrystals.Ground.ColumnEngine
