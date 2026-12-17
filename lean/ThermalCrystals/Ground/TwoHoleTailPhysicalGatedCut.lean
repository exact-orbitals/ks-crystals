import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondSuccessor

/-! A cut quotient and the plain quotient have identical value
after a mask whose support lies in the plateau. This holds for
every input, including the finite first quotient. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 μ

theorem physical_gate_shift (W : H →L[ℂ] H) (ρ η : Phys → ℝ)
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (T : K →L[ℂ] K)
    (read : ∀ u, ⇑(W u) =ᵐ[μ] fun y => ρ y • T (u y))
    (flat : ∀ y, ρ y ≠ 0 → η y = 1) (h : Phys) (u : H) :
    W (cutShift _ mη h u) = W (yShift h u) := by
  apply Lp.ext
  filter_upwards [read (cutShift _ mη h u), read (yShift h u), cutShift_ae _ mη h u,
    yShift_ae h u] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hy : ρ y = 0
  · rw [hy, zero_smul, zero_smul]
  · rw [flat y hy, Complex.ofReal_one, one_smul]

theorem physical_inner_cut_read (W : H →L[ℂ] H) (ρ η : Phys → ℝ)
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ) (T : K →L[ℂ] K)
    (read : ∀ u, ⇑(W u) =ᵐ[μ] fun y => ρ y • T (u y))
    (flat : ∀ y, ρ y ≠ 0 → η y = 1) (i : Fin 3) (s : ℝ) (u : H) :
    W (physicalCutOp (cutShift _ mη (s • EuclideanSpace.single i 1)) s u) =
      W (yQuot i s u) := by
  rw [physicalCutOp_apply, yQuot_apply, W.map_smul_of_tower, W.map_sub,
    physical_gate_shift W ρ η mη T read flat, W.map_smul_of_tower, W.map_sub]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
