import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondSuccessor
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

/-! Compare the actual cut successor with a globally convergent quotient
after the fixed output gate. Only the wider y mask is used at both
endpoints. The translated test mask does not enter this identity. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open private yQuot_value_ae from ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 μ

private theorem cut_op_ae (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (h : Phys) (t : ℝ) (u : H) :
    ⇑(physicalCutOp (cutShift _ mη h) t u) =ᵐ[μ]
      fun y => t⁻¹ • ((η y : ℂ) • u (y+h) - u y) := by
  rw [physicalCutOp_apply]
  filter_upwards [Lp.coeFn_smul t⁻¹ (cutShift _ mη h u - u),
    Lp.coeFn_sub (cutShift _ mη h u) u, cutShift_ae _ mη h u] with y hs hd he
  have scale : (t⁻¹ • (cutShift _ mη h u - u)) y =
      t⁻¹ • ((cutShift _ mη h u - u) y) := hs
  have diff : (cutShift _ mη h u - u) y = cutShift _ mη h u y - u y := hd
  have point : cutShift _ mη h u y = (η y : ℂ) • u (y+h) := he
  exact scale.trans (congrArg (fun z : K => t⁻¹ • z)
    (diff.trans (congrArg (fun z : K => z - u y) point)))

theorem physical_second_gate (T W B : K →L[ℂ] K) (cancel : ∀ f, T (B (W f)) = T f)
    (a b η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (J Jw : H →L[ℂ] H)
    (read : ∀ u, ⇑(J u) =ᵐ[μ] fun y => a y • T (u y))
    (wide : ∀ u, ⇑(Jw u) =ᵐ[μ] fun y => b y • W (u y))
    (j : Fin 3) (t : ℝ) (flat : ∀ y, a y ≠ 0 → η y = 1 ∧ b y = 1 ∧
      b (y + t • EuclideanSpace.single j 1) = 1) (u : H) :
    J (physicalCutOp (cutShift _ mη (t • EuclideanSpace.single j 1)) t u) =
      J (B.compLp (yQuot j t (Jw u))) := by
  let h := t • EuclideanSpace.single j (1:ℝ)
  have tr := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae.eventually (wide u)
  apply Lp.ext
  filter_upwards [read (physicalCutOp (cutShift _ mη h) t u), read (B.compLp (yQuot j t (Jw u))),
    cut_op_ae η mη h t u, B.coeFn_compLp (yQuot j t (Jw u)), yQuot_value_ae j t (Jw u),
    wide u, tr] with y h₁ h₂ h₃ h₄ h₅ hz ht
  rw [h₁, h₂]
  by_cases hy : a y = 0
  · rw [hy, zero_smul, zero_smul]
  obtain ⟨hη, hb, hb'⟩ := flat y hy
  change Jw u (y+h) = b (y+h) • W (u (y+h)) at ht
  rw [h₃, h₄, h₅, ht, hz, hη, hb, hb', Complex.ofReal_one]
  simp only [one_smul]
  rw [
    B.map_smul_of_tower, B.map_sub, T.map_smul_of_tower, T.map_sub, T.map_smul_of_tower,
    T.map_sub, cancel, cancel]

/-- Move the fixed x cutoff past the local graph readout using the
multiplicative plateau, without dividing by the cutoff. -/
theorem physical_second_local_identity (J W B L D : H →L[ℂ] H)
    (gate : ∀ u, J (L u) = J (B (D (W u))))
    (χ ψ : ℝ → ℝ) (nest : ∀ r, ψ r * χ r = χ r) (v z : Lp H 2 μ)
    (localRead : ∀ᵐ x ∂μ, z x = ψ ‖x‖ • W (v x)) :
    ∀ᵐ x ∂μ, χ ‖x‖ • J ((L.compLp v) x) = χ ‖x‖ • J ((B.compLp (D.compLp z)) x) := by
  filter_upwards [L.coeFn_compLp v, B.coeFn_compLp (D.compLp z), D.coeFn_compLp z, localRead]
    with x hl hb hd hz
  rw [hl, hb, hd, hz, D.map_smul_of_tower, B.map_smul_of_tower, J.map_smul_of_tower,
    smul_smul, mul_comm, nest, gate]

/-- Only the surrogate undergoes a global weak-limit operation. -/
theorem physical_second_local_weak [TopologicalSpace.SeparableSpace K]
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] {E : Q →L[ℂ] H} (inj : Function.Injective E)
    (Z : Lp (graph E) 2 μ) (B : H →L[ℂ] H)
    (j : Fin 3) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0) (small : ∀ m, |step m| ≤ 1)
    (lim : Tendsto step atTop (𝓝 0)) :
    WeakTo (fun m => B.compLp ((yQuot j (step m)).compLp ((chart E inj).kinetic.compLp Z)))
      (B.compLp (((chart E inj).dy j).compLp Z)) :=
  (chart_yQuot_weakTo_full inj Z j step nz small lim).map (B.compLpL 2 μ)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
