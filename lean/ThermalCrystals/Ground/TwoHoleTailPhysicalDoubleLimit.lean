import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondPaid
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut

/-! Keep the second shift fixed and close the first variable at the
output gate. The finite hypotheses concern actual double quotients of
the original column. The conclusion concerns the kinetic successor
of the cut shift of the first derivative. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Kinetic readout of the family in physical_double_quotient_row.
The second shift acts last, including at nonempty words. -/
theorem physical_double_kinetic {F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N)
    (S T : F →L[ℂ] F) (L M : H →L[ℂ] H)
    (hS : ∀ w, E (S w) = L (E w)) (hT : ∀ w, E (T w) = M (E w))
    (s t : ℝ) (word : List ConormalGenerator) :
    E.compLp (((C.quotient s⁻¹ S L hS).quotient t⁻¹ T M hT).column word) =
      (physicalCutOp M t).compLp ((physicalCutOp L s).compLp (E.compLp (C.column word))) := by
  rw [ConormalChartColumns.quotient_column, physical_kinetic_cut_read E T M hT,
    ConormalChartColumns.quotient_column, physical_kinetic_cut_read E S L hS]

namespace TransverseDomain

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H₀" => Lp K 2 μ

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace K]

/-- The outer operator L is fixed during this limit. Its norm does
not enter the section bound. The inner operator A m is a cut quotient,
and the weak convergence is used only on the plain first quotient. -/
theorem physical_double_limit {E : Q →L[ℂ] H₀} (inj : Function.Injective E)
    (U : Lp (graph E) 2 μ) (i : Fin 3) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (small : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0))
    (J W B D L : H₀ →L[ℂ] H₀) (A : ℕ → H₀ →L[ℂ] H₀)
    (first : ∀ m u, W (A m u) = W (yQuot i (step m) u))
    (second : ∀ u, J (L u) = J (B (D (W u))))
    (χ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    {k : ℕ} {a δ C : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) {form : ℕ → Phys → Q}
    (paid : ∀ m,
      let u := L.compLp ((A m).compLp ((chart E inj).kinetic.compLp U))
      (secEnergySet (physicalProjectedFibre E inj) k a δ u J χ (form m)).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ u J χ (form m) ≤ C) :
    let v := L.compLp (((chart E inj).dy i).compLp U)
    ∃ f : Phys → Q, (secEnergySet (physicalProjectedFibre E inj) k a δ v J χ f).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ v J χ f ≤ 5 * (C + 1) := by
  intro v
  letI : TopologicalSpace.SeparableSpace Q := separable_of_embedding E inj
  let u := (chart E inj).kinetic.compLp U
  let s := fun m => L.compLp ((yQuot i (step m)).compLp u)
  have weak : WeakTo s v := (chart_yQuot_weakTo_full inj U i step nz small lim).map (L.compLpL 2 μ)
  have pay (m : ℕ) :
      (secEnergySet (physicalProjectedFibre E inj) k a δ (s m) J χ (form m)).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ (s m) J χ (form m) ≤ C := by
    refine physical_transport_paid meas unit ?_ (paid m)
    change ∀ᵐ x ∂μ, χ ‖x‖ • J ((L.compLp ((A m).compLp u)) x) =
      χ ‖x‖ • J ((L.compLp ((yQuot i (step m)).compLp u)) x)
    filter_upwards [L.coeFn_compLp ((A m).compLp u), L.coeFn_compLp ((yQuot i (step m)).compLp u),
      (A m).coeFn_compLp u, (yQuot i (step m)).coeFn_compLp u] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, second, first, second]
  obtain ⟨d, hu, hj, hc, he⟩ :=
    physical_projected_infima E inj ha hδ J χ meas unit v weak pay
  exact ⟨d.formRep, ⟨d.energy, d, hu, hj, hc, .rfl, rfl⟩,
    (secEnergy_le d hu hj hc (Filter.EventuallyEq.rfl)).trans he⟩

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
