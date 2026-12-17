import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut
import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot

/-! The first derivative is read at the output gate. The cut
quotients need agree with the globally weak sequence only after
that gate. The form and its cost then stay unchanged at each step. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain
open private section_change_input from ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

/-- At a single step transfer the attained energy, with no selection slack. -/
private theorem output_step (G : AngularChartDomain F Q H 3) (J : G.Mask)
    (χ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (U : Lp F 2 μ) (S : F →L[ℂ] F) (T P : H →L[ℂ] H) (t : ℝ)
    (image : ∀ f, G.kinetic (S f) = T (G.kinetic f))
    (gate : ∀ v, J.value (physicalCutOp T t v) = J.value (P v))
    {k : ℕ} {a δ E₁ : ℝ}
    (paid : PhysicalRootSection G J χ (t⁻¹ • (S.compLp U - U)) k a δ E₁) :
    ∃ d : AngularEnergySection G.fibre k a δ, d.u = P.compLp (G.kinetic.compLp U) ∧
      d.J = J.value ∧ d.χ = χ ∧ d.energy ≤ E₁ := by
  obtain ⟨D, hu, hj, hc, _, he⟩ := paid
  let v := G.kinetic.compLp U
  have same : D.bare =ᵐ[μ] localizedTail k (P.compLp v) D.J D.χ := by
    unfold AngularEnergySection.bare
    rw [hu, hj, hc, physical_kinetic_cut_read G.kinetic S T image U t]
    apply physical_localized_tail_agree k J.value χ meas unit
    filter_upwards [(physicalCutOp T t).coeFn_compLp v, P.coeFn_compLp v] with x h₁ h₂
    change χ ‖x‖ • J.value (((physicalCutOp T t).compLp v) x) = χ ‖x‖ • J.value ((P.compLp v) x)
    rw [h₁, h₂, gate]
  obtain ⟨d, value, mask, cutoff, _, cost⟩ := section_change_input D (P.compLp v) same
  exact ⟨d, value, mask.trans hj, cutoff.trans hc, cost.trans_le he⟩

/-- The weak limit is that of the plain quotient on the original
word. No global graph lift of this derivative is required. -/
theorem physical_output_axis_limit [TopologicalSpace.SeparableSpace Q]
    [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (G : AngularChartDomain F Q H 3) (closed : G.fibre.JetClosed) (J : G.Mask)
    (χ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (U : Lp F 2 μ) (i : Fin 3) (step : ℕ → ℝ)
    (S : ℕ → F →L[ℂ] F) (T : ℕ → H →L[ℂ] H)
    (image : ∀ m f, G.kinetic (S m f) = T m (G.kinetic f))
    (gate : ∀ m v, J.value (physicalCutOp (T m) (step m) v) = J.value (yQuot i (step m) v))
    (weak : WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp U))
      ((G.dy i).compLp U))
    {k : ℕ} {a δ E₁ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ)
    (paid : ∀ m, PhysicalRootSection G J χ
      ((step m)⁻¹ • ((S m).compLp U - U)) k a δ E₁) :
    ∃ d : AngularEnergySection G.fibre k a δ, d.u = (G.dy i).compLp U ∧
      d.J = J.value ∧ d.χ = χ ∧ d.energy ≤ 5 * E₁ := by
  have takeStep := fun m => output_step (ipF := ipF) G J χ meas unit U (S m) (T m)
    (yQuot i (step m)) (step m) (image m) (gate m) (paid m)
  choose D hu hj hc he using takeStep
  exact section_of_weak_columns_closed G.fibre closed ha hd J.value χ meas unit weak D hu hj hc he

end ThermalCrystals.Ground.ColumnEngine
