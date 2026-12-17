import ThermalCrystals.Ground.TwoHoleTailAssemblyProjected
import ThermalCrystals.Ground.TwoHoleTailAssemblyExport
import ThermalCrystals.Ground.TwoHoleTailPhysicalJetClosed
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! Read a projected kinetic limit from the infima paid on its quotient
sequence. The generic evaluation takes place in the fine carrier. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Q B : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B]
    (E : Q →L[ℂ] Lp B 2 μ) (inj : Function.Injective E)

abbrev physicalProjectedFibre : AngularEnergyFibre (Lp B 2 μ) Q 3 := (chart E inj).fibre

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- The fixed output gate has a section at the projected limit. The unit
slack selects near minimizers for the actual gate at each step. -/
theorem physical_projected_infima {k : ℕ} {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (J : Lp B 2 μ →L[ℂ] Lp B 2 μ) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (unit : ∀ r, |χ r| ≤ 1)
    {s : ℕ → Lp (Lp B 2 μ) 2 μ} (u₂ : Lp (Lp B 2 μ) 2 μ) (lim : WeakTo s u₂)
    {form : ℕ → Phys → Q} {K : ℝ}
    (paid : ∀ m, (secEnergySet (physicalProjectedFibre E inj) k a δ (s m) J χ (form m)).Nonempty ∧
      secEnergy (physicalProjectedFibre E inj) k a δ (s m) J χ (form m) ≤ K) :
    ∃ d : AngularEnergySection (physicalProjectedFibre E inj) k a δ,
      d.u = u₂ ∧ d.J = J ∧ d.χ = χ ∧ d.energy ≤ 5 * (K + 1) := by
  letI : TopologicalSpace.SeparableSpace Q := separable_of_embedding E inj
  have pick : ∀ m, ∃ d : AngularEnergySection (physicalProjectedFibre E inj) k a δ,
      d.u = s m ∧ d.J = J ∧ d.χ = χ ∧ d.energy ≤ K + 1 := by
    intro m
    obtain ⟨d, hu, hJ, hc, -, he⟩ := exists_section_le_of_secEnergy (paid m).1 (paid m).2
    exact ⟨d, hu, hJ, hc, he⟩
  choose D hu hJ hc he using pick
  let target := localizedTail k u₂ J (fun r => angularWeight a δ r * χ r)
  obtain ⟨d, u, g, c, e, _⟩ := projected_second_y_of_paid_sections (physicalProjectedFibre E inj) (chart_jetClosed E inj)
    ha hδ J χ hχ unit u₂ lim D hu hJ hc he target (Filter.EventuallyEq.rfl)
    (physicalProjectedFibre E inj).embed (ContinuousLinearMap.id ℂ Q) (fun _ => rfl)
  exact ⟨d, u, g, c, e⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
