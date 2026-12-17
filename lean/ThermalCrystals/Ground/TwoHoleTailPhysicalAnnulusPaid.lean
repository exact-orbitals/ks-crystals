import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulus
import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusWeak
import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot

/-! Read a weighted payment at its own gate, or pass finite
first-axis payments to their projected weak limit at the wider
gate before contracting. Only the outer variable is restricted. -/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground.ColumnEngine

local notation "volX" => (volume : Measure Phys)

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n k : ℕ} {t ε E : ℝ}

/-- Read the paid vector, including its original fibre multiplier.
The section regularizer equals the shell radius. -/
theorem physical_annulus_paid {A : AngularEnergyFibre H Q n}
    (D : AngularEnergySection A k (angularExponent k ε) t)
    {v : Lp H 2 volX} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    (vec : D.u = v) (mask : D.J = J) (cut : D.χ = χ)
    (ha : 0 ≤ angularExponent k ε) (ht : 0 < t)
    (core : ∀ r : ℝ, r ≤ 2*t → χ r = 1) (paid : D.energy ≤ E) :
    (∫ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ‖J.compLp (angularTail k v) x‖^2) ≤
      4*(5:ℝ)^(angularExponent k ε) * E * t^3 * t^(2*((k:ℝ)-ε)) := by
  have flat (r : ℝ) (_ : t/2 < r) (hr : r < 2*t) : D.χ r = 1 := by
    rw [cut]
    exact core r hr.le
  have bound := physical_section_annulus D ha ht flat paid
  rw [mask, vec, show angularExponent k ε - 1/2 = (k:ℝ)-ε by unfold angularExponent; ring] at bound
  exact bound

theorem physical_annulus_root (G : AngularChartDomain F Q H n) (W : G.Mask)
    (χ : ℝ → ℝ) (u : Lp F 2 volX)
    (ha : 0 ≤ angularExponent k ε) (ht : 0 < t)
    (core : ∀ r : ℝ, r ≤ 2*t → χ r = 1)
    (paid : PhysicalRootSection G W χ u k (angularExponent k ε) t E) :
    (∫ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t},
      ‖W.value.compLp (angularTail k (G.kinetic.compLp u)) x‖^2) ≤
      4*(5:ℝ)^(angularExponent k ε) * E * t^3 * t^(2*((k:ℝ)-ε)) := by
  obtain ⟨D, vec, mask, cut, _, energy⟩ := paid
  exact physical_annulus_paid D vec mask cut ha ht core energy

/-- The sequence and its limiting kinetic target are those of the
retained read. The bound is still E on the full y fibre. -/
theorem physical_annulus_axis (G : AngularChartDomain F Q H n) (W : G.Mask)
    (χ : ℝ → ℝ) (J : H →L[ℂ] H) (contract : ∀ z, ‖J z‖ ≤ ‖W.value z‖)
    (u : ℕ → Lp F 2 volX) (v : Lp H 2 volX)
    (ha : 0 ≤ angularExponent k ε) (ht : 0 < t)
    (core : ∀ r : ℝ, r ≤ 2*t → χ r = 1)
    (paid : ∀ m, PhysicalRootSection G W χ (u m) k (angularExponent k ε) t E)
    (weak : WeakTo (fun m => W.value.compLp (angularTail k (G.kinetic.compLp (u m))))
      (W.value.compLp (angularTail k v))) :
    (∫ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ‖J.compLp (angularTail k v) x‖^2) ≤
      4*(5:ℝ)^(angularExponent k ε) * E * t^3 * t^(2*((k:ℝ)-ε)) := by
  let S := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
  have ms : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  exact (physical_annulus_gate S J W.value contract (angularTail k v)).trans
    (physical_annulus_weak ms weak (fun m => physical_annulus_root G W χ (u m) ha ht core (paid m)))

end ThermalCrystals.Ground.ColumnEngine
