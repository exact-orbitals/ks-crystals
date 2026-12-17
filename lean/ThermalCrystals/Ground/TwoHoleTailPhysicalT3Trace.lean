import ThermalCrystals.Ground.TwoHoleTailAssemblyT3Bundle
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Select the trace constant before the cell. The same thirteen
kinetic slots enter the dilation and shell arguments. Only the
empty slot is compared to the actual gauged tail. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "volX" => (volume : Measure Phys)

/-- The chart data come after the constant, including the fibre,
the projected slot rows and their joint representative. -/
def PhysicalT3Trace (ζ s P γ C : ℝ) : Prop :=
  ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (R : ℝ) (Ft : Phys × Phys → K) (J : List (Fin 3) → Phys × Phys → K)
    (u d : List (Fin 3) → Lp (Lp K 2 volX) 2 volX),
    (∀ w : List (Fin 3), w.length ≤ 2 → MemLp (J w) 2 (volume : Measure (Phys × Phys))) →
    (∀ w : List (Fin 3), w.length ≤ 2 →
      ConormalGenerator.dilation.WeakDerivativeOn (ball (0:Phys) R \ {0}) (u w) (d w)) →
    (∀ t : ℝ, 0 < t → t ≤ R/2 →
      let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
      (∫⁻ x in A, ENNReal.ofReal (∑ j : T3JetSlot, ‖u (t3JetWord j) x‖^2)) +
        (∫⁻ x in A, ENNReal.ofReal (∑ j : T3JetSlot, ‖d (t3JetWord j) x‖^2)) ≤
        ENNReal.ofReal (P*t^3*t^(2*γ))) →
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R), ∀ w : List (Fin 3),
      (fun y => u w x y) =ᵐ[(volume : Measure Phys).restrict (ball 0 s)]
        (fun y => J w (x,y))) →
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      IsHilbertSobolevJetOn (ball (0:Phys) s) 2 (fun w y => J w (x,y))) →
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        u [] x y = Real.exp (ζ * ‖y‖) • Ft (x,y)) →
    TailPlateauT3 Ft R s γ C

private theorem slot_length (j : T3JetSlot) : (t3JetWord j).length ≤ 2 := by
  rcases j with ⟨⟩ | i | ⟨i,j⟩ <;> simp [t3JetWord]

private theorem slot_fibre_separable (K : Type) [NormedAddCommGroup K]
    [TopologicalSpace.SeparableSpace K] :
    TopologicalSpace.SeparableSpace (PiLp 2 (fun _ : T3JetSlot => Lp K 2 volX)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  letI : SecondCountableTopology (Lp K 2 volX) := Lp.SecondCountableTopology
  letI : SecondCountableTopology (PiLp 2 (fun _ : T3JetSlot => Lp K 2 volX)) := by
    infer_instance
  infer_instance

theorem physical_t3_trace (ζ s P γ : ℝ) (hs : 0 < s) (hP : 0 ≤ P) (hγ : 0 ≤ γ) :
    ∃ C ≥ (0:ℝ), PhysicalT3Trace ζ s P γ C := by
  obtain ⟨C, pos, ungauge⟩ := T3_ungauge_of_joint_memLp ζ s P γ hs hP hγ
  refine ⟨C, pos, ?_⟩
  intro K _ _ _ _ _ _ R Ft J u d mem rows shell read jet value
  let cap := fun t : ℝ => ENNReal.ofReal (P*t^3*t^(2*γ))
  obtain ⟨U, D, row, mass, bound⟩ :=
    T3_bundle_of_projected_slots R s J (fun j => u (t3JetWord j)) (fun j => d (t3JetWord j))
      cap (fun j => rows _ (slot_length j)) shell
      (read.mono fun _ h j => h (t3JetWord j))
  letI : TopologicalSpace.SeparableSpace (PiLp 2 (fun _ : T3JetSlot => Lp K 2 volX)) :=
    slot_fibre_separable K
  refine ungauge R Ft J U D mem row mass ?_
  filter_upwards [read, jet, value, bound] with x h hj hv hb
  refine ⟨?_, hj, hb⟩
  filter_upwards [h [], hv] with y hy hval
  exact hy.symm.trans hval

end ThermalCrystals.Ground.ColumnEngine
