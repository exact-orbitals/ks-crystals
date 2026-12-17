import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSource
import ThermalCrystals.Ground.TwoHoleTailMaskedDriftGraph
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! A single normalized source at the squared test for every real exponent. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

def physicalDriftCost (ζmax Cη B : ℝ) : ℝ :=
  ζmax*(4*Cη*Real.sqrt 3) + ζmax*(12*Cη*B)

theorem physicalDriftCost_nonneg {ζmax Cη B : ℝ} (hz : 0 ≤ ζmax)
    (hc : 0 ≤ Cη) (hb : 0 ≤ B) : 0 ≤ physicalDriftCost ζmax Cη B := by
  unfold physicalDriftCost
  positivity

variable {F H V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem drift_weight_mem {a δ : ℝ} (hδ : 0 < δ) (χ : ℝ → ℝ)
    (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) :
    MemLp (fun x : Phys => angularWeight a δ ‖x‖ * χ ‖x‖) ⊤ μ := by
  have c : Continuous (fun x : Phys => angularWeight a δ ‖x‖ * χ ‖x‖) :=
    ((weight_continuous a hδ).comp continuous_norm).mul sm.continuous
  exact c.memLp_top_of_hasCompactSupport
    (cp.mul_left (f := fun x : Phys => angularWeight a δ ‖x‖)) μ

/-- The single-integral readout identifies the entire source with the
empty-word payment on just the selected root column. Absorb the radial
weight into the compact cutoff to include negative test exponents too. -/
theorem physical_paid_drift_test {ζmax Cη B : ℝ}
    {Bf : F →L⋆[ℂ] F →L[ℂ] ℂ} {J J₂ : F →L[ℂ] F} {Wk : F →L[ℂ] V}
    (paid : DriftPayment H Bf J J₂ Wk ζmax Cη B)
    (p : Lp F 2 μ) (Lc : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) {U : Set Phys}
    (single : ∀ z : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → z.1 x = 0) →
      Lc z = ∫ x : Phys, Bf (z.1 x) (p x))
    (χ : ℝ → ℝ) (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) {radius : ℝ}
    (vanish : ∀ r > radius, χ r = 0) (inside : closedBall (0:Phys) radius ⊆ U)
    (u : Lp F 2 μ) (k : ℕ) (a δ : ℝ) (hδ : 0 < δ) (t : ProductChartGraph 3 F H)
    (test : ⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * χ ‖x‖)^2 • J (J (angularTail k u x))) :
    ‖Lc t‖ ≤ physicalDriftCost ζmax Cη B *
      Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) • J (angularTail k u x)‖^2) *
      Real.sqrt (driftMass J₂ Wk χ a δ k p) := by
  let ψ := fun r => angularWeight a δ r * χ r
  have mψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ := drift_weight_mem hδ χ sm cp
  have out : ∀ r > radius, ψ r = 0 := fun r hr => by simp only [ψ, vanish r hr, mul_zero]
  have tt : ⇑t.1 =ᵐ[μ] fun x => (angularWeight 0 δ ‖x‖ * ψ ‖x‖)^2 • J (J (angularTail k u x)) := by
    simpa only [angularWeight_zero, one_mul, ψ] using test
  have readout : ∀ z : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → z.1 x = 0) →
      Lc z = ((ySources []).map (fun s => s.factor •
        (if sourceFormWord s = [] then ∫ x : Phys, Bf (z.1 x) (p x) else 0))).sum := by
    intro z hz
    simpa [ySources, sourceFormWord] using single z hz
  have h := paid [] (fun _ => p) (U := U) Lc readout k (a := 0) le_rfl hδ ψ mψ out inside u t tt
  rw [driftYc_nil] at h
  simpa only [ySources, List.map_singleton, List.sum_singleton, angularWeight_zero, one_mul,
    ψ, driftMass, physicalDriftCost] using h

end ThermalCrystals.Ground.ColumnEngine
