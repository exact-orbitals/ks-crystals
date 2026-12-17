import ThermalCrystals.WeakQuotientEquation
import ThermalCrystals.QuotientLocalDerivative
import ThermalCrystals.QuotientRegularityScale

/-! The physical equation on interior balls for each orbital of the same
finite-grid Fermi–Dirac representation. Orbital bounds used for the initial
tests may depend on the mesh and band. The radius has explicit gap dependence. -/
open MeasureTheory Set Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

/-- The exact physical phase used in the weak equation is the one in the
uniform Brillouin-zone Lipschitz estimate. -/
theorem gaugePhase_eq_phaseAngle (L : Lattice) (κ : Fin 3 → ℝ) (x : Phys) :
    gaugePhase (L.momentum κ 0) x =
      Complex.exp (Complex.I * (QuotientRegularity.phaseAngle L κ x : ℂ)) := by
  rw [QuotientRegularity.phaseAngle_eq_momentum]
  unfold gaugePhase
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

theorem grid_quotient_local_solution {L : Lattice} {v ρ g : Cell → ℝ} {G : ℕ}
    {β μ M m ε₀ : ℝ} (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    (hρ : ∀ᵐ θ ∂μcell, ρ θ ≤ M) (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ g θ) (j : Fin 3 → Fin G) (n : ℕ) (c : Phys) :
    let κ := gridPoint G j
    let k := L.momentum κ 0
    let d := (R.E κ).ε n - ε₀
    let B := Metric.ball c (2 * QuotientRegularity.energyRadius L d)
    let χ := fun θ => (R.E κ).φ n θ / (g θ : ℂ)
    let U := fun x => gaugePhase k x * L.lift χ x
    let w := L.lift (fun θ => (g θ : ℂ)^2)
    ∃ hχ : MemH1 χ,
      let D := fun i x => gaugePhase k x * L.lift (covGrad L κ hχ i) x
      MemLp U 2 (volume.restrict B) ∧
      (∀ i, MemLp (D i) 2 (volume.restrict B)) ∧
      ∀ (φ : Phys → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∀ i, (∫ x, conj (D i x) * φ x) = -(∫ x, conj (U x) * physicalPartial φ i x)) ∧
        (∑ i, ∫ x, w x * (conj (D i x) * physicalPartial φ i x)) =
          (2 * (d : ℂ)) * ∫ x, w x * (conj (U x) * φ x) := by
  let κ := gridPoint G j
  let d := (R.E κ).ε n - ε₀
  let a := fun i => toCoord L c i - 1/2
  have hwin : Metric.ball c (2 * QuotientRegularity.energyRadius L d) ⊆ chartWindow L a := by
    intro x hx i
    exact (Ioo_subset_Ioc_self (QuotientRegularity.double_ball_subset_chart L c
      (QuotientRegularity.energyRadius_bounds L d).2.1 hx i))
  have hmon := Measure.restrict_mono_set (μ := (volume : Measure Phys)) hwin
  obtain ⟨hχ, heq⟩ := weak_quotient_equation hg ((R.E κ).eigen n) hgB
    (grid_orbital_memLp_top R hG hρ j n) hm hfloor
  refine ⟨hχ, (gauged_lift_memLp hχ.1 L κ a).mono_measure hmon, fun i =>
    (gauged_lift_memLp (Lp.memLp (covGrad L κ hχ i)) L κ a).mono_measure hmon, ?_⟩
  intro φ hφ hc hs
  exact ⟨fun i => gauged_lift_weakDerivative L κ a hχ i hφ hc (hs.trans hwin),
    localGauge_weakEquation L κ a _ hχ _ heq hφ hc (hs.trans hwin)⟩

end ThermalCrystals.Quotient
