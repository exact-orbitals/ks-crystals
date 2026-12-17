import ThermalCrystals.Ground.OneHoleNuclearGatePrice
import ThermalCrystals.Ground.OneHoleNuclearOriginalProbe
import ThermalCrystals.Ground.OneHoleNuclearSlotColumn
import ThermalCrystals.SharedTaggedHessianHeatKinetic

/-! # Kinetic energy of the count-gate commutator on the original row -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

/-- Finite rows of the actual replacement, with the spin included in the index. -/
def oneHoleNuclear_replacement_row {S : Lattice} {n : ℕ}
    (θ : C(Cell, ℝ)) (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S))
    (v : FermionSpace S n) (I : Finset (Fin 2 × (Fin 3 → ℤ))) : ℝ :=
  ∑ p ∈ I, ‖taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) n v‖^2

theorem oneHoleNuclear_replacement_le {S : Lattice} {n : ℕ} (hn : 1 ≤ n)
    (θ : C(Cell, ℝ)) (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)) {D : ℝ}
    (hg : ∀ s, ‖g s‖^2 ≤ D) (v : FermionSpace S n) (I : Finset (Fin 2 × (Fin 3 → ℤ))) :
    oneHoleNuclear_replacement_row θ g v I ≤
      D * ∫ q, (∑ i, θ (q i).1^2) * ‖v.val q‖^2 ∂fermionConfigMeasure S n := by
  obtain ⟨sm,h⟩ := kinetic_modes hn θ g hg v
  exact (sm.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans h

/-- The derivative of the count gate costs an ordinary local kinetic
integral and a second count moment, with no shell or band factor. -/
theorem oneHoleNuclear_gate_modes {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Lattice} {n : ℕ}, 1 ≤ n →
      ∀ (y : Phys) {r₀ : ℝ} (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀)),
      2*r₀ ≤ b → 2*b < greenInjectivityRadius S →
      ∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)), (∀ s, ‖g s‖ = 1) →
      ∀ (j : ℕ) (u : FermionSpace S n) (hu : sectorMemH2 S u.val)
        (I : Finset (Fin 2 × (Fin 3 → ℤ))),
      let W := countWindow S y b
      let χ := physicalCountProfile S y hb
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val g (shellGateKineticKet χ j u hu) I) ≤
        ENNReal.ofReal C * (
          (∫⁻ q, ENNReal.ofReal ((1 + taggedCount W q)^2 * ‖u.val q‖^2) ∂fermionConfigMeasure S n) +
          ∫⁻ q, ENNReal.ofReal (oneHoleNuclear_gradient_density W u.val q) ∂fermionConfigMeasure S n) := by
  obtain ⟨A,B,hA,hB,price⟩ := oneHoleNuclear_original_gate_price hb
  let C := max A B
  have hC := hA.trans (le_max_left A B)
  refine ⟨C,hC,?_⟩
  intro S n hn y r₀ hr₀ fit wide big g unit j u hu I W χ θ
  let v := shellGateKineticKet χ j u hu
  have hW : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  have hr := oneHoleNuclear_replacement_le hn θ.val g (D := 1)
    (fun s => by rw [unit s,one_pow]) v I
  rw [one_mul] at hr
  refine (ENNReal.ofReal_le_ofReal hr).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (tagSum_integrable θ.val v.val)
      (ae_of_all _ fun q => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)),
    ← lintegral_add_right _ (oneHoleNuclear_gradient_density_measurable hW u.val).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [price S y big hr₀ wide u hu] with q hq
  have h := hq j
  dsimp only at h
  rw [patchN_eq_taggedCount] at h
  simp only [wardFirst_eq_hardySectorGradient, ← Finset.mul_sum] at h
  have hG := oneHoleNuclear_gradient_density_nonneg W u.val q
  have hm := LocalBudget.taggedCount_nonneg W q
  rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hG,
    ← ENNReal.ofReal_mul hC, mul_add]
  refine ENNReal.ofReal_le_ofReal (h.trans (add_le_add ?_ ?_))
  · exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hm (by linarith : taggedCount W q ≤ 1 + taggedCount W q) 2)
      (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hC
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hG

end ThermalCrystals.Ground
