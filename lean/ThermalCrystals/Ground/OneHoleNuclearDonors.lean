import ThermalCrystals.Ground.OneHoleNuclearGrouped
import ThermalCrystals.SharedTaggedHessianAnchors

/-! # A single physical donor bank on the unshifted nuclear shell -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

/-- The kinetic price includes the tag cap. The support radius is exact.
The same family works for both output probe spins. -/
theorem oneHoleNuclear_donors {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ P D : ℝ, 0 ≤ P ∧ 0 ≤ D ∧ ∀ (S : Lattice) (y : Phys),
      2*r₀ < greenInjectivityRadius S → ∀ j : ℕ,
      let J : ℕ := 8 * 2^j
      ∃ (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)) (U : Fin J → Set Cell)
        (hg : ∀ t, sectorMemH2 S (oneElectron S (g t))),
        (∀ t, ‖g t‖ = 1) ∧ (∀ t, MeasurableSet (U t)) ∧
        (∀ t, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ U t → g t x = 0) ∧
        (∀ t, U t ⊆ radialCoreBall S y (2*r₀)) ∧
        Pairwise (fun i t => Disjoint (U i) (U t)) ∧
        (∀ᵐ t ∂spaceSpinMeasure S, (J : ℝ)⁻¹ * ∑ k, ‖g k t‖^2 ≤ P) ∧
        (∀ t, ‖probeKinOp S (g t) (hg t)‖^2 * weightedShellCap j ≤ D * weightedShellCap j^3) := by
  obtain ⟨C,hC,pack⟩ := physical_anchor_family
  let h := r₀/2
  have hh : 0 < h := by unfold h; positivity
  have e : 4*h = 2*r₀ := by unfold h; ring
  refine ⟨C*h⁻¹^3,4*(C*h⁻¹^4),by positivity,by positivity,?_⟩
  intro S y fit j J
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨g,U,data,dis,dens⟩ := pack S 0 y J hJ h hh (by rwa [e])
  choose hg bound using fun t => (data t).2.2.2.2.2
  refine ⟨g,U,hg,fun t => (data t).1,fun t => (data t).2.2.1,
    fun t => (data t).2.2.2.2.1,?_,dis,dens,?_⟩
  · intro t
    rw [← e]
    exact (data t).2.2.2.1
  · intro t
    exact (mul_le_mul_of_nonneg_right (bound t) (zero_le_one.trans
      (weightedShellCap_one_le j))).trans (oneHoleNuclear_donor_cubic (by positivity) j)

theorem oneHoleNuclear_donor_rows {S : Lattice} {n : ℕ} (hn : 1 ≤ n) (y : Phys)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀)) (hb : 0 < b)
    (wide : 2*r₀ ≤ b) (big : 2*b < greenInjectivityRadius S)
    (j : ℕ) (z : ColumnSpace S n) (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n)
    (I : Finset (Fin 2 × (Fin 3 → ℤ))) (g : Lp ℂ 2 (spaceSpinMeasure S))
    {B D : ℝ} (hz : ‖z‖^2 ≤ B) (hD : 0 ≤ D)
    (hg : ‖g‖^2 * weightedShellCap j ≤ D * weightedShellCap j^3) :
    let θ := (oneHoleNuclear_original_profile S hr₀ y fit).val
    let χ := (physicalCountProfile S y hb).val
    oneHoleNuclear_rows (fun r σ => ENNReal.ofReal (oneHoleNuclear_replacement_row θ
      (fun _ => g) (physicalShell S n χ j ⟨columnSlice z r σ,hf r σ⟩) I)) ≤
      ENNReal.ofReal (D * B) * ENNReal.ofReal (weightedShellCap j^3) := by
  intro θ χ
  have hB := (sq_nonneg _).trans hz
  have hk := zero_le_one.trans (weightedShellCap_one_le j)
  refine (oneHoleNuclear_bank_rows hn y hr₀ fit hb wide big (fun _ => g)
    (D := ‖g‖^2) (fun _ => le_rfl) j z hf I).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hD hB)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul hg hz (sq_nonneg _)
    (mul_nonneg hD (pow_nonneg hk _))).trans_eq (by ring))

theorem oneHoleNuclear_unit_cubic {S : Lattice} {g : Lp ℂ 2 (spaceSpinMeasure S)}
    (unit : ‖g‖ = 1) (j : ℕ) :
    ‖g‖^2 * weightedShellCap j ≤ 1 * weightedShellCap j^3 := by
  rw [unit,one_pow,one_mul,one_mul]
  simpa only [pow_one] using (pow_le_pow_right₀ (weightedShellCap_one_le j)
    (by decide : 1 ≤ (3:ℕ)))

end ThermalCrystals.Ground
