import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.WeightedShellHessianLocalization
import ThermalCrystals.WeightedShellLowModes

/-! # Fourier localization of the weighted ground Hessian

The selected finite collection of ground columns and their weights are the same
in the Hessian readout, the low Fourier cost and the local count moment. -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-- Localize the ground Hessian trace in the squared physical Fourier removals
of the shell cubes. The count radius and the tagged support radius are independent. -/
theorem weighted_ground_hessian_fourier_readout (Λ : Lattice) {a r R h₀ b : ℝ} (ha : 0 < a)
    (aR : 2*a ≤ R) (hh₀ : 0 < h₀) (hb : 0 < b) (cover : 3*(R+5*h₀) < b)
    (rb : 2*r ≤ b) (m : ℕ) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) (M : NeutralMotif Λ)
      (Γ : GroundCell M l hl) (T : Finset ℕ),
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let χ := physicalCountProfile S y hb
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      let v j t := physicalShell S N χ.val j (Γ.cell.fermionKet t)
      (∑ t ∈ T, Γ.weight t * weightedTagHess S (physicalCountProfile S y ha).val
        (countWindow S y r) m (Γ.cell.ψ t)) ≤
        12 * ∑ t ∈ T, Γ.weight t * ∑ j ∈ Finset.range (2*N+2), (weightedShellCap j)^m *
          ∑ c ∈ labels R (h j), ∑' e : Fin 2 × (Fin 3 → ℤ), S.kin 0 e.2 ^ 2 *
            annihilatorSquare S (cutoffPlaneWave S (θ j c) e.1 e.2) (v j t).val := by
  filter_upwards [weighted_hessian_fourier_readout Λ ha aR hh₀ hb cover rb m] with l read
  intro hl y M Γ T S N χ h θ v
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm 12]
  exact mul_le_mul_of_nonneg_left
    (read hl y (particles_pos M hl) (Γ.cell.fermionKet t) (Γ.cell.graph t)) (Γ.weight_nonneg t)

/-- The spin-resolved low Fourier cost of the same shell kets is paid by
the original count moment at order `m+3`, for any finite set of ground levels. -/
theorem weighted_ground_low_modes {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (y : Phys) {R h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (m : ℕ) (F T : Finset ℕ) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let χ := physicalCountProfile S y ha
    let h j := weightedShellSpacing h₀ (weightedShellCap j) m
    let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
    (∑ t ∈ T, Γ.weight t * ∑ j ∈ F, (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
      shellLowFourierWork S (θ j c) (weightedShellCap j) (physicalShell S N χ.val j (Γ.cell.fermionKet t))) ≤
      (125*(5*8^(m+2))) * ∑ t ∈ T, Γ.weight t * WardPilot.moment S (countWindow S y a) (m+3) (Γ.cell.ψ t) := by
  intro S N χ h θ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm (125*(5*8^(m+2)))]
  exact mul_le_mul_of_nonneg_left
    (weighted_shell_low_modes S y hh₀ ha cover fit (particles_pos M hl) m F (Γ.cell.fermionKet t))
    (Γ.weight_nonneg t)

end ThermalCrystals.Ground
