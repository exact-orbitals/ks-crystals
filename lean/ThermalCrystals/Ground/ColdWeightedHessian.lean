import ThermalCrystals.SharedWeightedTaggedHessianProof
import ThermalCrystals.WarmLatticeWeightedHessian
import ThermalCrystals.Ground.GroundTaggedHessian

/-! # Count-weighted shell and Hessian estimates for ground ensembles -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate TaggedHessian

/-- The full tagged mass, gradient and Hessian of every finite ground mixture truncation,
weighted by the count in an independently chosen physical window. -/
def GroundWeightedTaggedHessian {Λ : Lattice} (M : NeutralMotif Λ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
    (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, Γ.weight t *
        weightedTagH2 (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (Γ.cell.ψ t) ≤ H

/-- The two-scale shell estimate for the true ground law. Shrinking the microscopic
displacement on each count shell leaves the collar field energy unweighted. -/
def GroundWeightedShellTransfer {Λ : Lattice} (M : NeutralMotif Λ) (m : ℕ) (η : NeutralSmear) : Prop :=
  ∃ k : ℕ, ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A₀ C₀ : ℝ), 0 ≤ C₀ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, Γ.weight t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (Γ.cell.ψ t) ≤
        A₀ + C₀ * ((∑ t ∈ Finset.range J, Γ.weight t *
            (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y hb).val
                (physicalCountProfile (Λ.supercell l hl) y hb).val k (Γ.cell.ψ t) +
              WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y b) (2*(k+2)+1) (Γ.cell.ψ t))) +
          (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 b)
              (fullSmearChart Γ.cell η x (toCoord (Λ.supercell l hl) y))) ∂Γ.configurationLaw).toReal)

private theorem ground_core_hessian_bound {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (hess : GroundWeightedTaggedHessian M m) {a : ℝ} (ha : 0 < a) :
    ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GroundCell M l hl) (J : ℕ) (y : Phys),
      windowHessian (Λ.supercell l hl) (Finset.range J) B.weight B.cell.ψ
        (collarWindow (Λ.supercell l hl) (a/4)) (greenProjection (Λ.supercell l hl) y) ≤ H := by
  obtain ⟨H, ev⟩ := hess a a ha ha
  refine ⟨H, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*a by positivity)] with l hev hfit hl B J y
  let S := Λ.supercell l hl
  have fit := hfit hl
  have fit0 : 2*(2*(a/4)) < greenInjectivityRadius S := by linarith
  have hc : 0 < 2*(a/4) := by positivity
  obtain ⟨_, rcol, _, _⟩ := collarWindow_props S (show 0 < a/4 by positivity) fit0
  refine le_trans ?_ (hev hl B y J)
  unfold windowHessian
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (B.weight_nonneg t)
  let core : C(Cell, ℝ) := ⟨collarWindow S (a/4), continuous_of_isSmoothCell
    (periodizedSmear_smooth S (ballCount_smooth (0:Phys) (2*(a/4)))
      ((isCompact_closedBall (0:Phys) (2*(2*(a/4)))).of_isClosed_subset (isClosed_tsupport _)
        (ballCount_support (0:Phys) hc)))⟩
  exact window_column_le_weightedTagH2 S (B.cell.ψ t) core (physicalCountProfile S y ha).val
    (greenProjection S y) rcol (fun x => (countProfile_le_window S y ha fit x).1)
    (collarWindow_le_profile S y ha fit) (measurableSet_radialCoreBall S y (2*a)) m

/-- Count monotonicity bounds the local unweighted Hessian by the weighted one on
each ground column, with a fixed translated core of positive mass. -/
theorem groundTaggedShellTransfer_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (hess : GroundWeightedTaggedHessian M m) : GroundTaggedShellTransfer M := by
  refine ⟨0, 1, one_pos, fun a ha _ => ?_⟩
  obtain ⟨H, ev⟩ := ground_core_hessian_bound hess ha
  have hc : 0 < 2*(a/4) := by positivity
  refine ⟨∫ x, ballCount (0:Phys) (2*(a/4)) x, H, 0, ballCount_pos_mass hc, le_rfl, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*a by positivity)] with l hev hfit hl B
  let S := Λ.supercell l hl
  have fit := hfit hl
  have fit0 : 2*(2*(a/4)) < greenInjectivityRadius S := by linarith
  obtain ⟨mcol, rcol, icol, _⟩ := collarWindow_props S (show 0 < a/4 by positivity) fit0
  refine ⟨collarWindow S (a/4), mcol, rcol, by rw [icol], fun J y => ?_⟩
  simpa only [zero_mul, add_zero] using hev hl B J y

/-- The weighted bound alone controls the intensive Hessian trace by integration
of the translated core. No count moment enters this implication. -/
theorem groundUniformTaggedHessian_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (hess : GroundWeightedTaggedHessian M m) : GroundUniformTaggedHessian M := by
  obtain ⟨H, ev⟩ := ground_core_hessian_bound hess (a := 4) (by norm_num)
  let mass := ∫ x, ballCount (0:Phys) 2 x
  have pos : 0 < mass := ballCount_pos_mass (by norm_num)
  apply groundUniformTaggedHessian_of_local_absorption
  refine ⟨mass, mass, H, 0, pos, pos, le_rfl, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show (0:ℝ)<4 by norm_num)] with l bound fit hl Γ
  let S := Λ.supercell l hl
  obtain ⟨mc, range, value, _⟩ := collarWindow_props S (a := 1) one_pos
    (show 2*(2*(1:ℝ)) < greenInjectivityRadius S by norm_num [S]; exact fit hl)
  refine ⟨collarWindow S 1, collarWindow S 1, mc, mc, range, range, ?_, ?_, fun J => ?_⟩
  · simpa [mass] using value.ge
  · simpa [mass] using value.le
  apply Eventually.of_forall
  intro z
  obtain ⟨y, rfl⟩ := greenProjection_surjective S z
  simpa using bound hl Γ J y

/-- The folded physical ground density has the uniform H² estimate. -/
theorem groundUniformH2_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (hess : GroundWeightedTaggedHessian M m) : GroundUniformH2 M :=
  groundUniformH2_of_tagHessian M (groundUniformTaggedHessian_of_weightedHessian hess)

end ThermalCrystals.Ground
