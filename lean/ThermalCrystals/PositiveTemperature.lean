import ThermalCrystals.WarmLatticeClosure
import ThermalCrystals.WarmLatticeEndpoint
import ThermalCrystals.ContinuumTargetWarmInverse
import ThermalCrystals.BoundaryPeriodicGreen
import ThermalCrystals.SharedWardPairLocalBridge
import ThermalCrystals.SharedWeightedTaggedHessianProof
import ThermalCrystals.WeightedShellCanonicalTransfer
import ThermalCrystals.PhysicalWeakCompactness
import ThermalCrystals.SharedCountCalibratedKinetic
import ThermalCrystals.SharedCountCalibratedCoulomb
import ThermalCrystals.SharedCountCalibratedChartBuild

/-!
# Positive temperature: the assembly

The positive-temperature theorems of the lattice, composed from proved pieces. Nothing here
proves a new estimate; each step names the theorem that supplies it.

1. **Count moment.** `gibbs_count_exp_moment_of_kin_coul_and_chart`
   (`SharedCountCalibratedForm`) gives `GibbsCountExpMoment Λ M β` from the three statements
   about the calibrated trial: the kinetic readout `calibrated_ket_kinetic`, the
   Coulomb readout `calibrated_ket_coulomb` and the entropy chart
   `calibratedEntropyChart`.
2. **Weighted tagged Hessian.** `gibbsWeightedTaggedHessian_of_moment_transfer`
   (`SharedWeightedTaggedHessianProof`) gives `GibbsWeightedTaggedHessian Λ M β m` from the
   count moment and the physical shell transfer `weightedShellTransfer_physical`.
3. **Uniform Ward passage.** `gibbsWardPassage_of_moment_weightedHessian`
   (`SharedWardPairLocalBridge`) gives `GibbsWardPassage Λ M β` from 1 and 2 at `m = 1`.
4. **Gibbs limits exist.** `exists_gibbsLimit` (`PhysicalWeakCompactness`).
5. **Endpoint.** For every finite Gibbs limit `ν` and every admissible Green representative,
   3 supplies an actual `WardLimit`, and `warm_endpoint_of_signed_limit` with the direct
   inverse `direct_h2_residual_inverse` gives the common potential, both cubic residuals,
   the weak cubic bound and the strong-`L³` exclusion.
6. **Boundary statements.** `CrystalBoundaryWithResidual` and `CrystalBoundary`, from 3 and
   the direct inverse through `crystal_boundary_with_residual_of_ward_inverse`.

No theorem below has a hypothesis beyond the lattice, the motif, `0 < β` and, for the
endpoint, the Gibbs limit and the Green representative that its statement quantifies over.
The lemmas named `_of_moment`, `_of_wardPassage` and `_of_withResidual` are the single
composition steps; the others have no such hypothesis.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-! ### The count moment, the weighted Hessian and the Ward passage -/

/-- **The uniform exponential local count moment**, from the kinetic readout, the
Coulomb readout and the entropy chart of the calibrated trial. -/
theorem gibbs_count_exp_moment {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    GibbsCountExpMoment Λ M β := by
  obtain ⟨W, -, d, main⟩ := gibbs_count_exp_moment_of_kin_coul_and_chart Λ
  exact main M β hβ (calibratedCoulombConst d) (InsideChart.calibratedZ W β)
    (calibrated_ket_kinetic d M β) (calibrated_ket_coulomb d M β) (calibratedEntropyChart d M β)

/-- **The weighted tagged Hessian (B) for every count exponent**, from the count moment and
the physical weighted shell transfer. -/
theorem gibbsWeightedTaggedHessian_of_moment {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (moment : GibbsCountExpMoment Λ M β) (m : ℕ) :
    GibbsWeightedTaggedHessian Λ M β m :=
  gibbsWeightedTaggedHessian_of_moment_transfer hβ moment
    fun η _ hη => weightedShellTransfer_physical Λ M hβ m η hη

/-- **The uniform Gibbs–Ward passage from the count moment alone.** The weighted Hessian
at `m = 1` supplies the shell transfer and the short-force majorant. -/
theorem gibbsWardPassage_of_moment {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (moment : GibbsCountExpMoment Λ M β) : GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_moment_weightedHessian hβ le_rfl moment
    (gibbsWeightedTaggedHessian_of_moment hβ moment 1)

/-- **The uniform Gibbs–Ward passage** for every motif and positive inverse temperature. -/
theorem gibbs_ward_passage {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_moment hβ (gibbs_count_exp_moment M hβ)

/-! ### The endpoint of every Gibbs limit -/

/-- **The warm endpoint of a Gibbs limit, from the Ward passage.** For every finite Gibbs
limit and every admissible Green representative the passage supplies an actual `WardLimit`,
and the direct `H²` inverse gives the conclusion of `warm_endpoint_of_signed_limit` for it. -/
theorem warm_endpoint_of_wardPassage {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (hβ : 0 < β)
    (ward : GibbsWardPassage Λ M β) (ν : Measure Cell) [IsFiniteMeasure ν]
    (hν : IsGibbsLimit M β ν) {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) (hG₂ : MemLp G 2 μcell) :
    ∃ (W : WardLimit Λ ν M.q (nuclear Λ M G)) (v : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (W.d x)) ∧
      (∫ x, W.d x ∂cellMeasure Λ) = M.q ∧ (∃ m > (0:ℝ), ∀ x, m ≤ W.d x) ∧
      InW2p Λ 2 W.d ∧ IsLaplacian Λ W.d W.g ∧ MemLp v 2 μcell ∧ Kato Λ v ∧
      (∀ φ, FormDom v φ ↔ MemH1 φ) ∧ Nonempty (BlochFDRep Λ β 0 v W.d) ∧
      MemLp (fun x => v x - W.g x/(4*W.d x)) 3 μcell ∧
      MemLp (fun x => v x + nuclear Λ M G x) 3 (cellMeasure Λ) ∧ WeakCellL3 Λ v ∧
      ∀ w μ, MemLp w 3 (cellMeasure Λ) → ¬ Nonempty (BlochFDRep Λ β μ w W.d) := by
  obtain ⟨W⟩ := ward ν hν G hG hG₂
  exact ⟨W, warm_endpoint_of_signed_limit hβ hG W (direct_h2_residual_inverse Λ hβ)⟩

/-- **The warm endpoint of every finite Gibbs limit**, for every admissible Green
representative: an actual `WardLimit` and the conclusion of `warm_endpoint_of_signed_limit`
for it, with no hypothesis beyond `0 < β`, the Gibbs limit and the Green representative. -/
theorem warm_endpoint_of_gibbsLimit {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (ν : Measure Cell) [IsFiniteMeasure ν]
    (hν : IsGibbsLimit M β ν) {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) (hG₂ : MemLp G 2 μcell) :
    ∃ (W : WardLimit Λ ν M.q (nuclear Λ M G)) (v : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (W.d x)) ∧
      (∫ x, W.d x ∂cellMeasure Λ) = M.q ∧ (∃ m > (0:ℝ), ∀ x, m ≤ W.d x) ∧
      InW2p Λ 2 W.d ∧ IsLaplacian Λ W.d W.g ∧ MemLp v 2 μcell ∧ Kato Λ v ∧
      (∀ φ, FormDom v φ ↔ MemH1 φ) ∧ Nonempty (BlochFDRep Λ β 0 v W.d) ∧
      MemLp (fun x => v x - W.g x/(4*W.d x)) 3 μcell ∧
      MemLp (fun x => v x + nuclear Λ M G x) 3 (cellMeasure Λ) ∧ WeakCellL3 Λ v ∧
      ∀ w μ, MemLp w 3 (cellMeasure Λ) → ¬ Nonempty (BlochFDRep Λ β μ w W.d) :=
  warm_endpoint_of_wardPassage hβ (gibbs_ward_passage M hβ) ν hν hG hG₂

/-- `CrystalBoundary` is the part of `CrystalBoundaryWithResidual` without the Laplacian and
the cubic residual. -/
theorem crystalBoundary_of_withResidual (h : CrystalBoundaryWithResidual) : CrystalBoundary := by
  intro Λ M β hβ ν _ hν
  obtain ⟨d, g, v, floor, rep, mass, -, -, weak, bloch, -, excl⟩ := h Λ M β hβ ν hν
  exact ⟨d, floor, rep, mass, ⟨v, weak, bloch⟩, excl⟩

/-! ### Representation and boundary statements -/

/-- **Representation at positive temperature**, at one lattice, motif and positive inverse
temperature. A finite Gibbs limit exists; the uniform Ward passage holds; and every finite Gibbs limit has the warm
endpoint for every admissible Green representative. -/
theorem positive_temperature_representation {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    (∃ (ν : Measure Cell) (_ : IsFiniteMeasure ν), IsGibbsLimit M β ν) ∧
    GibbsWardPassage Λ M β ∧
    ∀ (ν : Measure Cell) [IsFiniteMeasure ν], IsGibbsLimit M β ν →
      ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
        ∃ (W : WardLimit Λ ν M.q (nuclear Λ M G)) (v : Cell → ℝ),
          ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (W.d x)) ∧
          (∫ x, W.d x ∂cellMeasure Λ) = M.q ∧ (∃ m > (0:ℝ), ∀ x, m ≤ W.d x) ∧
          InW2p Λ 2 W.d ∧ IsLaplacian Λ W.d W.g ∧ MemLp v 2 μcell ∧ Kato Λ v ∧
          (∀ φ, FormDom v φ ↔ MemH1 φ) ∧ Nonempty (BlochFDRep Λ β 0 v W.d) ∧
          MemLp (fun x => v x - W.g x/(4*W.d x)) 3 μcell ∧
          MemLp (fun x => v x + nuclear Λ M G x) 3 (cellMeasure Λ) ∧ WeakCellL3 Λ v ∧
          ∀ w μ, MemLp w 3 (cellMeasure Λ) → ¬ Nonempty (BlochFDRep Λ β μ w W.d) :=
  ⟨exists_gibbsLimit M hβ, gibbs_ward_passage M hβ,
    fun ν _ hν _ hG hG₂ => warm_endpoint_of_gibbsLimit M hβ ν hν hG hG₂⟩

/-- **`CrystalBoundaryWithResidual`**: for every lattice, motif, positive inverse temperature
and finite Gibbs limit, the statement of `CrystalBoundary` together with the density Laplacian
and the cubic residual. -/
theorem positive_temperature_weakL3_boundary_with_residual : CrystalBoundaryWithResidual :=
  crystal_boundary_with_residual_of_ward_inverse
    (fun _ M _ hβ => gibbs_ward_passage M hβ)
    (fun Λ _ hβ => direct_h2_residual_inverse Λ hβ)

/-- **`CrystalBoundary`**: for every lattice, motif, positive inverse temperature and finite
Gibbs limit, the limit has a density bounded below that a weak-`L³` potential represents and
no `L³` potential represents. -/
theorem positive_temperature_weakL3_boundary : CrystalBoundary :=
  crystalBoundary_of_withResidual positive_temperature_weakL3_boundary_with_residual

end ThermalCrystals.PhysicalBoundary
