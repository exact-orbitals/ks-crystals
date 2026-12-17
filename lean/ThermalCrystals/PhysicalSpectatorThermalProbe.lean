import ThermalCrystals.PhysicalSpectatorProbe
import ThermalCrystals.PhysicalSpectatorColumns

/-! # The actual linear map from physical probes to canonical energy columns

Input and output matrix entries use the selected canonical eigenstates and the
square-root Gibbs weight of their input. For an arbitrary space-spin probe the
output is projected to the specified trace. A probe in the same spin channel
as its donor preserves the trace when the spectator damping preserves spin.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-- Evaluate the concrete neutral replacement at an input state in any fixed
particle sector (the vacuum has no donor). -/
def allProbeColumn (S : Lattice) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) :
    {N : ℕ} → FermionSpace S N → (Mode S →L[ℂ] FermionSpace S N)
  | 0, _ => 0
  | n+1, ψ => probeColumn S n u hu (J n) ψ

theorem allProbeColumn_le (S : Lattice) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1)
    {N : ℕ} (ψ : FermionSpace S N) (f : Mode S) :
    ‖allProbeColumn S u hu J ψ f‖ ≤ ‖f‖ * ‖ψ‖ := by
  cases N with
  | zero => simp [allProbeColumn]; positivity
  | succ n =>
    change ‖probeTransfer S n u hu (J n) f ψ‖ ≤ _
    apply ((probeTransfer S n u hu (J n) f).le_opNorm ψ).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg ψ)
    exact (probeTransfer_norm_le u hu (J n) f).trans
      ((mul_le_mul_of_nonneg_right (hJ n) (norm_nonneg f)).trans_eq (one_mul _))

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
private abbrev Mode (site : Lattice) := Lp ℂ 2 (spaceSpinMeasure site)

private def eigenFermion (B : GibbsCell M β l hl) (j : ℕ) : FermionSpace S N := by
  refine ⟨B.ψ j,?_⟩
  have h := B.member j
  cases eq : B.trace with
  | full => simpa [eq,SpinTrace.space] using h
  | fixed k => exact ((mem_spinSector ..).mp (by simpa [eq,SpinTrace.space] using h)).1

private def taggedColumn (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (j : ℕ) : Mode S →L[ℂ] SpaceSpinL2 S N :=
  (FermionSpace S N).subtypeL.comp (allProbeColumn S u hu J (eigenFermion B j))

private theorem taggedColumn_cost (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : Mode S) :
    let cost := fun j => canonicalGibbs B.levels j * ‖taggedColumn B u hu J j f‖^2
    Summable cost ∧ ∑' j, cost j ≤ ‖f‖^2 := by
  intro cost
  have h (j) : cost j ≤ canonicalGibbs B.levels j * ‖f‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    have normψ : ‖eigenFermion B j‖ = 1 := B.ortho.norm_eq_one j
    change ‖allProbeColumn S u hu J (eigenFermion B j) f‖ ≤ ‖f‖
    simpa only [normψ,mul_one] using allProbeColumn_le S u hu J hJ (eigenFermion B j) f
  have old := (canonicalGibbs_summable B.levels).mul_right (‖f‖^2)
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) h old
  exact ⟨hs,(hs.tsum_le_tsum h old).trans_eq (by rw [tsum_mul_right,canonicalGibbs_sum_one,one_mul])⟩

private def spectralProbe (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : Mode S) : EnergyColumns ℕ :=
  B.thermalColumn (fun j => taggedColumn B u hu J j f) (taggedColumn_cost B u hu J hJ f).1

private theorem spectralProbe_le (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : Mode S) :
    ‖spectralProbe B u hu J hJ f‖ ≤ ‖f‖ := by
  have bound := taggedColumn_cost B u hu J hJ f
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) ((B.thermalColumn_norm_sq _ bound.1).trans bound.2)

/-- Canonical Hilbert--Schmidt map with output projected to the specified trace.
Its entries are those of B_f Γ^(1/2) between the supplied eigenstates. -/
def GibbsCell.thermalProbe (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) : Mode S →L[ℂ] EnergyColumns ℕ :=
  let T : Mode S →ₗ[ℂ] EnergyColumns ℕ := {
    toFun := spectralProbe B u hu J hJ
    map_add' := fun f g => by
      apply lp.ext
      funext a
      change _ * inner ℂ _ (taggedColumn B u hu J a.2 (f+g)) = _ * inner ℂ _ _ + _ * inner ℂ _ _
      rw [map_add,inner_add_right,mul_add]
    map_smul' := fun c f => by
      apply lp.ext
      funext a
      change _ * inner ℂ _ (taggedColumn B u hu J a.2 (c • f)) = c * (_ * inner ℂ _ _)
      rw [map_smul,inner_smul_right,mul_left_comm] }
  T.mkContinuous 1 (fun f => (spectralProbe_le B u hu J hJ f).trans_eq (one_mul _).symm)

theorem GibbsCell.thermalProbe_norm_le (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) :
    ‖B.thermalProbe u hu J hJ‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f =>
    (spectralProbe_le B u hu J hJ f).trans_eq (one_mul _).symm)

/-- Front end with the actual finite-sector quartic damping, arbitrary probe,
and the true canonical energy weights read from the physical Gibbs cell. -/
def GibbsCell.dampedThermalProbe (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    Mode S →L[ℂ] EnergyColumns ℕ :=
  B.thermalProbe u hu (fun n => sectorDamping S n hε hh hp) (fun n => sectorDamping_norm_le S n hε hh hp)

theorem GibbsCell.dampedThermalProbe_norm_le (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    ‖B.dampedThermalProbe u hu hε hh hp‖ ≤ 1 := B.thermalProbe_norm_le u hu _ _

end ThermalCrystals.PhysicalBoundary
