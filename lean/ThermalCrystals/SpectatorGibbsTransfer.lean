module

public import ThermalCrystals.SpectatorTransferLinear
public import ThermalCrystals.SpectatorColumns

/-!
# The transfer in the Gibbs state as a function of the orbital

The matrix of `a†(f) J a(u) Γ^(1/2)` in the eigenbasis is linear in `f` and has Hilbert–Schmidt
norm at most `‖f‖`. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator

/-- The map `f ↦ a†(f) J a(u) ψ`, for every number of electrons. It is zero without electrons. -/
def insertionColumn (S : Lattice) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) :
    {N : ℕ} → FermionSpace S N → (SpinOrbital S →L[ℂ] FermionSpace S N)
  | 0, _ => 0
  | n+1, ψ => singleInsertionColumn S n u hu (J n) ψ

theorem insertionColumn_le (S : Lattice) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1)
    {N : ℕ} (ψ : FermionSpace S N) (f : SpinOrbital S) :
    ‖insertionColumn S u hu J ψ f‖ ≤ ‖f‖ * ‖ψ‖ := by
  cases N with
  | zero => simp [insertionColumn]; positivity
  | succ n =>
    change ‖replacement S n u hu (J n) f ψ‖ ≤ _
    apply ((replacement S n u hu (J n) f).le_opNorm ψ).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg ψ)
    exact (replacement_norm_le u hu (J n) f).trans
      ((mul_le_mul_of_nonneg_right (hJ n) (norm_nonneg f)).trans_eq (one_mul _))

end ThermalCrystals.Spectator
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The eigenfunction `j` of the Gibbs state as an antisymmetric state. -/
def eigenFermion (B : GibbsCell M β l hl) (j : ℕ) : FermionSpace S N := ⟨B.ψ j, by
  have h := B.member j
  cases eq : B.trace with
  | full => simpa [eq,SpinTrace.space] using h
  | fixed k =>
    have hk : B.ψ j ∈ SpinSector S N k := by simpa [eq,SpinTrace.space] using h
    exact ((mem_spinSector _ k).mp hk).1⟩

/-- The operator that maps an orbital `f` to the damped replacement of `u` by `f` in the
eigenfunction `j`. -/
def taggedColumn (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (j : ℕ) : SpinOrbital S →L[ℂ] SpaceSpinL2 S N :=
  (FermionSpace S N).subtypeL.comp (insertionColumn S u hu J (eigenFermion B j))

private theorem taggedColumn_gibbs_sum_le (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : SpinOrbital S) :
    let cost := fun j => canonicalGibbs B.levels j * ‖taggedColumn B u hu J j f‖^2
    Summable cost ∧ ∑' j, cost j ≤ ‖f‖^2 := by
  intro cost
  have h (j) : cost j ≤ canonicalGibbs B.levels j * ‖f‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    have normψ : ‖eigenFermion B j‖ = 1 := B.ortho.norm_eq_one j
    change ‖insertionColumn S u hu J (eigenFermion B j) f‖ ≤ ‖f‖
    simpa only [normψ,mul_one] using insertionColumn_le S u hu J hJ (eigenFermion B j) f
  have old := (canonicalGibbs_summable B.levels).mul_right (‖f‖^2)
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) h old
  exact ⟨hs,(hs.tsum_le_tsum h old).trans_eq (by rw [tsum_mul_right,canonicalGibbs_sum_one,one_mul])⟩

/-- The matrix elements of this replacement between the eigenfunctions, with the square roots of
the Gibbs weights. -/
def replacementMatrix (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : SpinOrbital S) : EnergyColumns ℕ :=
  B.thermalColumn (fun j => taggedColumn B u hu J j f) (by exact (taggedColumn_gibbs_sum_le B u hu J hJ f).1)

private theorem replacementMatrix_norm_le (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : SpinOrbital S) :
    ‖replacementMatrix B u hu J hJ f‖ ≤ ‖f‖ := by
  have bound := taggedColumn_gibbs_sum_le B u hu J hJ f
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) ((B.thermalColumn_norm_sq _ bound.1).trans bound.2)

/-- The matrix of `a†(f) J a(u) Γ^(1/2)` in the eigenbasis, for the Gibbs state `Γ` and operators
`J` of norm at most one. -/
def GibbsCell.gibbsReplacement (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) : SpinOrbital S →L[ℂ] EnergyColumns ℕ :=
  let T : SpinOrbital S →ₗ[ℂ] EnergyColumns ℕ := {
    toFun := replacementMatrix B u hu J hJ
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
  T.mkContinuous 1 (fun f => by exact (replacementMatrix_norm_le B u hu J hJ f).trans_eq (one_mul _).symm)

theorem GibbsCell.gibbsReplacement_norm_le (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) :
    ‖B.gibbsReplacement u hu J hJ‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f =>
    (replacementMatrix_norm_le B u hu J hJ f).trans_eq (one_mul _).symm)

/-- The matrix of `a†(f) J a(u) Γ^(1/2)` for the damping `J = exp(-ε Σ_i h(x_i)⁴)`. -/
def GibbsCell.dampedGibbsReplacement (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    SpinOrbital S →L[ℂ] EnergyColumns ℕ :=
  B.gibbsReplacement u hu (fun n => sectorDamping S n hε hh hp) (fun n => sectorDamping_norm_le S n hε hh hp)

theorem GibbsCell.dampedGibbsReplacement_norm_le (B : GibbsCell M β l hl) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    ‖B.dampedGibbsReplacement u hu hε hh hp‖ ≤ 1 := B.gibbsReplacement_norm_le u hu _ _

end ThermalCrystals.Interacting
