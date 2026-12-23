module

public import ThermalCrystals.SpectatorDampedMass
public import ThermalCrystals.GibbsFermionMembership
public import ThermalCrystals.SpectatorLocalOrbitalOccupation

/-! # The occupation of an orbital after damping, in the Gibbs state -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
/-- The squared norm of `J a(u) z`, which is zero without electrons. -/
def dampedOrbitalSquare (S : Lattice) (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) : {N : ℕ} → FermionSpace S N → ℝ
  | 0, _ => 0
  | n+1, z => ‖J n (annihilate S n u hu z)‖^2

theorem dampedOrbitalSquare_bounds (S : Lattice) {N : ℕ} (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (z : FermionSpace S N) :
    0 ≤ dampedOrbitalSquare S u hu J z ∧ dampedOrbitalSquare S u hu J z ≤ ‖z‖^2 := by
  cases N with
  | zero => exact ⟨le_rfl,sq_nonneg _⟩
  | succ n =>
    refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    apply ((J n).le_opNorm _).trans
    have h := (mul_le_mul_of_nonneg_right (hJ n) (norm_nonneg (annihilate S n u hu z))).trans_eq (one_mul _)
    exact h.trans (((annihilate S n u hu).le_opNorm z).trans ((mul_le_mul_of_nonneg_right (annihilate_norm_le ..)
      (norm_nonneg z)).trans_eq (one_mul _)))

private theorem all_orbital_loss (S : Lattice) {N : ℕ} (large : 2 ≤ N) (a : C(Cell × Fin 2,ℝ))
    (u : SpinOrbital S) (hu : ‖u‖ = 1) {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (shape : ∀ t : Cell × Fin 2, a t = h (pos t.1)^2)
    (z : FermionSpace S N) :
    annihilatorSquare S u z.val - 2*ε*(∫ q, ‖z.val q‖^2*localWeight a q ∂fermionConfigMeasure S N) ≤
      dampedOrbitalSquare S u hu (fun n => sectorDamping S n he hh hp) z := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [annihilatorSquare_eq S u z]
      have rem : (createMode (n:=n+1) u).adjoint = annihilate S (n+1) u hu := by
        rw [createMode_unit u hu,ContinuousLinearMap.adjoint_adjoint]
      have loss := orbital_damping_loss S a u hu he hh hp shape z
      dsimp only [] at loss
      simp_rw [mul_comm (localWeight a _) _,rem] at loss
      change _ ≤ ‖sectorDamping S (n+1) he hh hp (annihilate S (n+1) u hu z)‖^2
      rwa [rem]

end ThermalCrystals.Spectator

namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- In the Gibbs state, the damping lowers the occupation of the orbital `u` by at most `2ε` times
the mean damping exponent. -/
theorem GibbsCell.thermal_orbital_damping_loss (B : GibbsCell M β l hl) (large : 2 ≤ N)
    (a : C(Cell × Fin 2,ℝ)) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (shape : ∀ t : Cell × Fin 2, a t = h (pos t.1)^2) :
    B.orbitalOccupation u - 2*ε*(∫ q, localWeight a q ∂B.configurationLaw) ≤
      ∑' j, canonicalGibbs B.levels j * dampedOrbitalSquare S u hu (fun n => sectorDamping S n he hh hp) (B.fermionKet j) := by
  let F := @localWeight N a
  let w := canonicalGibbs B.levels
  let J (n : ℕ) := sectorDamping S n he hh hp
  let mass j := w j * ∫ q, ‖B.ψ j q‖^2*F q ∂fermionConfigMeasure S N
  have cF : Continuous F := continuous_finsetSum _ fun i _ => (a.continuous.comp (continuous_apply i)).pow 2
  obtain ⟨C,hC⟩ := cF.bounded_above_of_compact_support (.of_compactSpace _)
  have obs := B.bounded_observable F cF.measurable (fun q => ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,(le_abs_self (F q)).trans (hC q)⟩)
  have hJ n : ‖J n‖ ≤ 1 := sectorDamping_norm_le S n he hh hp
  have unit j : ‖B.fermionKet j‖ = 1 := B.ortho.norm_eq_one j
  have cap j := dampedOrbitalSquare_bounds S u hu J hJ (B.fermionKet j)
  have pos j : 0 ≤ w j := (canonicalGibbs_pos _ _).le
  have dsum : Summable (fun j => w j*dampedOrbitalSquare S u hu J (B.fermionKet j)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pos j) (cap j).1)
      (fun j => (mul_le_mul_of_nonneg_left (cap j).2 (pos j)).trans_eq (by rw [unit,one_pow,mul_one]))
      (canonicalGibbs_summable B.levels)
  have msum : HasSum mass (∫ q, F q ∂B.configurationLaw) := obs.1.hasSum_iff.mpr obs.2
  have orig := B.orbitalOccupation_hasSum u
  have dif := orig.sub (msum.mul_left (2*ε))
  rw [← dif.tsum_eq]
  apply dif.summable.tsum_le_tsum _ dsum
  intro j
  have each := mul_le_mul_of_nonneg_left (Spectator.all_orbital_loss S large a u hu he hh hp shape (B.fermionKet j)) (pos j)
  change w j*annihilatorSquare S u (B.ψ j) - 2*ε*mass j ≤ _
  apply le_trans _ each
  dsimp only [mass,F,GibbsCell.fermionKet]
  exact le_of_eq (by ring)

end ThermalCrystals.Interacting
