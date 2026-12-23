module

public import ThermalCrystals.GibbsFermionMembership
public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorLocalOrbitalRows
public import ThermalCrystals.SpectatorLocalOrbitalFrameBound
public import ThermalCrystals.SpectatorLocalOrbitalOccupation
public import ThermalCrystals.SpectatorLocalOrbitalMass
public import ThermalCrystals.LatticeSums

/-! # A translate of the orbital with positive occupation -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Spectator

theorem orbital_removal_continuous {S : Lattice} {N : ℕ} (ψ : SpaceSpinL2 S N) (s : Fin 2) (u : OrbitalProfile) :
    Continuous (fun y => annihilatorSquare S (orbitalSpinLift S s (orbitalTranslate u y)) ψ) := by
  cases N with
  | zero => exact continuous_const
  | succ n => exact continuous_const.mul ((continuous_orbital_removal ψ s u).norm.pow 2)

/-- The number of electrons of low energy bounds the integral of the occupation over the
translates of `u` from below. -/
theorem lowModes_orbital_bound (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} (ψ : SpaceSpinL2 S N)
    (ant : ψ ∈ FermionSpace S N) (u : OrbitalProfile) {E c : ℝ} (hE : 0 ≤ E)
    (lower : ∀ k, S.kin 0 k ≤ E → c ≤ ‖coeff u (-k)/constantOrbitalValue S‖^2) :
    c * lowModes S T E ψ ≤ ∑ s ∈ T, ∫ y, annihilatorSquare S (orbitalSpinLift S s (orbitalTranslate u y)) ψ ∂μcell := by
  classical
  cases N with
  | zero => simp [lowModes,lowCount,annihilatorSquare]
  | succ n =>
    obtain ⟨_,cap⟩ := card_kin_le S
    have finite := (cap 0 (by simp [BZ, Set.mem_pi]) E hE).1
    let P := finite.toFinset
    have mem k : k ∈ P ↔ S.kin 0 k ≤ E := finite.mem_toFinset
    let Ω := T ×ˢ P
    let A (p : OrbitalIndex) := annihilatorSquare S (planeWaveMode S p.1 p.2) ψ
    have read := (lowMode_occupations S T ψ ant E).tsum_eq.symm
    have form : lowModes S T E ψ = ∑ s ∈ T, ∑ k ∈ P, A (s,k) := by
      rw [read,tsum_eq_sum (s:=Ω)]
      · rw [←Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p hp
        exact ite_eq_left ((Finset.mem_product.mp hp).imp_right (mem p.2).mp)
      · intro p hp
        apply ite_eq_right
        exact fun hk => hp (Finset.mem_product.mpr (hk.imp_right (mem p.2).mpr))
    rw [form,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    let V k := (insertMode S n (planeWaveMode S s k)).adjoint ψ
    have factor : (∑ k ∈ P, A (s,k)) = (n+1:ℝ)*(∑ k ∈ P, ‖V k‖^2) := by
      rw [Finset.mul_sum]
      rfl
    rw [factor]
    simp only [annihilatorSquare,integral_const_mul]
    rw [mul_left_comm c,Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (orbital_frame_row S ψ s u P (fun k hk => lower k ((mem _).mp hk)))
      (show (0:ℝ)≤n+1 by positivity)

end ThermalCrystals.Spectator

namespace ThermalCrystals.Interacting
open Spectator

/-- If the electrons of low energy are numerous enough, then some translate of `u` with spin in
`T` has occupation at least `p`. -/
theorem GibbsCell.exists_occupied_translate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (T : Finset (Fin 2)) (u : OrbitalProfile) {E c p : ℝ}
    (hE : 0 ≤ E) (hp : 0 < p)
    (lower : ∀ k, (Λ.supercell l hl).kin 0 k ≤ E →
      c ≤ ‖coeff u (-k)/constantOrbitalValue (Λ.supercell l hl)‖^2)
    (kin : Summable (fun j => canonicalGibbs B.levels j * lowModes (Λ.supercell l hl) T E (B.ψ j)))
    (mass : 2*p < c * (∑' j, canonicalGibbs B.levels j * lowModes (Λ.supercell l hl) T E (B.ψ j))) :
    ∃ s ∈ T, ∃ y : Cell, p ≤ B.orbitalOccupation (orbitalSpinLift (Λ.supercell l hl) s (orbitalTranslate u y)) := by
  classical
  by_contra! no
  let S := Λ.supercell l hl
  let w := canonicalGibbs B.levels
  let F s y := orbitalSpinLift S s (orbitalTranslate u y)
  let a j s y := annihilatorSquare S (F s y) (B.ψ j)
  have pos j := (canonicalGibbs_pos B.levels j).le
  have hi j s : Integrable (a j s) μcell :=
    (orbital_removal_continuous (B.ψ j) s u).integrable_of_hasCompactSupport (.of_compactSpace _)
  have finite (J : Finset ℕ) : ∑ j ∈ J, c * (w j * lowModes S T E (B.ψ j)) ≤ 2*p := by
    calc
      _ ≤ ∑ j ∈ J, ∑ s ∈ T, ∫ y, w j * a j s y ∂μcell := by
        apply Finset.sum_le_sum
        intro j _
        simp_rw [integral_const_mul,←Finset.mul_sum]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (lowModes_orbital_bound S T (B.ψ j) (B.orbitalKets_fermionic j) u hE lower) (pos j)
      _ = ∑ s ∈ T, ∫ y, ∑ j ∈ J, w j*a j s y ∂μcell := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        exact (integral_finsetSum J (fun j _ => (hi j s).const_mul _)).symm
      _ ≤ ∑ _ ∈ T, p := by
        apply Finset.sum_le_sum
        intro s hs
        apply le_trans _ (show (∫ _ : Cell, p ∂μcell) ≤ p by simp)
        apply integral_mono (integrable_finsetSum J (fun j _ => (hi j s).const_mul _)) (integrable_const _)
        intro y
        have series := B.orbitalOccupation_hasSum (F s y)
        exact ((series.summable.sum_le_tsum J fun j _ => mul_nonneg (pos j)
          (annihilatorSquare_bounds S (B.ψ j) (B.orbitalKets_fermionic j) _).1).trans_eq series.tsum_eq).trans (no s hs y).le
      _ ≤ 2*p := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) hp.le
  exact mass.not_ge (le_of_tendsto (kin.hasSum.mul_left c) (Eventually.of_forall finite))

end ThermalCrystals.Interacting
