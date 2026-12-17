import ThermalCrystals.GibbsFermionMembership
import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorLocalDonorRows
import ThermalCrystals.PhysicalSpectatorLocalDonorFrameBound
import ThermalCrystals.PhysicalSpectatorLocalDonorOccupation
import ThermalCrystals.PhysicalSpectatorLocalDonorMass
import ThermalCrystals.LatticeSums

/-! The real canonical ensemble has an occupied translate, at a
size-independent scale when the packet's physical Fourier bound is intensive. -/
noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.PhysicalSpectator

theorem packet_removal_continuous {S : Lattice} {N : ℕ} (ψ : SpaceSpinL2 S N) (s : Fin 2) (u : DonorProfile) :
    Continuous (fun y => annihilatorSquare S (donorSpinLift S s (donorTranslate u y)) ψ) := by
  cases N with
  | zero => exact continuous_const
  | succ n => exact continuous_const.mul ((continuous_packet_removal ψ s u).norm.pow 2)

theorem lowModes_packet_bound (S : Lattice) {N : ℕ} (ψ : SpaceSpinL2 S N)
    (ant : ψ ∈ FermionSpace S N) (u : DonorProfile) {E c : ℝ} (hE : 0 ≤ E)
    (lower : ∀ k, S.kin 0 k ≤ E → c ≤ ‖coeff u (-k)/constantOrbitalValue S‖^2) :
    c * lowModes S E ψ ≤ ∑ s : Fin 2, ∫ y, annihilatorSquare S (donorSpinLift S s (donorTranslate u y)) ψ ∂μcell := by
  classical
  cases N with
  | zero => simp [lowModes,lowCount,annihilatorSquare]
  | succ n =>
    obtain ⟨_,cap⟩ := card_kin_le S
    have finite := (cap 0 (by simp [BZ, Set.mem_pi]) E hE).1
    let P := finite.toFinset
    have mem k : k ∈ P ↔ S.kin 0 k ≤ E := finite.mem_toFinset
    let Ω := (Finset.univ : Finset (Fin 2)) ×ˢ P
    let A (p : DonorIndex) := annihilatorSquare S (planeWaveMode S p.1 p.2) ψ
    have read := (physical_lowMode_occupations S ψ ant E).tsum_eq.symm
    have form : lowModes S E ψ = ∑ s, ∑ k ∈ P, A (s,k) := by
      rw [read,tsum_eq_sum (s:=Ω)]
      · rw [←Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p hp
        exact if_pos ((mem p.2).mp (Finset.mem_product.mp hp).2)
      · intro p hp
        apply if_neg
        exact fun hk => hp (Finset.mem_product.mpr ⟨Finset.mem_univ _,(mem _).mpr hk⟩)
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
    exact mul_le_mul_of_nonneg_left (donor_frame_row S ψ s u P (fun k hk => lower k ((mem _).mp hk)))
      (show (0:ℝ)≤n+1 by positivity)

end ThermalCrystals.PhysicalSpectator

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator

/-- A positive retained mass and the actual packet frame force a strictly
positive thermal occupation in at least one of the physical spin rows. -/
theorem GibbsCell.exists_occupied_translate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (u : DonorProfile) {E c p : ℝ}
    (hE : 0 ≤ E) (hc : 0 ≤ c) (hp : 0 < p)
    (lower : ∀ k, (Λ.supercell l hl).kin 0 k ≤ E →
      c ≤ ‖coeff u (-k)/constantOrbitalValue (Λ.supercell l hl)‖^2)
    (kin : Summable (fun j => canonicalGibbs B.levels j * lowModes (Λ.supercell l hl) E (B.ψ j)))
    (mass : 2*p < c * (∑' j, canonicalGibbs B.levels j * lowModes (Λ.supercell l hl) E (B.ψ j))) :
    ∃ (s : Fin 2) (y : Cell), p ≤ B.donorOccupation (donorSpinLift (Λ.supercell l hl) s (donorTranslate u y)) := by
  classical
  by_contra! no
  let S := Λ.supercell l hl
  let w := canonicalGibbs B.levels
  let F s y := donorSpinLift S s (donorTranslate u y)
  let a j s y := annihilatorSquare S (F s y) (B.ψ j)
  have pos j := (canonicalGibbs_pos B.levels j).le
  have hi j s : Integrable (a j s) μcell :=
    (packet_removal_continuous (B.ψ j) s u).integrable_of_hasCompactSupport (.of_compactSpace _)
  have finite (T : Finset ℕ) : ∑ j ∈ T, c * (w j * lowModes S E (B.ψ j)) ≤ 2*p := by
    calc
      _ ≤ ∑ j ∈ T, ∑ s : Fin 2, ∫ y, w j * a j s y ∂μcell := by
        apply Finset.sum_le_sum
        intro j _
        simp_rw [integral_const_mul,←Finset.mul_sum]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (lowModes_packet_bound S (B.ψ j) (B.donorKets_fermionic j) u hE lower) (pos j)
      _ = ∑ s : Fin 2, ∫ y, ∑ j ∈ T, w j*a j s y ∂μcell := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        exact (integral_finsetSum T (fun j _ => (hi j s).const_mul _)).symm
      _ ≤ ∑ _ : Fin 2, p := by
        apply Finset.sum_le_sum
        intro s _
        apply le_trans _ (show (∫ _ : Cell, p ∂μcell) ≤ p by simp)
        apply integral_mono (integrable_finsetSum T (fun j _ => (hi j s).const_mul _)) (integrable_const _)
        intro y
        have series := B.donorOccupation_hasSum (F s y)
        exact ((series.summable.sum_le_tsum T fun j _ => mul_nonneg (pos j)
          (annihilatorSquare_bounds S (B.ψ j) (B.donorKets_fermionic j) _).1).trans_eq series.tsum_eq).trans (no s y).le
      _ = 2*p := by simp [two_mul]
  exact mass.not_ge (le_of_tendsto (kin.hasSum.mul_left c) (Eventually.of_forall finite))

end ThermalCrystals.PhysicalBoundary
