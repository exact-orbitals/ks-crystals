module

public import ThermalCrystals.SpectatorLocalOrbitalContinuity
public import ThermalCrystals.GibbsFermionMembership

/-! # The occupation of an orbital in the Gibbs state -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
local notation "S" => Λ.supercell l hl
local notation "V" => Lp ℂ 2 (spaceSpinMeasure S)

/-- The mean occupation of the orbital `u` in the Gibbs state. -/
def GibbsCell.orbitalOccupation (B : GibbsCell M β l hl) (u : V) : ℝ :=
  ∑' j, canonicalGibbs B.levels j * annihilatorSquare S u (B.ψ j)

theorem GibbsCell.orbitalOccupation_hasSum (B : GibbsCell M β l hl) (u : V) :
    HasSum (fun j => canonicalGibbs B.levels j * annihilatorSquare S u (B.ψ j)) (B.orbitalOccupation u) := by
  have h j := annihilatorSquare_bounds S (B.ψ j) (B.orbitalKets_fermionic j) u
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (h j).1) _
    ((canonicalGibbs_summable B.levels).mul_right (‖u‖^2))
  intro j
  exact mul_le_mul_of_nonneg_left (by simpa only [B.ortho.norm_eq_one,mul_one] using (h j).2) (canonicalGibbs_pos _ _).le

theorem GibbsCell.orbitalOccupation_difference (B : GibbsCell M β l hl) (u v : V) :
    B.orbitalOccupation u - B.orbitalOccupation v ≤ (‖u‖+‖v‖)*‖u-v‖ := by
  let D := (‖u‖+‖v‖)*‖u-v‖
  have diff := (B.orbitalOccupation_hasSum u).sub (B.orbitalOccupation_hasSum v)
  have prob := ((canonicalGibbs_summable B.levels).hasSum_iff.mpr (canonicalGibbs_sum_one B.levels)).mul_right D
  rw [one_mul] at prob
  apply hasSum_le _ diff prob
  intro j
  have h := annihilatorSquare_sub_le S (B.ψ j) (B.orbitalKets_fermionic j) (B.ortho.norm_eq_one j) u v
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (canonicalGibbs_pos _ _).le

/-- If an orbital with occupation at least `p` is within `p/4` of a member of a finite family of
normalized orbitals, then a member of the family has occupation at least `p/2`. -/
theorem GibbsCell.exists_occupied_nearby_orbital {ι : Type*} (B : GibbsCell M β l hl) (P : Finset ι)
    (u : ι → V) (unit : ∀ i ∈ P, ‖u i‖=1) {w : V} (hw : ‖w‖=1) {p : ℝ}
    (occupied : p ≤ B.orbitalOccupation w) (net : ∃ i ∈ P, ‖w-u i‖ ≤ p/4) :
    ∃ i ∈ P, p/2 ≤ B.orbitalOccupation (u i) := by
  obtain ⟨i,hi,dist⟩ := net
  have h := B.orbitalOccupation_difference w (u i)
  rw [hw,unit i hi] at h
  exact ⟨i,hi,by linarith⟩

end ThermalCrystals.Interacting
