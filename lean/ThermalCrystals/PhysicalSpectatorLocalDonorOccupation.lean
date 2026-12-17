import ThermalCrystals.PhysicalSpectatorLocalDonorContinuity
import ThermalCrystals.GibbsFermionMembership

/-! Physical thermal occupation and uniform replacement of a donor by a nearby
member of a fixed finite packet family. -/
noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
local notation "S" => Λ.supercell l hl
local notation "V" => Lp ℂ 2 (spaceSpinMeasure S)

/-- Expected squared physical annihilator in the canonical state. -/
def GibbsCell.donorOccupation (B : GibbsCell M β l hl) (u : V) : ℝ :=
  ∑' j, canonicalGibbs B.levels j * annihilatorSquare S u (B.ψ j)

theorem GibbsCell.donorOccupation_hasSum (B : GibbsCell M β l hl) (u : V) :
    HasSum (fun j => canonicalGibbs B.levels j * annihilatorSquare S u (B.ψ j)) (B.donorOccupation u) := by
  have h j := annihilatorSquare_bounds S (B.ψ j) (B.donorKets_fermionic j) u
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (h j).1) _
    ((canonicalGibbs_summable B.levels).mul_right (‖u‖^2))
  intro j
  exact mul_le_mul_of_nonneg_left (by simpa only [B.ortho.norm_eq_one,mul_one] using (h j).2) (canonicalGibbs_pos _ _).le

theorem GibbsCell.donorOccupation_difference (B : GibbsCell M β l hl) (u v : V) :
    B.donorOccupation u - B.donorOccupation v ≤ (‖u‖+‖v‖)*‖u-v‖ := by
  let D := (‖u‖+‖v‖)*‖u-v‖
  have diff := (B.donorOccupation_hasSum u).sub (B.donorOccupation_hasSum v)
  have prob := ((canonicalGibbs_summable B.levels).hasSum_iff.mpr (canonicalGibbs_sum_one B.levels)).mul_right D
  rw [one_mul] at prob
  apply hasSum_le _ diff prob
  intro j
  have h := annihilatorSquare_sub_le S (B.ψ j) (B.donorKets_fermionic j) (B.ortho.norm_eq_one j) u v
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (canonicalGibbs_pos _ _).le

/-- Size-independent discrete selection once the normalized physical packets
form a norm net on the primitive collar. -/
theorem GibbsCell.exists_occupied_nearby_donor {ι : Type*} (B : GibbsCell M β l hl) (P : Finset ι)
    (u : ι → V) (unit : ∀ i ∈ P, ‖u i‖=1) {w : V} (hw : ‖w‖=1) {p : ℝ}
    (occupied : p ≤ B.donorOccupation w) (net : ∃ i ∈ P, ‖w-u i‖ ≤ p/4) :
    ∃ i ∈ P, p/2 ≤ B.donorOccupation (u i) := by
  obtain ⟨i,hi,dist⟩ := net
  have h := B.donorOccupation_difference w (u i)
  rw [hw,unit i hi] at h
  exact ⟨i,hi,by linarith⟩

end ThermalCrystals.PhysicalBoundary
