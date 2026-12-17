import ThermalCrystals.Ground.ShortFirstForm
import ThermalCrystals.Ground.TwoHoleLiftStatements

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The sharp support shared by the four first-form tests fixes each test
under the physical smooth mask at half the radius. -/
theorem mask_eight {j : ℕ} {s : ℝ} (hs : 0 < s) (x : T.TestColumn j)
    (supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 →
      twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j:ℝ)) N(j) p = 1) :
    (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (8*s) x = x := by
  have hl : (0 : ℝ) < T.seq.size j := Nat.cast_pos.2 (T.seq.size_pos j)
  have h8 : 0 < 8*s/(T.seq.size j:ℝ) := div_pos (by positivity) hl
  change twoHoleSmoothMask S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
    (8*s/(T.seq.size j:ℝ)) x = x
  apply Lp.ext
  filter_upwards [twoHoleSmoothMask_coe S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
    (8*s/(T.seq.size j:ℝ)) x, supp] with p hm hp
  rw [hm]
  by_cases hz : x p = 0
  · rw [hz, mul_zero]
  · have e : 2 * (8*s/(T.seq.size j:ℝ)) = 16*s/(T.seq.size j:ℝ) := by ring
    rw [twoHoleSmooth_eq_one h8 (by rw [e]; exact hp hz), Complex.ofReal_one, one_mul]

end ThermalCrystals.Ground.CFinalGDRetained
