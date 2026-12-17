import ThermalCrystals.Ground.ShortMeasured

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- On the support of the test, the physical mask acts as the identity. -/
theorem tested_mask {s U : ℝ} {j : ℕ} {ξ : T.TestColumn j}
    (fixed : T.axisTest s U j ξ) (v : T.TestColumn j) (f : ColumnIndex' N(j) → ℝ) :
    testedSymbol ξ ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) v) f =
      testedSymbol ξ v f := by
  let X := cellPoint S(j) c
  let Y := cellPoint S(j) R
  let b := 2*s/(T.seq.size j : ℝ)
  have fix : twoHoleSmoothMask S(j) N(j) X Y b ξ = ξ := fixed.2
  have eq := twoHoleSmoothMask_coe S(j) N(j) X Y b ξ
  rw [fix] at eq
  change testedSymbol ξ (twoHoleSmoothMask S(j) N(j) X Y b v) f = _
  unfold testedSymbol
  apply integral_congr_ae
  filter_upwards [eq,twoHoleSmoothMask_coe S(j) N(j) X Y b v] with p hp hv
  by_cases zero : ξ p = 0
  · simp only [zero,star_zero,zero_mul,mul_zero]
  have one := mul_right_cancel₀ zero (hp.symm.trans (one_mul (ξ p)).symm)
  rw [hv,one,one_mul]

end ThermalCrystals.Ground.CFinalGDRetained
