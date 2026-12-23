module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.ForceBalanceDirectionalGraph
public import ThermalCrystals.FoldedDensitySchur

/-! # The kinetic energy of a first derivative -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}
local notation "Index" => SectorSpin N × SectorFreq N

/-- The `H¹` norm in electron `i` of a first derivative in electron `j` is bounded by the norm of
the function and of its pure second derivatives in the two electrons. -/
theorem first_tag_energy (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i j : Fin N) (a : Fin 3) :
    let v := WeightedDerivatives.first S u j a
    let e (p : Index) := (1+S.kin 0 (p.2 i))*‖sectorCoeff S v p.1 p.2‖^2
    Summable e ∧ (∑' p, e p) ≤ 3*(‖u‖^2+‖WeightedDerivatives.second S u j a‖^2+∑ b, ‖WeightedDerivatives.second S u i b‖^2) := by
  intro v e
  let d := WeightedDerivatives.second S u
  let c (p : Index) := ‖sectorCoeff S u p.1 p.2‖
  let w (p : Index) (i : Fin N) (a : Fin 3) := S.momentum 0 (p.2 i) a
  have nn (p : Index) : 0 ≤ e p := mul_nonneg (by linarith [kin_nonneg S 0 (p.2 i)]) (sq_nonneg _)
  have d2 p i a : ‖sectorCoeff S (d i a) p.1 p.2‖^2 = (w p i a)^4*(c p)^2 := by
    simp only [d,w,c,SmoothMultiplier.second_coefficient S u hu,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  let rhs (p : Index) := 3*(c p^2+‖sectorCoeff S (d j a) p.1 p.2‖^2+∑ b, ‖sectorCoeff S (d i b) p.1 p.2‖^2)
  have budget : HasSum rhs (3*(‖u‖^2+‖d j a‖^2+∑ b, ‖d i b‖^2)) :=
    (((hasSum_norm_sectorCoeff_sq S u).add (hasSum_norm_sectorCoeff_sq S (d j a))).add (hasSum_sum (s:=Finset.univ) fun b _ => hasSum_norm_sectorCoeff_sq S (d i b))).mul_left 3
  have bd p : e p ≤ rhs p := by
    simp only [e,v,rhs,first_coefficient S u hu.memH1,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,d2,← Finset.sum_mul]
    change (1+1/2*∑ b, w p i b^2)*(w p j a^2*c p^2) ≤ _
    have scalar : (1+1/2*∑ b, w p i b^2)*w p j a^2 ≤ 3*(1+w p j a^4+∑ b, w p i b^4) := by
      simp only [Fin.sum_univ_three]
      nlinarith only [sq_nonneg (w p j a^2-1),sq_nonneg (w p j a^2-w p i 0^2),
        sq_nonneg (w p j a^2-w p i 1^2),sq_nonneg (w p j a^2-w p i 2^2),
        sq_nonneg (w p i 0^2),sq_nonneg (w p i 1^2),sq_nonneg (w p i 2^2),sq_nonneg (w p j a^2)]
    calc
      _ = ((1+1/2*∑ b, w p i b^2)*w p j a^2)*c p^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right scalar (sq_nonneg _)).trans_eq (by ring)
  have hs := Summable.of_nonneg_of_le nn bd budget.summable
  exact ⟨hs,(hs.tsum_le_tsum bd budget.summable).trans_eq budget.tsum_eq⟩

end ThermalCrystals.ForceBalance
