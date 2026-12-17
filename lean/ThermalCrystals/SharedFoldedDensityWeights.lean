import ThermalCrystals.SharedWardW3Base
import ThermalCrystals.GibbsKineticHeatTrace
import ThermalCrystals.H2Cont

/-! Integer quotient weights for a physical tag on the periodic supercell.
A primitive frequency shift translates the quotient exactly. Its reciprocal
square has a single summable majorant, independently of the supercell size. -/
noncomputable section
namespace ThermalCrystals.SharedWard
local notation "Mode" => Fin 3 → ℤ

def primitiveWeight (k : Mode) : ℝ := 1 + ∑ j, (k j:ℝ)^2

def tagQuotient (l : ℕ) (n : Mode) : Mode := fun j => n j / (l:ℤ)

theorem primitiveWeight_pos (n : Mode) : 0 < primitiveWeight n := by
  unfold primitiveWeight
  positivity

theorem tagQuotient_shift {l : ℕ} (hl : 1 ≤ l) (n k : Mode) :
    tagQuotient l (n + l • k) = tagQuotient l n + k := by
  ext j
  change (n j + l • k j) / (l:ℤ) = n j/(l:ℤ) + k j
  rw [nsmul_eq_mul]
  exact Int.add_mul_ediv_left _ _ (by exact_mod_cast (by omega : l ≠ 0))

theorem primitiveWeight_shift_le (a m : Mode) :
    primitiveWeight m ≤ 2*(primitiveWeight a + primitiveWeight (a+m)) := by
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _ =>
    show (m j:ℝ)^2 ≤ 2*((a j:ℝ)^2 + (((a+m) j:ℤ):ℝ)^2) by
      simp only [Pi.add_apply,Int.cast_add]
      nlinarith [sq_nonneg (2*(a j:ℝ)+(m j:ℝ))])
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at h
  unfold primitiveWeight
  linarith

theorem reciprocal_weight_sum (a : Mode) :
    HasSum (fun n : Mode => ((primitiveWeight (a+n))⁻¹)^2)
      (∑' n : Mode, ((primitiveWeight n)^2)⁻¹) := by
  have h : Summable (fun m : Mode => ((primitiveWeight m)^2)⁻¹) := summable_weight_inv_sq
  apply ((Equiv.addLeft a).hasSum_iff.mpr h.hasSum).congr_fun
  intro n
  change ((primitiveWeight (a+n))⁻¹)^2 = ((primitiveWeight (a+n))^2)⁻¹
  rw [inv_pow]

private theorem quotient_sq (l : ℕ) (n : ℤ) :
    (((n / (l:ℤ)):ℤ):ℝ)^2 ≤ 2*(n/(l:ℝ))^2 + 2 := by
  let x := (n:ℝ)/(l:ℝ)
  have lf : ⌊x⌋ = n/(l:ℤ) := by simp [x,Int.floor_div_natCast]
  rw [← lf]
  let u := x - (⌊x⌋:ℝ)
  have h0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have h1 : u ≤ 1 := by dsimp only [u]; linarith [Int.lt_floor_add_one x]
  have eqn : (⌊x⌋:ℝ) = x-u := by dsimp only [u]; ring
  change (⌊x⌋:ℝ)^2 ≤ 2*x^2+2
  rw [eqn]
  nlinarith [sq_nonneg (x+u),mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1+u)]

/-- The physical one-tag kinetic graph controls the integer quotient weight,
with a constant depending only on the primitive lattice. -/
theorem quotient_weight_kinetic (L : Lattice) {l : ℕ} (hl : 1 ≤ l) (n : Mode) :
    primitiveWeight (tagQuotient l n) ≤ (19+2*(kinCoercConst L)⁻¹) *
      (1+(L.supercell l hl).kin 0 n) := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hκ : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; simp
  have hkin := kin_ge_of_mem_BZ L hκ n
  have hq := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun i _ => quotient_sq l (n i))
  simp only [div_pow,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hq
  have one : (1:ℝ) ≤ (l:ℝ)^2 := by exact_mod_cast (by nlinarith : 1 ≤ l^2)
  have inv : (0:ℝ) < (l:ℝ)^2 := by positivity
  have scaled : (∑ i, (n i:ℝ)^2)/(l:ℝ)^2 ≤
      c⁻¹ * (L.kin 0 n/(l:ℝ)^2) + 6 := by
    apply (div_le_iff₀ inv).mpr
    rw [add_mul, mul_assoc,div_mul_cancel₀ _ inv.ne']
    have inter : (∑ i, (n i:ℝ)^2) ≤ c⁻¹*L.kin 0 n + 6 := by
      apply (mul_le_mul_iff_right₀ hc).mp
      rw [mul_add, ←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
      dsimp only [c]
      linarith
    linarith
  have en := kin_nonneg L 0 n
  rw [PhysicalBoundary.kinetic_scale]
  change 1+(∑ i, (((n i / (l:ℤ)):ℤ):ℝ)^2) ≤ (19+2*c⁻¹)*(1+L.kin 0 n/(l:ℝ)^2)
  nlinarith [div_nonneg en inv.le, inv_nonneg.mpr hc.le]

end ThermalCrystals.SharedWard
