module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.GibbsKineticHeatTrace
public import ThermalCrystals.H2Cont
public import ThermalCrystals.FourierCoefficients

/-! # Weights of the frequencies

The weight `1 + |k|²` of a frequency `k` has a summable inverse square. A frequency of the
supercell is divided by `l` with an integer quotient; a shift by `l k` shifts the quotient by `k`,
and the weight of the quotient is bounded by the kinetic energy. -/

@[expose] public noncomputable section
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The integer quotient of a frequency by `l`. -/
def tagQuotient (l : ℕ) (n : Mode) : Mode := fun j => n j / (l:ℤ)

theorem tagQuotient_shift {l : ℕ} (hl : 1 ≤ l) (n k : Mode) :
    tagQuotient l (n + l • k) = tagQuotient l n + k := by
  ext j
  change (n j + l • k j) / (l:ℤ) = n j/(l:ℤ) + k j
  rw [nsmul_eq_mul]
  exact Int.add_mul_ediv_left _ _ (by exact_mod_cast (by omega : l ≠ 0))

theorem primitiveWeight_shift_le (a m : Mode) :
    modeWeight m ≤ 2*(modeWeight a + modeWeight (a+m)) := by
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _ =>
    show (m j:ℝ)^2 ≤ 2*((a j:ℝ)^2 + (((a+m) j:ℤ):ℝ)^2) by
      simp only [Pi.add_apply,Int.cast_add]
      nlinarith [sq_nonneg (2*(a j:ℝ)+(m j:ℝ))])
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at h
  unfold modeWeight
  linarith

theorem reciprocal_weight_sum (a : Mode) :
    HasSum (fun n : Mode => ((modeWeight (a+n))⁻¹)^2)
      (∑' n : Mode, ((modeWeight n)^2)⁻¹) := by
  have h : Summable (fun m : Mode => ((modeWeight m)^2)⁻¹) := summable_weight_inv_sq
  apply ((Equiv.addLeft a).hasSum_iff.mpr h.hasSum).congr_fun
  intro n
  change ((modeWeight (a+n))⁻¹)^2 = ((modeWeight (a+n))^2)⁻¹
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

/-- The weight of the quotient is at most a constant times one plus the kinetic energy of the
frequency. The constant depends only on the primitive lattice. -/
theorem quotient_weight_kinetic (L : Lattice) {l : ℕ} (hl : 1 ≤ l) (n : Mode) :
    modeWeight (tagQuotient l n) ≤ (19+2*(kinCoercConst L)⁻¹) *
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
  rw [Interacting.kinetic_scale]
  change 1+(∑ i, (((n i / (l:ℤ)):ℤ):ℝ)^2) ≤ (19+2*c⁻¹)*(1+L.kin 0 n/(l:ℝ)^2)
  nlinarith [div_nonneg en inv.le, inv_nonneg.mpr hc.le]

end ThermalCrystals.ForceBalance
