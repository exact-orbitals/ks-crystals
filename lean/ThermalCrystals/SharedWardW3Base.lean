import ThermalCrystals.H2Cont
import ThermalCrystals.GibbsSignedWardModes
import ThermalCrystals.QuotientProducts
import ThermalCrystals.GibbsKineticHeatTrace
import ThermalCrystals.SharedWardNuclearSubtraction

/-! Public restatements of a few file-private lemmas from the shared base,
so that the signed Ward and folded-density files can use them without
editing (and hence rebuilding) the upstream modules. -/
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals
open Real


set_option maxHeartbeats 400000 in
private lemma summable_prod_int_weight_neg_two_thirds :
    Summable fun n : Fin 3 → ℤ =>
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
  let f : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
  have hf : Summable f := summable_int_weight_neg_two_thirds
  have hfn : ∀ k, 0 ≤ f k := fun _ => Real.rpow_nonneg (by positivity) _
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hfn hfn
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * (f p.2.1 * f p.2.2) :=
    hf.mul_of_nonneg h23 hfn (fun p => mul_nonneg (hfn _) (hfn _))
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * (f (n 1) * (f (n 2))) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      f p.1 * (f p.2.1 * f p.2.2))).mpr h123
  refine hsum.congr fun n => ?_
  dsimp only [f]
  rw [Fin.prod_univ_three, mul_assoc]


lemma summable_weight_inv_sq :
    Summable fun n : Fin 3 → ℤ => ((1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2)⁻¹ := by
  let S : (Fin 3 → ℤ) → ℝ := fun n => ∑ i, ((n i : ℝ)) ^ 2
  have hprod : ∀ n : Fin 3 → ℤ,
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ (1 + S n) ^ 3 := by
    intro n
    calc
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, (1 + S n) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have hi : (n i : ℝ) ^ 2 ≤ S n :=
            Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
          linarith
      _ = (1 + S n) ^ 3 := by simp
  have hpow : ∀ n : Fin 3 → ℤ, (1 + S n) ^ (-2 : ℝ) ≤
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
    intro n
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    have heq : (1 + S n) ^ (-2 : ℝ) = ((1 + S n) ^ 3) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hprod n) (by norm_num)
  have h := Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _)
    hpow summable_prod_int_weight_neg_two_thirds
  refine h.congr fun n => ?_
  dsimp only [S] at *
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

end ThermalCrystals

namespace ThermalCrystals.Quotient
local notation "Modes" => Fin 3 → ℤ

end ThermalCrystals.Quotient

namespace ThermalCrystals.PhysicalBoundary
local notation "Mode" => Fin 3 → ℤ


/-- The square of the kinetic symbol is at most the sum of fourth powers of
its Cartesian momenta. -/
theorem kin_sq_le_quartic (S : Lattice) (n : Fin 3 → ℤ) :
    (S.kin 0 n)^2 ≤ ∑ j, (S.momentum 0 n j)^4 := by
  unfold Lattice.kin
  simp only [Fin.sum_univ_three]
  generalize S.momentum 0 n 0 = a
  generalize S.momentum 0 n 1 = b
  generalize S.momentum 0 n 2 = c
  nlinarith [sq_nonneg (a^2-b^2), sq_nonneg (b^2-c^2), sq_nonneg (a^2-c^2)]


end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.SharedWard

/-- The fixed nuclear multiplier and a ceiling on the measured density
control the complete zero mode, including the physical volume factor. -/
theorem nuclearMean_bound (Λ : Lattice) {d W : Cell → ℝ} {U : ℝ}
    (hd : MemLp d ∞ μcell) (cap : ∀ᵐ x ∂μcell, |d x| ≤ U) (hW : MemLp W 2 μcell) :
    ‖nuclearMean Λ W d‖ ≤ 4*U*∫ x, |W x| ∂μcell := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  rw [nuclearMean_eq_haar]
  have iw := (hW.integrable (by norm_num)).norm
  have iwd := (((hW.const_mul 4).fun_mul (r:=2) hd).integrable (by norm_num)).norm
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_ae iwd (iw.const_mul (4*U))
  filter_upwards [cap] with x hx
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) (abs_nonneg (W x)))).trans_eq (by ring)

end ThermalCrystals.SharedWard
