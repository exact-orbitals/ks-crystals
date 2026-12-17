import ThermalCrystals.Ground.FirstLiftMixedSource
import ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue

/-! # The inverse-radius cost of the first mixed source pair -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine DyadicAssembly
open private g1_openDyadic_cover from ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue

private theorem firstLift_inverse_rate {t m A ε : ℝ} (ht : 0 < t)
    (cap : t ^ (-(3:ℝ)) * m ≤ (A * t ^ (-ε))^2) :
    (2/t)^2 * m ≤ 4*A^2 * t ^ (1-2*ε) := by
  have e : t ^ (3:ℝ) = t ^ (3:ℕ) := by rw [← Real.rpow_natCast] <;> norm_num
  have w : t ^ (1-2*ε) = t * (t ^ (-ε))^2 := by
    rw [show 1-2*ε = 1+(-ε)*((2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add ht,Real.rpow_one,Real.rpow_mul ht.le,Real.rpow_natCast]
  calc
    _ = (4*t) * (t ^ (-(3:ℝ)) * m) := by
      rw [Real.rpow_neg ht.le,e]
      field_simp
      <;> ring
    _ ≤ (4*t) * (A * t ^ (-ε))^2 := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by rw [w]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem firstLift_inverse_shell {t A ε s : ℝ} (ht : 0 < t)
    (f : Phys × Phys → H) :
    let U := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s
    MemLp f 2 (volume.restrict U) →
    t ^ (-(3:ℝ)) * (∫ z in U, ‖f z‖^2) ≤ (A * t ^ (-ε))^2 →
    (∫⁻ z in U, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal (4*A^2 * t ^ (1-2*ε)) := by
  intro U hf cap
  have ho : IsOpen (g1RungTwoAnnulus t) := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hu : MeasurableSet U := ho.measurableSet.prod measurableSet_ball
  have hi := (hf.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul ((2/t)^2)
  calc
    _ ≤ ∫⁻ z in U, ENNReal.ofReal ((2/t)^2 * ‖f z‖^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hu] with z hz
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← mul_pow,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← one_div]
      exact (one_div_le_one_div_of_le (half_pos ht) hz.1.1.le).trans_eq (by field_simp)
    _ = ENNReal.ofReal ((2/t)^2 * ∫ z in U, ‖f z‖^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (firstLift_inverse_rate ht cap)

/-- The first-derivative margin below ensures convergence of this
series. The shell constants precede the cell. -/
def firstLiftInverseCost (r ε A : ℝ) : ℝ :=
  ∑' m, 4*A^2 * (dyadicShellRadius (r/2) m) ^ (1-2*ε)

private theorem firstLift_dyadic_le {R : ℝ} (hR : 0 < R) (m : ℕ) :
    dyadicShellRadius R m ≤ R :=
  mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

private theorem firstLift_inverse_mass {r s ε A : ℝ} (hr : 0 < r) (he : ε < 1/2)
    (f : Phys × Phys → H) :
    let Y := ball (0 : Phys) s
    let U := (ball (0 : Phys) (r/2) \ {0}) ×ˢ Y
    AEStronglyMeasurable f (volume.restrict U) →
    (∀ t : ℝ, 0 < t → t ≤ r/2 →
      let V := g1RungTwoAnnulus t ×ˢ Y
      MemLp f 2 (volume.restrict V) ∧
        t ^ (-(3:ℝ)) * (∫ z in V, ‖f z‖^2) ≤ (A * t ^ (-ε))^2) →
    MemLp (fun z => ‖z.1‖⁻¹ • f z) 2 (volume.restrict U) ∧
      (∫⁻ z in U, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε A) := by
  intro Y U hf shell
  let t := dyadicShellRadius (r/2)
  let V (m : ℕ) := g1RungTwoAnnulus (t m) ×ˢ Y
  have ht (m : ℕ) : 0 < t m := dyadicShellRadius_pos (half_pos hr) m
  have rate : 0 < 1-2*ε := by linarith
  have sub : U ⊆ ⋃ m, V m := by
    intro z hz
    obtain ⟨m,h⟩ := mem_iUnion.mp (g1_openDyadic_cover (half_pos hr) hz.1)
    exact mem_iUnion.mpr ⟨m,h,hz.2⟩
  have pay (m : ℕ) : (∫⁻ z in V m, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal
      (4*A^2 * (t m) ^ (1-2*ε)) := by
    obtain ⟨mem,bound⟩ := shell (t m) (ht m) (firstLift_dyadic_le (half_pos hr) m)
    exact firstLift_inverse_shell (ht m) f mem bound
  have cost : (∫⁻ z in U, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε A) := by
    calc
      _ ≤ ∫⁻ z in ⋃ m, V m, ‖‖z.1‖⁻¹ • f z‖ₑ^2 := lintegral_mono_set sub
      _ ≤ ∑' m, ∫⁻ z in V m, ‖‖z.1‖⁻¹ • f z‖ₑ^2 := lintegral_iUnion_le _ _
      _ ≤ ∑' m, ENNReal.ofReal (4*A^2 * (t m) ^ (1-2*ε)) := tsum_le_tsum pay
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (show 0 ≤ 4*A^2 by positivity) (Real.rpow_nonneg (ht m).le (1-2*ε)))
        ((dyadicShellRadius_rpow_summable (half_pos hr) rate).mul_left (4*A^2))).symm
  have hm : AEStronglyMeasurable (fun z => ‖z.1‖⁻¹ • f z) (volume.restrict U) :=
    measurable_fst.norm.inv.aestronglyMeasurable.smul hf
  exact ⟨(memLp_two_iff_lintegral hm).mpr (cost.trans_lt ENNReal.ofReal_lt_top),cost⟩

/-- Both signed columns have the inverse-radius mass needed by
Cartesian differentiation of the normalized radial coefficient.
The weak log derivative uses those very same representatives. -/
theorem FirstLiftMixedSource.inverse_and_log [CompleteSpace H]
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g) (hr : 0 < r) (he : ε < 1/2) :
    let Y := ball (0 : Phys) s
    let U := (ball (0 : Phys) (r/2) \ {0}) ×ˢ Y
    (MemLp (fun z => ‖z.1‖⁻¹ • f z) 2 (volume.restrict U) ∧
      (∫⁻ z in U, ‖‖z.1‖⁻¹ • f z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε (2*A))) ∧
    (MemLp (fun z => ‖z.1‖⁻¹ • g z) 2 (volume.restrict U) ∧
      (∫⁻ z in U, ‖‖z.1‖⁻¹ • g z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε (4*A))) ∧
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ∀ k : SphIdx,
      HasLogShellDerivativeOn (Iio (Real.log (r/2)))
        (fun w => angCoeff k (fun x => f (x,y)) (Real.exp w))
        (fun w => angCoeff k (fun x => g (x,y)) (Real.exp w)) := by
  intro Y U
  have shell (m : ℕ) := src (dyadicShellRadius (r/2) m) (dyadicShellRadius_pos (half_pos hr) m)
    (firstLift_dyadic_le (half_pos hr) m)
  obtain ⟨mf,mg,log⟩ := g1_rungTwo_dyadic_weak_glue_holds (r/2) (half_pos hr) Y f g
    (fun m => ⟨(shell m).1.1,(shell m).2.1.1⟩) (fun m => (shell m).2.2.1)
  exact ⟨firstLift_inverse_mass (A := 2*A) (s := s) hr he f mf (fun t ht h => (src t ht h).1),
    firstLift_inverse_mass (A := 4*A) (s := s) hr he g mg (fun t ht h => (src t ht h).2.1),
    log.mono fun _ h => h.2.2.2⟩

end ThermalCrystals.Ground