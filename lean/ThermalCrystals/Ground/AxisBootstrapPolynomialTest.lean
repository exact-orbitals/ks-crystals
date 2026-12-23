module

public import ThermalCrystals.Ground.AxisBootstrapSourceTest
public import ThermalCrystals.Ground.AxisBootstrapHomogeneous

/-! # Testing the individual homogeneous terms of the reconstructed solution -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The scaled integral of a little-o remainder has the same order in the scale. -/
theorem remainder_test {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Chart d → E} {β : ℝ} (hβ : 0≤β) (hF : F =o[𝓝 0] fun w => radius w^β)
    (η : Chart d → ℝ) {C : ℝ} (hC : 0≤C) (hη : ∀ z, ‖η z‖≤C) :
    (fun t : ℝ => ∫ z in ball 0 2, η z • F (t•z)) =o[𝓝[>] 0] fun t => t^β := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let V := volume.real (ball (0:Chart d) 2)
  have hV : 0≤V := measureReal_nonneg
  let D := 1+V*C*(8:ℝ)^β
  have hD : 0<D := by dsimp only [D]; positivity
  let δ := ε/D
  have hδ : 0<δ := div_pos hε hD
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hF.bound hδ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<r/2 by positivity))] with t ht htr
  change 0<t at ht
  change t<r/2 at htr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have H (z : Chart d) (hz : z∈ball 0 2) : ‖η z • F (t•z)‖≤ C*(δ*((8*t)^β)) := by
    have hnorm : ‖t•z‖<2*t := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      nlinarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) ht]
    have H' := hball (show t•z∈ball 0 r from mem_ball_zero_iff.mpr (by linarith))
    change ‖F (t•z)‖≤δ*‖radius (t•z)^β‖ at H'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)] at H'
    have hrad := radius_le_of_mem_ball (w := (0:Chart d)) (R := 2*t) (by simp; positivity)
      (le_refl _) (mem_ball_zero_iff.mpr hnorm)
    rw [norm_smul]
    apply mul_le_mul (hη z) _ (norm_nonneg _) hC
    apply H'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_nonneg _) ?_ hβ) hδ.le)
    linarith
  calc _ ≤ ∫ _z in ball (0:Chart d) 2, C*(δ*(8*t)^β) := norm_integral_le_of_norm_le
         (integrableOn_const measure_ball_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_ball H)
       _ = (V*C*8^β)*δ*t^β := by
         rw [setIntegral_const,smul_eq_mul,Real.mul_rpow (by norm_num) ht.le]; dsimp only [V]; ring
       _ ≤ D*δ*t^β := by
         apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
         apply mul_le_mul_of_nonneg_right _ hδ.le
         dsimp only [D]; linarith
       _ = _ := by dsimp only [δ]; field_simp [hD.ne']

theorem polynomial_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (m : ℕ) : Continuous (polynomial P m) :=
  continuous_finsetSum _ fun k _ => (homogeneousTerm_smooth P k).continuous

/-- Testing a scaled polynomial separates its homogeneous coefficients. -/
theorem polynomial_test {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (m : ℕ) {η : Chart d → ℝ} (hη : Continuous η) (t : ℝ) :
    (∫ z in ball 0 2, η z • polynomial P m (t•z)) =
      ∑ k ∈ Finset.range (m+1), t^k • ∫ z in ball 0 2, η z • homogeneousTerm P k z := by
  have hi (k : ℕ) : IntegrableOn (fun z => η z • homogeneousTerm P k z) (ball 0 2) :=
    ((hη.smul (homogeneousTerm_smooth P k).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Chart d) 2)).mono_set ball_subset_closedBall
  simp only [show ∀ x, polynomial P m x = ∑ k∈Finset.range (m+1), homogeneousTerm P k x from fun _ => rfl,
    Finset.smul_sum,homogeneousTerm_smul,smul_comm (η _) (t^_)]
  rw [integral_finsetSum (Finset.range (m+1)) (f := fun k z => t^k • (η z • homogeneousTerm P k z)) (fun k _ => (hi k).smul (t^k))]
  simp only [integral_smul]

end ThermalCrystals.Ground.AxisBootstrap
