import ThermalCrystals.Ground.GenericAngularChartAction

/-! # Integration of uniformly bounded rough-column jets in a physical tag chart -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)

/-- Uniform joint Taylor bounds integrable against arbitrary transverse L² columns
pass to their x-matrix integral with no change of constants. -/
theorem integrate_transverse_jets {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {b : ℝ} {K : ℕ → ℝ} (nn : ∀ i, 0≤K i) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀ ⊆ ball 0 b)
    (u v : Lp B 2 volY) (f : Phys → P → ℂ)
    (regular : ∀ y∈Y₀, ContDiffOn ℝ ∞ (f y) (ball 0 b))
    (size : ∀ y∈Y₀, ∀ i z, z∈ball 0 b → ‖iteratedFDeriv ℝ i (f y) z‖ ≤ K i*(‖u y‖*‖v y‖))
    (meas : ∀ i x, ‖x‖<b → AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i (f y) (x,y)) ((volY).restrict Y₀)) :
    let H := fun x : Phys => ∫ y in Y₀, f y (x,y)
    ContDiffOn ℝ ∞ H (ball 0 b) ∧ ∀ i x, ‖x‖<b → ‖iteratedFDeriv ℝ i H x‖ ≤ K i*(‖u‖*‖v‖) := by
  intro H
  let U := ball (0:Phys) b
  let W := ball (0:P) b
  let I := ContinuousLinearMap.inl ℝ Phys Phys
  let p (x y : Phys) (i : ℕ) :=
    (iteratedFDeriv ℝ i (f y) (x,y)).compContinuousLinearMap (fun _ => I)
  let m (i : ℕ) (y : Phys) := K i*(‖u y‖*‖v y‖)
  have integ (i : ℕ) : Integrable (m i) volY := ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul _
  have inside {x y : Phys} (hx : x∈U) (hy : y∈Y₀) : (x,y) ∈ W := by
    apply mem_ball_zero_iff.mpr
    simp only [Prod.norm_def,max_lt_iff]
    exact ⟨mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp (cap hy)⟩
  have bound {x y : Phys} (hx : x∈U) (hy : y∈Y₀) (i : ℕ) : ‖p x y i‖ ≤ m i y := by
    have b₁ := size y hy i (x,y) (inside hx hy)
    have b₂ : ∏ _ : Fin i, ‖I‖ ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin i))) (f := fun _ => ‖I‖) (g := fun _ => (1:ℝ))
        (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ Phys Phys)
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_left b₂ (norm_nonneg _)).trans (by simpa using b₁))
  have jet : HasFTaylorSeriesUpToOn ∞ H (fun x i => ∫ y in Y₀, p x y i) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (p := p) (bound := m) (μ := (volY).restrict Y₀) isOpen_ball
    · intro x hx i _
      have h := meas i x (mem_ball_zero_iff.mp hx)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin i => I)).continuous.comp_aestronglyMeasurable h
    · exact ae_restrict_of_forall_mem mY fun y hy x hx i _ => bound hx hy i
    · exact fun i _ => (integ i).restrict
    · apply ae_restrict_of_forall_mem mY
      intro y hy
      let A : Phys →ᴬ[ℝ] P :=
        { toFun := fun x => (x,y)
          linear := LinearMap.inl ℝ Phys Phys
          map_vadd' := fun _ _ => by simp
          cont := continuous_id.prodMk continuous_const }
      have smooth : ContDiffOn ℝ ∞ (f y) W :=
        regular y hy
      have taylor := (smooth.ftaylorSeriesWithin isOpen_ball.uniqueDiffOn).comp_continuousAffineMap A
      apply (taylor.mono (fun x hx => inside hx hy)).congr_series
      intro i hi x hx
      change (iteratedFDerivWithin ℝ i _ W (x,y)).compContinuousLinearMap _ = _
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (inside hx hy)]
      rfl
  refine ⟨jet.contDiffOn,?_⟩
  intro i x hx
  have hx' : x∈U := mem_ball_zero_iff.mpr hx
  have q := jet.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=i) (by simp) isOpen_ball.uniqueDiffOn hx'
  rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx'] at q
  rw [←q]
  have bnd := norm_integral_le_of_norm_le (μ := (volY).restrict Y₀) (f := fun y => p x y i) (integ i).restrict
    (ae_restrict_of_forall_mem mY (fun y hy => bound hx' hy i))
  apply bnd.trans
  calc
    ∫ y in Y₀, m i y ≤ ∫ y, m i y :=
      setIntegral_le_integral (integ i) (.of_forall fun y => mul_nonneg (nn i) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = K i*∫ y, ‖u y‖*‖v y‖ := integral_const_mul ..
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (nn i)
      have h := angular_integral_cauchy (Lp.memLp u).norm (Lp.memLp v).norm
        (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
      change _ ≤ Real.sqrt (∫ y, ‖u y‖^2)*Real.sqrt (∫ y, ‖v y‖^2) at h
      rwa [sqrt_integral_sq_lp,sqrt_integral_sq_lp] at h

end ThermalCrystals.Ground.ColumnEngine
