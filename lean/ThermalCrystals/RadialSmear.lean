module

public import ThermalCrystals.CoulombHardy
public import ThermalCrystals.EuclideanCalculus
public import Common.EqualNormIsometry

/-!
# Smooth radial probability densities on `ℝ³`

Such a density `η` smears a point charge. The interaction of two point charges minus that of two
smeared charges is the short-range kernel `1/|x| - (1/|·| * η * η)(x)`. -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Convolution ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals

/-- A smooth radial probability density supported in the ball of radius `a`. -/
structure GreenSmear (a : ℝ) (η : Phys → ℝ) : Prop where
  radius_pos : 0 < a
  smooth : ContDiff ℝ ∞ η
  radial : ∀ x y, ‖x‖ = ‖y‖ → η x = η y
  nonneg : ∀ x, 0 ≤ η x
  support_ball : Function.support η ⊆ ball 0 a
  mass_one : (∫ x, η x) = 1

/-- The convolution `η * η`. -/
def greenDoubleSmear (η : Phys → ℝ) : Phys → ℝ :=
  η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η

/-- The kernel `1/|x| - (1/|·| * η * η)(x)`: the interaction of two point charges minus that of
two smeared charges. -/
def shortKernel (η : Phys → ℝ) (x : Phys) : ℝ :=
  greenBareCoulomb x -
    (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) x

/-- The integral of this kernel over `ℝ³`. -/
def shortKernelMass (η : Phys → ℝ) : ℝ := ∫ x, shortKernel η x

/-- The mass of `ρ` in the ball of radius `r`. -/
def greenEnclosedMass (ρ : Phys → ℝ) (r : ℝ) : ℝ := ∫ y in closedBall 0 r, ρ y

theorem GreenSmear.hasCompactSupport {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    HasCompactSupport η :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
    (hη.support_ball.trans ball_subset_closedBall)

theorem GreenSmear.integrable {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    Integrable η volume :=
  hη.smooth.continuous.integrable_of_hasCompactSupport hη.hasCompactSupport

/-- The dilated function `r⁻³ η(x/r)`. -/
def dilatedProfile (η : Phys → ℝ) (r : ℝ) (x : Phys) : ℝ :=
  (r ^ 3)⁻¹ * η (r⁻¹ • x)

theorem GreenSmear.dilate {a r : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) (hr : 0 < r) :
    GreenSmear (r * a) (dilatedProfile η r) := by
  refine ⟨mul_pos hr hη.radius_pos, contDiff_const.mul (hη.smooth.comp (contDiff_const_smul _)),
    fun x y h => congrArg ((r ^ 3)⁻¹ * ·) (hη.radial _ _ (by rw [norm_smul, norm_smul, h])),
    fun x => mul_nonneg (by positivity) (hη.nonneg _), fun x hx => ?_, ?_⟩
  · have h := mem_ball_zero_iff.1 (hη.support_ball (right_ne_zero_of_mul hx))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr] at h
    exact mem_ball_zero_iff.2 h
  · simp only [dilatedProfile]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume η hr.le,
      finrank_euclideanSpace_fin, hη.mass_one, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (pow_ne_zero 3 hr.ne')]

/-- For `0 ≤ r < s` there is a smooth radial probability density supported in the ball of radius
`s` and equal to a positive constant on the ball of radius `r`. -/
theorem exists_flat_smear {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ (η : Phys → ℝ) (b : ℝ), GreenSmear s η ∧ 0 < b ∧ ∀ x, ‖x‖ ≤ r → η x = b := by
  let f (x : Phys) := Real.smoothTransition ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - r ^ 2))
  have h : 0 < s ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hrs hr two_ne_zero)
  have smooth : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have flat (x : Phys) (hx : ‖x‖ ≤ r) : f x = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div h).2 (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) _))
  have support : Function.support f ⊆ ball 0 s := fun x hx => by
    rw [mem_ball_zero_iff]
    by_contra hs
    exact hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (pow_le_pow_left₀ (hr.trans hrs.le) (not_lt.1 hs) 2)) h.le))
  have compact : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 s) (support.trans ball_subset_closedBall)
  have hm : 0 < ∫ x, f x := smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _ => Real.smoothTransition.nonneg _) (x := 0)
    (by rw [flat 0 (by simpa using hr)]; exact one_ne_zero)
  refine ⟨fun x => (∫ y, f y)⁻¹ * f x, (∫ y, f y)⁻¹, ⟨hr.trans_lt hrs, contDiff_const.mul smooth,
    fun x y e => by simp only [f, e], fun x => mul_nonneg (inv_nonneg.2 hm.le)
    (Real.smoothTransition.nonneg _), fun x hx => support (right_ne_zero_of_mul hx), ?_⟩,
    inv_pos.2 hm, fun x hx => by simp only [flat x hx, mul_one]⟩
  rw [integral_const_mul, inv_mul_cancel₀ hm.ne']

private theorem greenSmear_convolution_radial {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (hσ : GreenSmear b σ) (x y : Phys) (hxy : ‖x‖ = ‖y‖) :
    (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) x = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) y := by
  obtain ⟨U, hUy⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq hxy
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← RealAnalysis.EqualNormIsometry.integral_comp_linearIsometryEquiv U (fun z => ρ z * σ (y - z))]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change ρ z * σ (x - z) = ρ (U z) * σ (y - U z)
    rw [← hUy, ← map_sub, hρ.radial (U z) z (U.norm_map z),
      hσ.radial (U (x - z)) (x - z) (U.norm_map _)]

/-- The convolution of two smooth radial probability densities is again one, supported in the ball
whose radius is the sum of the two radii. -/
theorem greenSmear_convolution_data {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (hσ : GreenSmear b σ) :
    GreenSmear (a + b) (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) := by
  have hs : ContDiff ℝ ∞ (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) :=
    hρ.hasCompactSupport.contDiff_convolution_left _ hρ.smooth hσ.integrable.locallyIntegrable
  refine ⟨by linarith [hρ.radius_pos, hσ.radius_pos], hs, greenSmear_convolution_radial hρ hσ, ?_, ?_, ?_⟩
  · intro x
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_nonneg (fun y => mul_nonneg (hρ.nonneg y) (hσ.nonneg (x - y)))
  · intro x hx
    have hm := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hm
    have hy' := mem_ball_zero_iff.mp (hρ.support_ball hy)
    have hz' := mem_ball_zero_iff.mp (hσ.support_ball hz)
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
  · rw [integral_convolution _ hρ.integrable hσ.integrable, hρ.mass_one, hσ.mass_one]
    norm_num

/-- The convolution `η * η` is a smooth radial probability density supported in the ball of radius
`2a`. -/
theorem greenDoubleSmear_data {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    GreenSmear (2 * a) (greenDoubleSmear η) :=
  two_mul a ▸ greenSmear_convolution_data hη hη

end ThermalCrystals
