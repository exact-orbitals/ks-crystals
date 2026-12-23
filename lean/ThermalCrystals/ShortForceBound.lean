module

public import ThermalCrystals.ForceBalanceShortForceBound
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus

/-! # The short-range force on an electron

The short-range force on an electron is the sum of the gradients of the short-range kernel `K`
over the other electrons. It is bounded with

`|∇K(z)| ≤ δ⁻² 1{|z| ≤ 2a} + 1{|z| < δ} |z|⁻²`. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace ThermalCrystals.Interacting
open ForceBalance

/-! ### The bound of the kernel -/

/-- The corner of the fundamental cell centred at the origin. -/
abbrev centredChart : Fin 3 → ℝ := fun _ => -(1/2:ℝ)

/-- The distance of two electrons in the centred chart. -/
def shortPairDist (S : Lattice) {n : ℕ} (t c : Fin n) (q : SectorConfig n) : ℝ :=
  ‖chartLift S centredChart ((q t).1 - (q c).1)‖

theorem shortPairDist_measurable (S : Lattice) {n : ℕ} (t c : Fin n) :
    Measurable (shortPairDist S t c) :=
  ((measurePreserving_hardyChartPosition S centredChart).measurable.comp (by fun_prop)).norm

/-- The bound `δ⁻² 1{r ≤ 2a} + 1{r < δ} r⁻²` of the gradient of the short-range kernel. -/
def shortSplit (a δ r : ℝ) : ℝ≥0∞ :=
  (if r ≤ 2*a then ENNReal.ofReal ((δ^2)⁻¹) else 0) +
    (if r < δ then (ENNReal.ofReal r)⁻¹ ^ 2 else 0)

theorem shortGrad_far {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {z : Phys} (hz : 2*a < ‖z‖) :
    gradient (shortKernel η) z = 0 := by
  have : z ∉ tsupport (fderiv ℝ (shortKernel η)) := fun h =>
    (not_le.mpr hz) (mem_closedBall_zero_iff.mp
      ((short_tsupport hη) (tsupport_fderiv_subset ℝ h)))
  have h0 : fderiv ℝ (shortKernel η) z = 0 := image_eq_zero_of_notMem_tsupport this
  simp [gradient, h0]

/-- The bound `|∇K(z)| ≤ δ⁻² 1{|z| ≤ 2a} + 1{|z| < δ} |z|⁻²`, also at `z = 0`. -/
theorem shortGrad_enorm_le {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {δ : ℝ} (hδ : 0 < δ)
    (z : Phys) : ‖gradient (shortKernel η) z‖ₑ ≤ shortSplit a δ ‖z‖ := by
  by_cases hz : 2*a < ‖z‖
  · rw [shortGrad_far hη hz, eNorm_zero]; exact zero_le
  push Not at hz
  by_cases z0 : z = 0
  · subst z0; simp [shortSplit, hδ]
  have zpos : 0 < ‖z‖ := norm_pos_iff.mpr z0
  have g := short_gradient_le hη z0
  unfold shortSplit
  rw [ite_eq_left hz]
  by_cases hzd : ‖z‖ < δ
  · rw [ite_eq_left hzd]
    refine le_add_left ?_
    calc ‖gradient (shortKernel η) z‖ₑ = ENNReal.ofReal ‖gradient (shortKernel η) z‖ :=
          (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((‖z‖⁻¹)^2) := ENNReal.ofReal_le_ofReal (by rwa [inv_pow, ← one_div])
      _ = (ENNReal.ofReal ‖z‖)⁻¹ ^ 2 := by
          rw [ENNReal.ofReal_pow (inv_nonneg.2 zpos.le), ENNReal.ofReal_inv_of_pos zpos]
  · rw [ite_eq_right hzd, add_zero]
    push Not at hzd
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine g.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ.le hzd 2)

/-- The chart positions of `w` and `-w` have the same norm if it is small. -/
theorem chart_neg_norm (S : Lattice) {R : ℝ}
    (inside : closedBall (0:Phys) R ⊆ hardyChartRegion S centredChart) (w : Cell)
    (hw : ‖chartLift S centredChart w‖ ≤ R) :
    ‖chartLift S centredChart (-w)‖ = ‖chartLift S centredChart w‖ := by
  set z := chartLift S centredChart w
  have inv := chart_relative_inverse S centredChart
  have hz : greenProjection S z = w := inv.2 w
  have p0 : greenProjection S 0 = 0 := by simpa using greenProjection_sub S 0 0
  have pn : greenProjection S (-z) = -w := by
    have := greenProjection_sub S 0 z
    rwa [zero_sub, p0, zero_sub, hz] at this
  have mem : -z ∈ hardyChartRegion S centredChart :=
    inside (by rw [mem_closedBall_zero_iff, norm_neg]; exact hw)
  rw [← pn, inv.1 _ mem, norm_neg]

theorem shortGrad_enorm_le_neg (S : Lattice) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {δ : ℝ} (hδ : 0 < δ)
    (w : Cell) :
    ‖gradient (shortKernel η) (chartLift S centredChart w)‖ₑ ≤
      shortSplit a δ ‖chartLift S centredChart (-w)‖ := by
  by_cases h : ‖chartLift S centredChart w‖ ≤ 2*a
  · rw [chart_neg_norm S inside w h]; exact shortGrad_enorm_le hη hδ _
  · rw [shortGrad_far hη (not_le.mp h), eNorm_zero]; exact zero_le

/-- The short-range force on electron `t` is the sum with signs of the gradients of the kernel
over its pairs. -/
theorem shortPairForce_eq_sum (S : Lattice) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {n : ℕ} (t : Fin n)
    (q : SectorConfig n) :
    shortPairForce S η t q = ∑ p : Fin n, ∑ b ∈ Finset.Iio p, pairSign p b t •
      gradient (shortKernel η) (chartLift S centredChart ((q p).1 - (q b).1)) := by
  ext e
  rw [shortPairForce_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    gradient_apply_single]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  rw [(short_chart_values S centredChart hη inside _ _).2]

/-- For every `δ > 0` the short-range force on an electron is at most the sum of the bounds of the
kernel over the other electrons. -/
theorem shortPairForce_enorm_le (S : Lattice) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (t : Fin n) (q : SectorConfig n) :
    ‖shortPairForce S η t q‖ₑ ≤ ∑ c ∈ Finset.univ.erase t, shortSplit a δ (shortPairDist S t c q) := by
  classical
  set Φ : Fin n → ℝ≥0∞ := fun c => shortSplit a δ (shortPairDist S t c q)
  have term (p b : Fin n) :
      ‖pairSign p b t • gradient (shortKernel η) (chartLift S centredChart ((q p).1 - (q b).1))‖ₑ ≤
        (if t = p then Φ b else 0) + (if t = b then Φ p else 0) := by
    unfold pairSign
    by_cases hp : t = p
    · subst hp
      rw [ite_eq_left rfl, ite_eq_left rfl, one_smul]
      exact le_add_right (shortGrad_enorm_le hη hδ _)
    · rw [ite_eq_right hp, ite_eq_right hp, zero_add]
      by_cases hb : t = b
      · subst hb
        rw [ite_eq_left rfl, ite_eq_left rfl, eNorm_smul, eNorm_neg, eNorm_one, one_mul]
        have := shortGrad_enorm_le_neg S hη inside hδ ((q p).1 - (q t).1)
        rwa [neg_sub] at this
      · rw [ite_eq_right hb, ite_eq_right hb, zero_smul, eNorm_zero]
  rw [shortPairForce_eq_sum S hη inside]
  refine (eNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => (eNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => term p b)).trans ?_
  simp only [Finset.sum_add_distrib]
  have s1 : (∑ p : Fin n, ∑ b ∈ Finset.Iio p, if t = p then Φ b else 0) = ∑ b ∈ Finset.Iio t, Φ b := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  have s2 : (∑ p : Fin n, ∑ b ∈ Finset.Iio p, if t = b then Φ p else 0) =
      ∑ p ∈ Finset.Ioi t, Φ p := by
    simp only [Finset.sum_ite_eq, Finset.mem_Iio]
    rw [← Finset.sum_filter]
    congr 1
    ext p; simp
  rw [s1, s2, ← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset
    intro c hc
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi] at hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hc with h | h
    · exact h.ne
    · exact h.ne'
  · rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2
    exact lt_asymm h1 h2

theorem shortSplit_measurable (a δ : ℝ) : Measurable (shortSplit a δ) := by
  unfold shortSplit
  refine Measurable.add ?_ ?_
  · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · exact Measurable.ite measurableSet_Iio (ENNReal.measurable_ofReal.inv.pow_const 2) measurable_const

end ThermalCrystals.Interacting
