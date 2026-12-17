import ThermalCrystals.SharedWardShortPairAssembly
import ThermalCrystals.NewtonShellLaw

/-! # The short-force majorant by near/far interpolation (W3m)

`UniformShortForceMajorant` asks for a uniform `L^(3/2)` window majorant `A` of the
folded expected absolute short pair force at the tag. A pointwise `3/2`-power bound
fails (it needs `E|xᵢ - x_c|⁻³`). Here the conditional expectation is taken first and
the singular kernel is split at a variable radius `δ`:

`|∇K(z)| ≤ δ⁻² 1{|z| ≤ 2a} + 1{|z| < δ} |z|⁻²`.

The far part is paid by the **count ceiling** `ShortCountCeiling`: the folded
density of the number of partners within `2a` of the tag is bounded. The near part
is paid by the **near-pole mass** `ShortNearPoleMass`: the folded inverse-square pole
mass of partners within `δ` of the tag is at most `δ` times a density `k` of uniformly
bounded total mass. Optimising `δ` pointwise in the tag position gives

`A ≲ H^(1/3) k^(2/3)`, so `A^(3/2) ≲ H^(1/2) k ∈ L¹`

uniformly in the supercell. No mixed Hessian, relative-coordinate shear or
`W^(1,1) ⊂ L^(3/2)` Sobolev embedding is needed.

The variable radius is realised with the countable family `δ_j = 2^(-j)` and the
Radon–Nikodym derivative of the folded force measure (`le_setLIntegral_iInf_of_forall`).
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace ThermalCrystals.PhysicalBoundary
open SharedWard

/-! ## A measure dominated by countably many densities -/

/-- A finite measure dominated on every measurable set by each of countably many
densities is dominated by their infimum. -/
theorem le_setLIntegral_iInf_of_forall {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [SigmaFinite μ] [IsFiniteMeasure ν] (f : ℕ → α → ℝ≥0∞)
    (h : ∀ j U, MeasurableSet U → ν U ≤ ∫⁻ x in U, f j x ∂μ) (U : Set α) (hU : MeasurableSet U) :
    ν U ≤ ∫⁻ x in U, ⨅ j, f j x ∂μ := by
  have hac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    have := h 0 s hs
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure] at this
    exact le_zero_iff.mp this
  have hle (j : ℕ) : ν.rnDeriv μ ≤ᵐ[μ] f j :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ) fun s hs _ => by
      rw [Measure.setLIntegral_rnDeriv' hac hs]; exact h j s hs
  have hall : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ⨅ j, f j x := by
    filter_upwards [ae_all_iff.mpr hle] with x hx
    exact le_iInf hx
  rw [← Measure.setLIntegral_rnDeriv' hac hU]
  exact lintegral_mono_ae (ae_restrict_of_ae hall)

/-! ## The pointwise interpolation -/

/-- The dyadic interpolation density: far count paid at `δ_j⁻² H`, near pole at `δ_j k`. -/
def shortInterpDensity (H : ℝ) (κ : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((1/2:ℝ)^j)^2)⁻¹ * H) + ENNReal.ofReal ((1/2:ℝ)^j) * κ

theorem shortInterpDensity_ne_top (H : ℝ) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (j : ℕ) :
    shortInterpDensity H κ j ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ⟩

theorem shortInterpDensity_toReal (H : ℝ) (hH : 0 ≤ H) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (j : ℕ) :
    (shortInterpDensity H κ j).toReal = (((1/2:ℝ)^j)^2)⁻¹ * H + (1/2:ℝ)^j * κ.toReal := by
  unfold shortInterpDensity
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem nine_rpow : (9:ℝ)^(3/2:ℝ) = 27 := by
  rw [show (9:ℝ) = 3^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Optimising the dyadic radius: `(inf_j (δ_j⁻² H + δ_j κ))^(3/2) ≤ (2H)^(3/2) + 27 √H κ`. -/
theorem shortInterp_three_halves {H : ℝ} (hH : 0 < H) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) :
    ((⨅ j, shortInterpDensity H κ j).toReal)^(3/2:ℝ) ≤
      (2*H)^(3/2:ℝ) + 27 * Real.sqrt H * κ.toReal := by
  set k := κ.toReal with hk
  have k0 : 0 ≤ k := ENNReal.toReal_nonneg
  have key : ∃ j, (shortInterpDensity H κ j).toReal^(3/2:ℝ) ≤
      (2*H)^(3/2:ℝ) + 27 * Real.sqrt H * k := by
    by_cases hkH : k ≤ H
    · refine ⟨0, ?_⟩
      rw [shortInterpDensity_toReal H hH.le hκ]
      simp only [pow_zero, one_pow, inv_one, one_mul, ← hk]
      have h1 : 0 ≤ H + k := by linarith
      calc (H + k)^(3/2:ℝ) ≤ (2*H)^(3/2:ℝ) := Real.rpow_le_rpow h1 (by linarith) (by norm_num)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · push Not at hkH
      have kpos : 0 < k := hH.trans hkH
      have x0 : 0 < H / k := div_pos hH kpos
      have x1 : H / k ≤ 1 := (div_le_one kpos).mpr hkH.le
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one x0 x1 (by norm_num : (0:ℝ) < 1/8)
        (by norm_num : (1/8:ℝ) < 1)
      refine ⟨n+1, ?_⟩
      rw [shortInterpDensity_toReal H hH.le hκ, ← hk]
      set δ := (1/2:ℝ)^(n+1) with hδ
      have δ0 : 0 < δ := by positivity
      have δ3 : δ^3 = (1/8:ℝ)^(n+1) := by
        rw [hδ, ← pow_mul, mul_comm, pow_mul]; norm_num
      have lo : δ^3 * k < H := by
        rw [δ3]; exact (lt_div_iff₀ kpos).mp hn1
      have hi : H ≤ 8 * δ^3 * k := by
        have : (1/8:ℝ)^n = 8 * δ^3 := by rw [δ3, pow_succ]; ring
        rw [this] at hn2; exact (div_le_iff₀ kpos).mp hn2
      have far : (δ^2)⁻¹ * H ≤ 8 * δ * k := by
        rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
      have tot : (δ^2)⁻¹ * H + δ * k ≤ 9 * (δ * k) := by linarith
      have dk0 : 0 ≤ δ * k := by positivity
      calc ((δ^2)⁻¹ * H + δ * k)^(3/2:ℝ) ≤ (9 * (δ*k))^(3/2:ℝ) :=
            Real.rpow_le_rpow (by positivity) tot (by norm_num)
        _ = 27 * (δ*k)^(3/2:ℝ) := by rw [Real.mul_rpow (by norm_num) dk0, nine_rpow]
        _ ≤ 27 * (Real.sqrt H * k) := by
            gcongr
            have e : (δ*k)^(3/2:ℝ) = Real.sqrt ((δ*k)^3) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul dk0]; norm_num
            have e2 : Real.sqrt H * k = Real.sqrt (H * k^2) := by
              rw [Real.sqrt_mul hH.le, Real.sqrt_sq k0]
            rw [e, e2]
            apply Real.sqrt_le_sqrt
            have : (δ*k)^3 = (δ^3*k) * k^2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right lo.le (sq_nonneg _)
        _ ≤ _ := by nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 2*H) (3/2:ℝ)]
  obtain ⟨j, hj⟩ := key
  refine le_trans ?_ hj
  apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ (by norm_num)
  exact ENNReal.toReal_mono (shortInterpDensity_ne_top H hκ j) (iInf_le _ j)

/-! ## The split of the singular kernel -/

/-- The centred chart of the supercell. -/
abbrev centredChart : Fin 3 → ℝ := fun _ => -(1/2:ℝ)

/-- Chart distance between the tag `t` and the partner `c` on the supercell. -/
def shortPairDist (S : Lattice) {n : ℕ} (t c : Fin n) (q : SectorConfig n) : ℝ :=
  ‖hardyChartPosition S centredChart ((q t).1 - (q c).1)‖

theorem shortPairDist_measurable (S : Lattice) {n : ℕ} (t c : Fin n) :
    Measurable (shortPairDist S t c) :=
  ((measurePreserving_hardyChartPosition S centredChart).measurable.comp (by fun_prop)).norm

/-- The far/near split of the inverse-square kernel at radius `δ`. -/
def shortSplit (a δ r : ℝ) : ℝ≥0∞ :=
  (if r ≤ 2*a then ENNReal.ofReal ((δ^2)⁻¹) else 0) +
    (if r < δ then (ENNReal.ofReal r)⁻¹ ^ 2 else 0)

theorem shortGrad_far {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {z : Phys} (hz : 2*a < ‖z‖) :
    gradient (shortKernel η) z = 0 := by
  have : z ∉ tsupport (fderiv ℝ (shortKernel η)) := fun h =>
    (not_le.mpr hz) (mem_closedBall_zero_iff.mp
      ((short_tsupport newtonEnclosedMassLaw hη) (tsupport_fderiv_subset ℝ h)))
  have h0 : fderiv ℝ (shortKernel η) z = 0 := image_eq_zero_of_notMem_tsupport this
  simp [gradient, h0]

/-- `|∇K(z)| ≤ δ⁻² 1{|z| ≤ 2a} + 1{|z| < δ} |z|⁻²`, including the diagonal. -/
theorem shortGrad_enorm_le {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {δ : ℝ} (hδ : 0 < δ)
    (z : Phys) : ‖gradient (shortKernel η) z‖ₑ ≤ shortSplit a δ ‖z‖ := by
  by_cases hz : 2*a < ‖z‖
  · rw [shortGrad_far hη hz, eNorm_zero]; exact zero_le
  push Not at hz
  by_cases z0 : z = 0
  · subst z0; simp [shortSplit, hδ]
  have zpos : 0 < ‖z‖ := norm_pos_iff.mpr z0
  have g := short_gradient_le newtonEnclosedMassLaw hη z0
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

/-- Small chart vectors are odd. -/
theorem chart_neg_norm (S : Lattice) {R : ℝ}
    (inside : closedBall (0:Phys) R ⊆ hardyChartRegion S centredChart) (w : Cell)
    (hw : ‖hardyChartPosition S centredChart w‖ ≤ R) :
    ‖hardyChartPosition S centredChart (-w)‖ = ‖hardyChartPosition S centredChart w‖ := by
  set z := hardyChartPosition S centredChart w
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
    ‖gradient (shortKernel η) (hardyChartPosition S centredChart w)‖ₑ ≤
      shortSplit a δ ‖hardyChartPosition S centredChart (-w)‖ := by
  by_cases h : ‖hardyChartPosition S centredChart w‖ ≤ 2*a
  · rw [chart_neg_norm S inside w h]; exact shortGrad_enorm_le hη hδ _
  · rw [shortGrad_far hη (not_le.mp h), eNorm_zero]; exact zero_le

theorem gradient_apply_single (f : Phys → ℝ) (x : Phys) (e : Fin 3) :
    gradient f x e = fderiv ℝ f x (EuclideanSpace.single e 1) := by
  calc gradient f x e = inner ℝ (gradient f x) (EuclideanSpace.single e (1:ℝ)) := by
        rw [EuclideanSpace.inner_single_right]; simp
    _ = _ := by rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- The short mark is the signed sum of chart gradients of the short kernel. -/
theorem shortPairMark_eq_sum (S : Lattice) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {n : ℕ} (t : Fin n)
    (q : SectorConfig n) :
    shortPairMark S η t q = ∑ p : Fin n, ∑ b ∈ Finset.Iio p, pairSign p b t •
      gradient (shortKernel η) (hardyChartPosition S centredChart ((q p).1 - (q b).1)) := by
  ext e
  rw [shortPairMark_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    gradient_apply_single]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  rw [(short_chart_values S centredChart newtonEnclosedMassLaw hη inside _ _).2]

/-- **The split bound on the mark.** For every radius `δ > 0` the absolute short force on
the tag is at most the split kernel summed over all partners. -/
theorem shortPairMark_enorm_le (S : Lattice) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (t : Fin n) (q : SectorConfig n) :
    ‖shortPairMark S η t q‖ₑ ≤ ∑ c ∈ Finset.univ.erase t, shortSplit a δ (shortPairDist S t c q) := by
  classical
  set Φ : Fin n → ℝ≥0∞ := fun c => shortSplit a δ (shortPairDist S t c q)
  have term (p b : Fin n) :
      ‖pairSign p b t • gradient (shortKernel η) (hardyChartPosition S centredChart ((q p).1 - (q b).1))‖ₑ ≤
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
  rw [shortPairMark_eq_sum S hη inside]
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

/-- The set integral of the split kernel separates the far count and the near pole. -/
theorem setLIntegral_shortSplit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {r : Ω → ℝ}
    (hr : Measurable r) (a δ : ℝ) (P : Set Ω) :
    (∫⁻ q in P, shortSplit a δ (r q) ∂μ) =
      ENNReal.ofReal ((δ^2)⁻¹) * μ (P ∩ {q | r q ≤ 2*a}) +
        ∫⁻ q in P ∩ {q | r q < δ}, (ENNReal.ofReal (r q))⁻¹ ^ 2 ∂μ := by
  have m1 : MeasurableSet {q | r q ≤ 2*a} := measurableSet_le hr measurable_const
  have m2 : MeasurableSet {q | r q < δ} := measurableSet_lt hr measurable_const
  have e : (fun q => shortSplit a δ (r q)) = fun q =>
      {q | r q ≤ 2*a}.indicator (fun _ => ENNReal.ofReal ((δ^2)⁻¹)) q +
        {q | r q < δ}.indicator (fun q => (ENNReal.ofReal (r q))⁻¹ ^ 2) q := by
    funext q; simp only [shortSplit, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [e, lintegral_add_left ((measurable_const.indicator m1)), lintegral_indicator_const m1,
    lintegral_indicator m2, Measure.restrict_apply m1, Measure.restrict_restrict m2, inter_comm {q | r q < δ} P,
    inter_comm {q | r q ≤ 2*a} P]

/-! ## The two physical inputs -/

/-- **Count ceiling (open).** For every radius `a > 0`, the folded density of the
number of partners within chart distance `2a` of the tag is bounded uniformly in the
supercell: on every window `U` of the primitive cell,
`(1/l³) Σ_t Σ_{c ≠ t} P(fold xₜ ∈ U, |xₜ - x_c| ≤ 2a) ≤ H · |U|`.
This is the count-weighted analogue of the folded density ceiling
(`folded_density_of_intensive_hessian`). -/
def ShortCountCeiling (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ a > (0:ℝ), ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (U : Set Cell),
    MeasurableSet U →
    ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
      B.configurationLaw ({q | l • (q t).1 ∈ U} ∩
        {q | shortPairDist (Λ.supercell l hl) t c q ≤ 2*a}) ≤
    ENNReal.ofReal H * cellMeasure Λ U

/-- **Near-pole mass (open).** There is a density `k` on the primitive cell of
uniformly bounded total mass such that, for every radius `0 < δ ≤ 1` and every window
`U`, the folded inverse-square pole mass of partners within chart distance `δ` of the
tag is at most `δ ∫_U k`:
`(1/l³) Σ_t Σ_{c ≠ t} E[1{fold xₜ ∈ U, |xₜ - x_c| < δ} |xₜ - x_c|⁻²] ≤ δ ∫_U k`.
The gain `δ` is the `L^∞` bound of the partner slice (`H² ⊂ L^∞` in the partner) times
`∫_{|z|<δ} |z|⁻² dz = 4πδ`; `k` is then the folded density of the count-localized
partner `H²` norm. -/
def ShortNearPoleMass (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ k : Cell → ℝ≥0∞, Measurable k ∧ (∫⁻ y, k y ∂cellMeasure Λ) ≤ ENNReal.ofReal K ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ U, MeasurableSet U →
        ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
          ∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist (Λ.supercell l hl) t c q < δ},
            (ENNReal.ofReal (shortPairDist (Λ.supercell l hl) t c q))⁻¹ ^ 2 ∂B.configurationLaw ≤
          ENNReal.ofReal δ * ∫⁻ y in U, k y ∂cellMeasure Λ

/-! ## S3 from the two inputs -/

/-- **`UniformShortForceMajorant` from the count ceiling and the near-pole mass.**
The majorant is `A = inf_j (4^j H + 2^(-j) k)`, and
`∫ A^(3/2) dμcell ≤ (2H)^(3/2) + 27 √H · (K / vol)`. -/
theorem uniformShortForceMajorant_of_ceiling_nearPole {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (ceiling : ShortCountCeiling Λ M β) (near : ShortNearPoleMass Λ M β) :
    UniformShortForceMajorant Λ M β η := by
  obtain ⟨H₀, hH₀⟩ := ceiling a hη.radius_pos
  obtain ⟨K, hK⟩ := near
  set H := max H₀ 1 with hHdef
  have Hpos : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 2*a) (by linarith [hη.radius_pos])
  have vol := vol_pos Λ
  refine ⟨(2*H)^(3/2:ℝ) + 27 * Real.sqrt H * (max K 0 / Λ.vol), ?_⟩
  filter_upwards [hH₀, hK, eventually_ge_atTop l₀] with l hHl hKl hll hl B
  obtain ⟨k, mk, kK, hk⟩ := hKl hl B
  set S := Λ.supercell l hl
  have inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart := h₀ l hll hl
  set N := M.q*l^3
  set mark : Fin N → SectorConfig N → Phys := fun t => shortPairMark S η.profile t
  have mfold (t : Fin N) : Measurable (fun q : SectorConfig N => l • (q t).1) := by fun_prop
  set f : ℕ → Cell → ℝ≥0∞ := fun j y => shortInterpDensity H (k y) j
  have fj (j : ℕ) : f j = fun y => ENNReal.ofReal ((((1/2:ℝ)^j)^2)⁻¹ * H) +
      ENNReal.ofReal ((1/2:ℝ)^j) * k y := rfl
  have mf (j : ℕ) : Measurable (f j) := by
    rw [fj]; exact measurable_const.add (measurable_const.mul mk)
  -- the window bound at each dyadic radius
  have win (j : ℕ) (U : Set Cell) (hU : MeasurableSet U) :
      ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin N,
        ∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U, ‖mark t q‖ₑ ∂B.configurationLaw ≤
        ∫⁻ y in U, f j y ∂cellMeasure Λ := by
    set δ : ℝ := (1/2:ℝ)^j with hδ
    have δ0 : 0 < δ := by positivity
    have δ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have step (t : Fin N) :
        (∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U, ‖mark t q‖ₑ ∂B.configurationLaw) ≤
        ∑ c ∈ Finset.univ.erase t, (ENNReal.ofReal ((δ^2)⁻¹) *
            B.configurationLaw ({q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q ≤ 2*a}) +
          ∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q < δ},
            (ENNReal.ofReal (shortPairDist S t c q))⁻¹ ^ 2 ∂B.configurationLaw) := by
      calc _ ≤ ∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U,
            ∑ c ∈ Finset.univ.erase t, shortSplit a δ (shortPairDist S t c q) ∂B.configurationLaw :=
            lintegral_mono fun q => shortPairMark_enorm_le S hη inside δ0 t q
        _ = _ := by
            rw [lintegral_finsetSum (Finset.univ.erase t) (f := fun c q => shortSplit a δ (shortPairDist S t c q)) (fun c _ =>
              (shortSplit_measurable a δ).comp (shortPairDist_measurable S t c))]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [setLIntegral_shortSplit _ (shortPairDist_measurable S t c)]
            rfl
    calc _ ≤ ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin N, ∑ c ∈ Finset.univ.erase t,
          (ENNReal.ofReal ((δ^2)⁻¹) *
            B.configurationLaw ({q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q ≤ 2*a}) +
          ∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q < δ},
            (ENNReal.ofReal (shortPairDist S t c q))⁻¹ ^ 2 ∂B.configurationLaw) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => step t) zero_le
      _ = ENNReal.ofReal ((δ^2)⁻¹) * (ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin N,
            ∑ c ∈ Finset.univ.erase t,
            B.configurationLaw ({q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q ≤ 2*a})) +
          ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin N, ∑ c ∈ Finset.univ.erase t,
          ∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q < δ},
            (ENNReal.ofReal (shortPairDist S t c q))⁻¹ ^ 2 ∂B.configurationLaw := by
          simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring
      _ ≤ ENNReal.ofReal ((δ^2)⁻¹) * (ENNReal.ofReal H₀ * cellMeasure Λ U) +
          ENNReal.ofReal δ * ∫⁻ y in U, k y ∂cellMeasure Λ :=
          add_le_add (mul_le_mul_of_nonneg_left (hHl hl B U hU) zero_le) (hk δ δ0 δ1 U hU)
      _ ≤ ∫⁻ y in U, f j y ∂cellMeasure Λ := by
          rw [fj, lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul _ mk, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact le_max_left _ _
  -- the folded force measure
  set ν : Measure Cell := ENNReal.ofReal ((l:ℝ)^3)⁻¹ • Measure.sum (fun t : Fin N =>
      (B.configurationLaw.withDensity (fun q => ‖mark t q‖ₑ)).map (fun q => l • (q t).1)) with hν
  have νU (U : Set Cell) (hU : MeasurableSet U) : ν U = ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
      ∑ t : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U, ‖mark t q‖ₑ
        ∂B.configurationLaw := by
    rw [hν, smul_apply, smul_eq_mul, Measure.sum_apply _ hU, tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Measure.map_apply (mfold t) hU, withDensity_apply _ ((mfold t) hU)]
  have kfin : (∫⁻ y, k y ∂cellMeasure Λ) ≠ ⊤ := (kK.trans_lt ENNReal.ofReal_lt_top).ne
  have : IsFiniteMeasure ν := ⟨by
    rw [νU univ MeasurableSet.univ]
    refine (win 0 univ MeasurableSet.univ).trans_lt ?_
    rw [fj, Measure.restrict_univ, lintegral_add_left measurable_const, lintegral_const,
      lintegral_const_mul _ mk]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr kfin)⟩⟩
  have dom (U : Set Cell) (hU : MeasurableSet U) : ν U ≤ ∫⁻ y in U, ⨅ j, f j y ∂cellMeasure Λ :=
    le_setLIntegral_iInf_of_forall f (fun j V hV => by rw [νU V hV]; exact win j V hV) U hU
  -- the majorant
  set A : Cell → ℝ := fun y => (⨅ j, f j y).toReal with hA
  have mA : Measurable A := (Measurable.iInf mf).ennreal_toReal
  have kae : ∀ᵐ y ∂cellMeasure Λ, k y < ⊤ := ae_lt_top mk kfin
  -- transfer to `μcell`
  have hμ : (∫⁻ y, k y ∂cellMeasure Λ) = ENNReal.ofReal Λ.vol * ∫⁻ y, k y ∂μcell := by
    rw [cellMeasure, lintegral_smul_measure, smul_eq_mul]
  have kμ : (∫⁻ y, k y ∂μcell) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr vol)] at hμ
    exact kfin hμ
  have kaeμ : ∀ᵐ y ∂μcell, k y < ⊤ := ae_lt_top mk kμ
  have intk : Integrable (fun y => (k y).toReal) μcell :=
    integrable_toReal_of_lintegral_ne_top mk.aemeasurable kμ
  have intk_le : (∫ y, (k y).toReal ∂μcell) ≤ max K 0 / Λ.vol := by
    rw [integral_toReal mk.aemeasurable kaeμ, le_div_iff₀ vol]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ ▸ kK)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal vol.le, ENNReal.toReal_ofReal'] at h
    linarith
  set g : Cell → ℝ := fun y => (2*H)^(3/2:ℝ) + 27 * Real.sqrt H * (k y).toReal
  have intg : Integrable g μcell := (integrable_const _).add (intk.const_mul _)
  have bd : ∀ᵐ y ∂μcell, A y ^ (3/2:ℝ) ≤ g y :=
    kaeμ.mono fun y hy => shortInterp_three_halves Hpos hy.ne
  have intA : Integrable (fun y => A y ^ (3/2:ℝ)) μcell := by
    refine intg.mono' (mA.pow_const _).aestronglyMeasurable (bd.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact hy
  refine ⟨A, mA, fun y => ENNReal.toReal_nonneg, intA, ?_, fun U hU => ?_⟩
  · calc (∫ y, A y ^ (3/2:ℝ) ∂μcell) ≤ ∫ y, g y ∂μcell := integral_mono_ae intA intg bd
      _ = (2*H)^(3/2:ℝ) + 27 * Real.sqrt H * ∫ y, (k y).toReal ∂μcell := by
          rw [integral_add (integrable_const _) (intk.const_mul _), integral_const,
            integral_const_mul]
          simp
      _ ≤ _ := by gcongr
  · rw [← νU U hU]
    refine (dom U hU).trans (lintegral_mono_ae (ae_restrict_of_ae (kae.mono fun y hy => ?_)))
    rw [hA, ENNReal.ofReal_toReal (ne_top_of_le_ne_top (shortInterpDensity_ne_top H hy.ne 0)
      (iInf_le _ 0))]

end ThermalCrystals.PhysicalBoundary
