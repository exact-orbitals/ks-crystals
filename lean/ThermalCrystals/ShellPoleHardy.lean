import ThermalCrystals.SharedTaggedHessianFrozenHardy
import ThermalCrystals.SharedCountBall

/-!
# Hardy for finitely many poles inside a vanishing shell

Let `u` be a physical H¹ vector and `i` one electron. Suppose `u` and its
Cartesian gradients in electron `i` vanish whenever electron `i` sits in the
spherical shell `t ≤ |y - z| ≤ t + ε`. Let a field `T` be bounded on the ball
`B(z, t)` by finitely many Coulomb poles `Σ_k c_k / |y - a_k|`. Then

`∫ |u|² 1_{B_t}(x_i) T(x_i) ≤ ¼ Σ_j ∫ 1_{B_t}(x_i) |∂_{ij} u|² + C ∫ 1_{B_t}(x_i) |u|²`,

with `C` depending only on the number of poles, the largest charge and a chart
radius `ρ₀`: every ball of radius `ρ₀` lies in one fundamental chart.

The proof is local around each pole. Near pole `k` the cutoff is
`χ = χ_U χ_k`: `χ_U` is one on the ball and supported in the shell's outer
sphere, and `χ_k` is a fixed bump of radius `ρ₀/2` at the pole, so the support
of `χ` lies in one chart. There, `V ≤ δ V² + 1/(4δ)` and the frozen many-pole
Hardy inequality (`frozen_many_pole_hardy`) bound the pole term by the
gradient of `χ u`. The gradient of `χ_U` lives in the shell, where `u`
vanishes; the gradient of `χ_k` is bounded. Away from the pole the Coulomb
term is at most `4 c_k/ρ₀`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open SharedWard

/-! ### Charts -/

theorem hardyChartRegion_measurableSet (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurableSet (hardyChartRegion S b) :=
  (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)

theorem hardyChartPosition_of_mem (S : Lattice) (b : Fin 3 → ℝ) {y : Phys}
    (hy : y ∈ hardyChartRegion S b) :
    hardyChartPosition S b (S.lift id y) = y := by
  obtain ⟨θ, hθ, rfl⟩ := hy
  let e := UnitAddTorus.measurableEquivPiIoc b
  have hθ' : ∀ k, θ k ∈ Ioc (b k) (b k + 1) := hθ
  have he : S.lift id (fromCoord S θ) = e.symm ⟨θ, hθ'⟩ := by
    change toCell (toCoord S (fromCoord S θ)) = toCell θ
    rw [toCoord_fromCoord]
  rw [he]
  change fromCoord S (e (e.symm ⟨θ, hθ'⟩)).val = fromCoord S θ
  rw [e.apply_symm_apply]

theorem chartTag_self {n : ℕ} (S : Lattice) (i : Fin (n+1)) (z : Frozen n) (y : Phys) :
    chartTag S i (z, y) i = (S.lift id y, z.1) := by
  simp [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Integration over one fundamental chart in the frozen coordinates of one
electron, for a chart-supported weight in that electron's position. -/
theorem chart_lintegral (S : Lattice) {n : ℕ} (i : Fin (n+1)) (b : Fin 3 → ℝ)
    {h : Phys → ℝ≥0∞} (hh : Measurable h) (hs : ∀ y ∉ hardyChartRegion S b, h y = 0)
    {Q : SectorConfig (n+1) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, h (hardyChartPosition S b (x i).1) * Q x ∂fermionConfigMeasure S (n+1) =
      ∫⁻ z, ∫⁻ y, h y * Q (chartTag S i (z, y)) ∂volume ∂frozenMeasure S n := by
  have pres := chartTag_preserving S b i
  have mpos := (measurePreserving_hardyChartPosition S b).measurable
  have mF : Measurable fun x : SectorConfig (n+1) => h (hardyChartPosition S b (x i).1) * Q x :=
    (hh.comp (mpos.comp (measurable_fst.comp (measurable_pi_apply i)))).mul hQ
  rw [← pres.lintegral_comp mF]
  rw [lintegral_prod (fun a => h (hardyChartPosition S b (chartTag S i a i).1) * Q (chartTag S i a))
    (mF.comp pres.measurable).aemeasurable]
  refine lintegral_congr fun z => ?_
  have mC := pres.measurable
  rw [← lintegral_indicator (hardyChartRegion_measurableSet S b)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ hardyChartRegion S b
  · rw [indicator_of_mem hy]
    simp only [chartTag_self, hardyChartPosition_of_mem S b hy]
  · rw [indicator_of_notMem hy, hs y hy, zero_mul]

/-- For a nonnegative function the real integral never exceeds the lower
integral (both sides vanish without integrability). -/
theorem shell_ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le


/-! ### One pole in one chart -/

theorem frozen_gradient_sq_le (χ : Phys → ℝ) (y : Phys) (w : ℂ) (dw : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (fun j => gradient χ y j * Complex.reCLM w + χ y * Complex.reCLM (dw j)) : Phys)‖^2 +
      ‖(WithLp.toLp 2 (fun j => gradient χ y j * Complex.imCLM w + χ y * Complex.imCLM (dw j)) : Phys)‖^2 ≤
      2 * ‖fderiv ℝ χ y‖^2 * ‖w‖^2 + 2 * χ y^2 * ∑ j, ‖dw j‖^2 := by
  have hg : ‖fderiv ℝ χ y‖ = ‖gradient χ y‖ :=
    ((InnerProductSpace.toDual ℝ Phys).symm.norm_map _).symm
  rw [hg, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  have hw : ‖w‖^2 = w.re^2 + w.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hd : ‖dw j‖^2 = (dw j).re^2 + (dw j).im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hw, hd]
  set g := (gradient χ y).ofLp j
  nlinarith [sq_nonneg (g * w.re - χ y * (dw j).re), sq_nonneg (g * w.im - χ y * (dw j).im)]

private theorem amgm_pole {V δ : ℝ} (hδ : 0 < δ) : V ≤ δ * V^2 + 1/(4*δ) := by
  have h : 0 ≤ δ * (V - 1/(2*δ))^2 := mul_nonneg hδ.le (sq_nonneg _)
  have e : δ * (V - 1/(2*δ))^2 = δ * V^2 + 1/(4*δ) - V := by field_simp; ring
  linarith

/-- **One pole in one chart.** For a smooth cutoff supported in one chart,
the Coulomb term of one pole is paid by `4δc²` times the gradient of the
cut-off vector plus `1/(4δ)` times its mass. -/
theorem pole_chart_bound {n : ℕ} (S : Lattice) (u : SpaceSpinL2 S (n+1)) (hu : sectorMemH1 S u)
    (i : Fin (n+1)) (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ hardyChartRegion S b) (a : Phys)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    let μ := fermionConfigMeasure S (n+1)
    let pos := fun x : SectorConfig (n+1) => hardyChartPosition S b (x i).1
    ∫⁻ x, ENNReal.ofReal (c / ‖pos x - a‖ * χ (pos x)^2) * ENNReal.ofReal (‖u x‖^2) ∂μ ≤
      ENNReal.ofReal (4*δ*c^2) *
        ((∫⁻ x, ENNReal.ofReal (2*‖fderiv ℝ χ (pos x)‖^2) * ENNReal.ofReal (‖u x‖^2) ∂μ) +
          ∫⁻ x, ENNReal.ofReal (2*χ (pos x)^2) *
            ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2) ∂μ) +
      ENNReal.ofReal (1/(4*δ)) * ∫⁻ x, ENNReal.ofReal (χ (pos x)^2) * ENNReal.ofReal (‖u x‖^2) ∂μ := by
  intro μ pos
  have zero (y : Phys) (hy : y ∉ hardyChartRegion S b) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (inside h))
  have gzero (y : Phys) (hy : y ∉ hardyChartRegion S b) : fderiv ℝ χ y = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hy (inside h))
  have cχ : Continuous χ := smooth.continuous
  have cdχ : Continuous (fderiv ℝ χ) := smooth.continuous_fderiv (by simp)
  have mU : Measurable fun x : SectorConfig (n+1) => ENNReal.ofReal (‖u x‖^2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mD : Measurable fun x : SectorConfig (n+1) =>
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2) :=
    (Finset.measurable_sum _ fun j _ =>
      (Lp.stronglyMeasurable (hardySectorGradient S u i j)).measurable.norm.pow_const 2).ennreal_ofReal
  have mV : Measurable fun y : Phys => c / ‖y - a‖ :=
    measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have h0m : Measurable fun y : Phys => ENNReal.ofReal (c / ‖y - a‖ * χ y^2) :=
    (mV.mul (cχ.measurable.pow_const 2)).ennreal_ofReal
  have h1m : Measurable fun y : Phys => ENNReal.ofReal (2*‖fderiv ℝ χ y‖^2) :=
    ((cdχ.norm.pow 2).const_mul 2).measurable.ennreal_ofReal
  have h2m : Measurable fun y : Phys => ENNReal.ofReal (2*χ y^2) :=
    ((cχ.pow 2).const_mul 2).measurable.ennreal_ofReal
  have h3m : Measurable fun y : Phys => ENNReal.ofReal (χ y^2) :=
    (cχ.pow 2).measurable.ennreal_ofReal
  have T0 := chart_lintegral S i b h0m (fun y hy => by simp [zero y hy]) mU
  have T1 := chart_lintegral S i b h1m (fun y hy => by simp [gzero y hy]) mU
  have T2 := chart_lintegral S i b h2m (fun y hy => by simp [zero y hy]) mD
  have T3 := chart_lintegral S i b h3m (fun y hy => by simp [zero y hy]) mU
  change ∫⁻ x, ENNReal.ofReal (c / ‖pos x - a‖ * χ (pos x)^2) * ENNReal.ofReal (‖u x‖^2) ∂μ = _ at T0
  rw [T0, T1, T2, T3]
  have mC := (chartTag_preserving S b i).measurable
  have mUC : Measurable fun p : Frozen n × Phys => ENNReal.ofReal (‖u (chartTag S i p)‖^2) := mU.comp mC
  have mDC : Measurable fun p : Frozen n × Phys =>
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i p)‖^2) := mD.comp mC
  let A := fun z : Frozen n => ∫⁻ y, ENNReal.ofReal (2*‖fderiv ℝ χ y‖^2) *
    ENNReal.ofReal (‖u (chartTag S i (z, y))‖^2)
  let B := fun z : Frozen n => ∫⁻ y, ENNReal.ofReal (2*χ y^2) *
    ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i (z, y))‖^2)
  let C := fun z : Frozen n => ∫⁻ y, ENNReal.ofReal (χ y^2) * ENNReal.ofReal (‖u (chartTag S i (z, y))‖^2)
  have mA : Measurable A := ((h1m.comp measurable_snd).mul mUC).lintegral_prod_right'
  have mB : Measurable B := ((h2m.comp measurable_snd).mul mDC).lintegral_prod_right'
  have mCC : Measurable C := ((h3m.comp measurable_snd).mul mUC).lintegral_prod_right'
  have rhs : ENNReal.ofReal (4*δ*c^2) * (∫⁻ z, A z ∂frozenMeasure S n + ∫⁻ z, B z ∂frozenMeasure S n) +
      ENNReal.ofReal (1/(4*δ)) * ∫⁻ z, C z ∂frozenMeasure S n =
      ∫⁻ z, ENNReal.ofReal (4*δ*c^2) * (A z + B z) + ENNReal.ofReal (1/(4*δ)) * C z ∂frozenMeasure S n := by
    have e1 : ∫⁻ z, ENNReal.ofReal (4*δ*c^2) * (A z + B z) + ENNReal.ofReal (1/(4*δ)) * C z
        ∂frozenMeasure S n = (∫⁻ z, ENNReal.ofReal (4*δ*c^2) * (A z + B z) ∂frozenMeasure S n) +
          ∫⁻ z, ENNReal.ofReal (1/(4*δ)) * C z ∂frozenMeasure S n :=
      lintegral_add_left ((mA.add mB).const_mul _) _
    have e2 : ∫⁻ z, ENNReal.ofReal (4*δ*c^2) * (A z + B z) ∂frozenMeasure S n =
        ENNReal.ofReal (4*δ*c^2) * ∫⁻ z, A z + B z ∂frozenMeasure S n :=
      lintegral_const_mul _ (mA.add mB)
    have e3 : ∫⁻ z, A z + B z ∂frozenMeasure S n =
        (∫⁻ z, A z ∂frozenMeasure S n) + ∫⁻ z, B z ∂frozenMeasure S n := lintegral_add_left mA _
    rw [e1, e2, e3, lintegral_const_mul _ mCC]
  change _ ≤ ENNReal.ofReal (4*δ*c^2) * (∫⁻ z, A z ∂frozenMeasure S n + ∫⁻ z, B z ∂frozenMeasure S n) +
      ENNReal.ofReal (1/(4*δ)) * ∫⁻ z, C z ∂frozenMeasure S n
  rw [rhs]
  apply lintegral_mono_ae
  filter_upwards [TaggedHessian.frozen_many_pole_hardy S b i χ smooth compact inside u hu] with z hz
  obtain ⟨hint, hbd⟩ := hz ({()} : Finset Unit) (fun _ => a) (fun _ => c)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hint hbd
  set Uz := fun y => u (chartTag S i (z, y))
  -- the pointwise splitting `V ≤ δ V² + 1/(4δ)`
  have split (y : Phys) : ENNReal.ofReal (c / ‖y - a‖ * χ y^2) * ENNReal.ofReal (‖Uz y‖^2) ≤
      ENNReal.ofReal (δ * ((c / ‖y - a‖)^2 * (χ y^2 * ‖Uz y‖^2))) +
        ENNReal.ofReal (1/(4*δ)) * (ENNReal.ofReal (χ y^2) * ENNReal.ofReal (‖Uz y‖^2)) := by
    have hV : 0 ≤ c / ‖y - a‖ := div_nonneg hc (norm_nonneg _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := amgm_pole (V := c / ‖y - a‖) hδ
    have hm : 0 ≤ χ y^2 * ‖Uz y‖^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h hm]
  have mUz : Measurable fun y => ENNReal.ofReal (χ y^2) * ENNReal.ofReal (‖Uz y‖^2) :=
    h3m.mul (mU.comp (mC.comp (measurable_const.prodMk measurable_id)))
  calc ∫⁻ y, ENNReal.ofReal (c / ‖y - a‖ * χ y^2) * ENNReal.ofReal (‖Uz y‖^2)
      ≤ ∫⁻ y, ENNReal.ofReal (δ * ((c / ‖y - a‖)^2 * (χ y^2 * ‖Uz y‖^2))) +
          ENNReal.ofReal (1/(4*δ)) * (ENNReal.ofReal (χ y^2) * ENNReal.ofReal (‖Uz y‖^2)) :=
        lintegral_mono split
    _ = (∫⁻ y, ENNReal.ofReal (δ * ((c / ‖y - a‖)^2 * (χ y^2 * ‖Uz y‖^2)))) +
          ENNReal.ofReal (1/(4*δ)) * C z := by
        rw [lintegral_add_right _ (mUz.const_mul _), lintegral_const_mul _ mUz]
    _ ≤ ENNReal.ofReal (4*δ*c^2) * (A z + B z) + ENNReal.ofReal (1/(4*δ)) * C z := by
        gcongr
        -- the pole term through frozen Hardy
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul δ)
          (ae_of_all _ fun y => by positivity), integral_const_mul]
        set Gre := fun y : Phys => (WithLp.toLp 2 (fun j => gradient χ y j * Complex.reCLM (Uz y) +
          χ y * Complex.reCLM (hardySectorGradient S u i j (chartTag S i (z, y)))) : Phys)
        set Gim := fun y : Phys => (WithLp.toLp 2 (fun j => gradient χ y j * Complex.imCLM (Uz y) +
          χ y * Complex.imCLM (hardySectorGradient S u i j (chartTag S i (z, y)))) : Phys)
        have i1 : 0 ≤ ∫ y, ‖Gre y‖^2 := integral_nonneg fun _ => sq_nonneg _
        have i2 : 0 ≤ ∫ y, ‖Gim y‖^2 := integral_nonneg fun _ => sq_nonneg _
        have step1 : δ * ∫ y, (c / ‖y - a‖)^2 * (χ y^2 * ‖Uz y‖^2) ≤
            4*δ*c^2 * ((∫ y, ‖Gre y‖^2) + ∫ y, ‖Gim y‖^2) := by
          have := mul_le_mul_of_nonneg_left hbd hδ.le
          calc _ ≤ δ * (4 * c^2 * ((∫ y, ‖Gre y‖^2) + ∫ y, ‖Gim y‖^2)) := this
            _ = _ := by ring
        refine (ENNReal.ofReal_le_ofReal step1).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add i1 i2]
        refine mul_le_mul_right ?_ _
        refine (add_le_add (shell_ofReal_integral_le_lintegral (μ := volume) (f := fun y => ‖Gre y‖^2)
          fun _ => sq_nonneg _)
          (shell_ofReal_integral_le_lintegral (μ := volume) (f := fun y => ‖Gim y‖^2)
            fun _ => sq_nonneg _)).trans ?_
        refine (le_lintegral_add _ _).trans ?_
        have mB' : Measurable fun y => ENNReal.ofReal (2*χ y^2) *
            ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i (z, y))‖^2) :=
          h2m.mul (mD.comp (mC.comp (measurable_const.prodMk measurable_id)))
        change _ ≤ (∫⁻ y, ENNReal.ofReal (2*‖fderiv ℝ χ y‖^2) * ENNReal.ofReal (‖Uz y‖^2)) +
          ∫⁻ y, ENNReal.ofReal (2*χ y^2) *
            ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i (z, y))‖^2)
        rw [← lintegral_add_right _ mB']
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h := frozen_gradient_sq_le χ y (Uz y)
          (fun j => hardySectorGradient S u i j (chartTag S i (z, y)))
        calc _ ≤ _ := h
          _ = _ := by ring


/-! ### Cutoffs -/

/-- A fixed smooth bump of radius `ρ₀/2`, equal to one on the ball of radius
`ρ₀/4`, with a bounded derivative. -/
theorem pole_bump (ρ₀ : ℝ) (hρ : 0 < ρ₀) :
    ∃ (χ₀ : Phys → ℝ) (B : ℝ), 0 ≤ B ∧ ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧
      (∀ y, 0 ≤ χ₀ y ∧ χ₀ y ≤ 1) ∧ (∀ y, ‖y‖ ≤ ρ₀/4 → χ₀ y = 1) ∧
      tsupport χ₀ ⊆ closedBall 0 (ρ₀/2) ∧ ∀ y, ‖fderiv ℝ χ₀ y‖ ≤ B := by
  let f : ContDiffBump (0 : Phys) := ⟨ρ₀/4, ρ₀/2, by positivity, by linarith⟩
  have sm : ContDiff ℝ ∞ f := f.contDiff
  have hc : HasCompactSupport f := f.hasCompactSupport
  have gc : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  obtain ⟨B, hB⟩ := gc.exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  refine ⟨f, max B 0, le_max_right _ _, sm, hc, fun y => ⟨f.nonneg, f.le_one⟩, fun y hy => ?_,
    ?_, fun y => (hB y).trans (le_max_left _ _)⟩
  · exact f.one_of_mem_closedBall (by simpa using hy)
  · rw [f.tsupport_eq]

theorem fderiv_comp_sub' {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (a y : Phys) :
    fderiv ℝ (fun y => χ (y - a)) y = fderiv ℝ χ (y - a) := by
  have hd : DifferentiableAt ℝ χ (y - a) := (hχ.differentiable (by simp)) _
  have h : HasFDerivAt (fun y => χ (y - a)) (fderiv ℝ χ (y - a)) y := by
    have h' := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
    simpa [Function.comp_def] using h'
  exact h.fderiv

/-- The smooth cutoff of the ball: one on `B(z, t)`, supported in
`B̄(z, t + ε)`, with derivative supported in the shell. -/
theorem shell_cutoff (z : Phys) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ χ : Phys → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y, ‖y - z‖ ≤ t → χ y = 1) ∧ (∀ y, χ y ≠ 0 → ‖y - z‖ ≤ t + ε) ∧
      (∀ y, fderiv ℝ χ y ≠ 0 → t ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ t + ε) := by
  let f : ContDiffBump z := ⟨t, t + ε, ht, by linarith⟩
  have sm : ContDiff ℝ ∞ f := f.contDiff
  refine ⟨f, sm, fun y => ⟨f.nonneg, f.le_one⟩, fun y hy => f.one_of_mem_closedBall
    (by simpa [dist_eq_norm] using hy), fun y hy => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · have : y ∈ Function.support f := hy
    rw [f.support_eq] at this
    simpa [dist_eq_norm] using (mem_ball.mp this).le
  · by_contra hlt
    push Not at hlt
    apply hy
    have hev : (f : Phys → ℝ) =ᶠ[nhds y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball z t by simpa [dist_eq_norm] using hlt)]
        with w hw
      exact f.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  · by_contra hlt
    push Not at hlt
    apply hy
    apply fderiv_of_notMem_tsupport
    rw [f.tsupport_eq]
    simpa [dist_eq_norm] using hlt


/-! ### Assembly over the poles -/

private theorem ennreal_combine {p q r s' t' v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s') (ht : 0 ≤ t') (hv : 0 ≤ v) :
    ENNReal.ofReal p * (ENNReal.ofReal q * ENNReal.ofReal r + ENNReal.ofReal s' * ENNReal.ofReal t') +
      ENNReal.ofReal v * ENNReal.ofReal r = ENNReal.ofReal (p * (q * r + s' * t') + v * r) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hp,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hs,
    ENNReal.ofReal_mul hv]

/-- **Hardy for finitely many poles inside a vanishing shell.** The constant
depends only on the chart radius, the bound `m` on the number of poles and
the bound `Z` on the charges. -/
theorem shell_pole_hardy (ρ₀ : ℝ) (hρ : 0 < ρ₀) (m Z : ℝ) (hm : 0 ≤ m) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N), sectorMemH1 S u → ∀ (i : Fin N)
      (z : Phys) (t ε : ℝ), 0 < t → 0 < ε →
      (∀ a : Phys, ∃ b, ball a ρ₀ ⊆ hardyChartRegion S b) →
      (∀ᵐ x ∂fermionConfigMeasure S N, ∀ y : Phys, S.lift id y = (x i).1 → t ≤ ‖y - z‖ →
        ‖y - z‖ ≤ t + ε → u x = 0 ∧ ∀ j, hardySectorGradient S u i j x = 0) →
      ∀ {ι : Type} (J : Finset ι) (a : ι → Phys) (c : ι → ℝ), (J.card : ℝ) ≤ m →
      (∀ k ∈ J, 0 ≤ c k ∧ c k ≤ Z) →
      ∀ T : Cell → ℝ, (∀ y ∈ closedBall z t, T (S.lift id y) ≤ ∑ k ∈ J, c k / ‖y - a k‖) →
      ∫⁻ x, ENNReal.ofReal (‖u x‖^2 * ((radialCoreBall S z t).indicator (fun _ => (1:ℝ)) (x i).1 *
          T (x i).1)) ∂fermionConfigMeasure S N ≤
        ENNReal.ofReal ((1/4) * ∑ j, ∫ x, (radialCoreBall S z t).indicator (fun _ => (1:ℝ)) (x i).1 *
            ‖hardySectorGradient S u i j x‖^2 ∂fermionConfigMeasure S N +
          C * ∫ x, (radialCoreBall S z t).indicator (fun _ => (1:ℝ)) (x i).1 * ‖u x‖^2
            ∂fermionConfigMeasure S N) := by
  obtain ⟨χ₀, B, hB, sm₀, hc₀, r₀, one₀, ts₀, dB⟩ := pole_bump ρ₀ hρ
  set δ : ℝ := 1/(32*(m*Z^2)+1) with hδdef
  have hmZ : 0 ≤ m*Z^2 := by positivity
  have hδ : 0 < δ := by positivity
  have hδm : 8*δ*(m*Z^2) ≤ 1/4 := by
    rw [hδdef]
    have hp : 0 < 32*(m*Z^2)+1 := by positivity
    rw [show 8 * (1 / (32 * (m * Z ^ 2) + 1)) * (m * Z ^ 2) = (8*(m*Z^2)) / (32 * (m * Z ^ 2) + 1) by
      field_simp, div_le_iff₀ hp]
    nlinarith
  refine ⟨m*(8*δ*Z^2*B^2 + 1/(4*δ)) + 4*m*Z/ρ₀, by positivity, ?_⟩
  intro S N u hu i z t ε ht hε chart vanish ι J a c hJ hc T hT
  cases N with
  | zero => exact i.elim0
  | succ n =>
  classical
  choose bk hbk using chart
  obtain ⟨χU, smU, rU, oneU, suppU, dU⟩ := shell_cutoff z ht hε
  set U := radialCoreBall S z t with hUdef
  let μ := fermionConfigMeasure S (n+1)
  let ind := fun x : SectorConfig (n+1) => U.indicator (fun _ => (1:ℝ)) (x i).1
  have mind : Measurable ind :=
    (measurable_const.indicator (measurableSet_radialCoreBall S z t)).comp
      (measurable_fst.comp (measurable_pi_apply i))
  have ind01 (x) : 0 ≤ ind x ∧ ind x ≤ 1 := by
    simp only [ind, Set.indicator]; split_ifs <;> norm_num
  have memU {x : SectorConfig (n+1)} {y : Phys} (hy : S.lift id y = (x i).1) (hyz : ‖y - z‖ ≤ t) :
      ind x = 1 := by
    have : (x i).1 ∈ U := ⟨y, by simpa [dist_eq_norm] using hyz, hy⟩
    simp only [ind, Set.indicator_of_mem this]
  -- cutoffs at the poles
  let χk := fun (k : ι) (y : Phys) => χU y * χ₀ (y - a k)
  have smT (k : ι) : ContDiff ℝ ∞ (fun y => χ₀ (y - a k)) := sm₀.comp (contDiff_id.sub contDiff_const)
  have suppT (k : ι) : tsupport (fun y => χ₀ (y - a k)) ⊆ closedBall (a k) (ρ₀/2) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h1 : y - a k ∈ tsupport χ₀ := subset_tsupport _ hy
    have h2 := ts₀ h1
    simpa [dist_eq_norm] using h2
  have smk (k : ι) : ContDiff ℝ ∞ (χk k) := smU.mul (smT k)
  have cpk (k : ι) : HasCompactSupport (χk k) :=
    HasCompactSupport.mul_left (f := χU) (f' := fun y => χ₀ (y - a k))
      ((isCompact_closedBall (a k) (ρ₀/2)).of_isClosed_subset (isClosed_tsupport _) (suppT k))
  have tsk (k : ι) : tsupport (χk k) ⊆ hardyChartRegion S (bk (a k)) :=
    tsupport_mul_subset_right.trans ((suppT k).trans
      ((closedBall_subset_ball (by linarith)).trans (hbk (a k))))
  have χk01 (k : ι) (y : Phys) : 0 ≤ χk k y ∧ χk k y ≤ 1 :=
    ⟨mul_nonneg (rU y).1 (r₀ _).1, by nlinarith [(rU y).1, (rU y).2, (r₀ (y - a k)).1, (r₀ (y - a k)).2]⟩
  have dχk (k : ι) (y : Phys) : fderiv ℝ (χk k) y =
      χU y • fderiv ℝ χ₀ (y - a k) + χ₀ (y - a k) • fderiv ℝ χU y := by
    rw [show χk k = fun y => χU y * χ₀ (y - a k) from rfl,
      fderiv_fun_mul ((smU.differentiable (by simp)) y) ((smT k).differentiable (by simp) y),
      fderiv_comp_sub' sm₀]
  let pos := fun (k : ι) (x : SectorConfig (n+1)) => hardyChartPosition S (bk (a k)) (x i).1
  have hpos (k : ι) (x : SectorConfig (n+1)) : S.lift id (pos k x) = (x i).1 :=
    lift_hardyChartPosition _ _ _
  -- the integrals
  have iu : Integrable (fun x : SectorConfig (n+1) => ‖u x‖^2) μ :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have ig (j : Fin 3) : Integrable (fun x : SectorConfig (n+1) => ‖hardySectorGradient S u i j x‖^2) μ :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have iind {f : SectorConfig (n+1) → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
      Integrable (fun x => ind x * f x) μ := by
    refine hf.mono' (mind.aestronglyMeasurable.mul hf.1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind01 x).1 (hf0 x))]
    exact mul_le_of_le_one_left (hf0 x) (ind01 x).2
  set Iu := ∫ x, ind x * ‖u x‖^2 ∂μ with hIu
  set Id := ∫ x, ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2 ∂μ with hId
  have Iu0 : 0 ≤ Iu := integral_nonneg fun x => mul_nonneg (ind01 x).1 (sq_nonneg _)
  have Id0 : 0 ≤ Id := integral_nonneg fun x => mul_nonneg (ind01 x).1
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have iU := iind iu (fun _ => sq_nonneg _)
  have iD : Integrable (fun x => ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2) μ :=
    iind (f := fun x => ∑ j, ‖hardySectorGradient S u i j x‖^2)
      (integrable_finsetSum Finset.univ fun j _ => ig j)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have eIu : ∫⁻ x, ENNReal.ofReal (ind x * ‖u x‖^2) ∂μ = ENNReal.ofReal Iu :=
    (ofReal_integral_eq_lintegral_ofReal iU (ae_of_all _ fun x => mul_nonneg (ind01 x).1 (sq_nonneg _))).symm
  have eId : ∫⁻ x, ENNReal.ofReal (ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2) ∂μ = ENNReal.ofReal Id :=
    (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun x => mul_nonneg (ind01 x).1
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))).symm
  have IdSum : Id = ∑ j, ∫ x, ind x * ‖hardySectorGradient S u i j x‖^2 ∂μ := by
    rw [hId, ← integral_finsetSum _ fun j _ => iind (ig j) (fun _ => sq_nonneg _)]
    simp_rw [Finset.mul_sum]
  -- the per-pole bound with the shell estimates
  have pole (k : ι) (hk : k ∈ J) :
      ∫⁻ x, ENNReal.ofReal (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) * ENNReal.ofReal (‖u x‖^2) ∂μ ≤
        ENNReal.ofReal (4*δ*c k^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu) := by
    have hck := (hc k hk).1
    refine (pole_chart_bound S u hu i (bk (a k)) (χk k) (smk k) (cpk k) (tsk k) (a k) hck hδ).trans ?_
    have good : ∀ᵐ x ∂μ,
        ENNReal.ofReal (2*‖fderiv ℝ (χk k) (pos k x)‖^2) * ENNReal.ofReal (‖u x‖^2) ≤
          ENNReal.ofReal (2*B^2) * ENNReal.ofReal (ind x * ‖u x‖^2) ∧
        ENNReal.ofReal (2*χk k (pos k x)^2) * ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2) ∧
        ENNReal.ofReal (χk k (pos k x)^2) * ENNReal.ofReal (‖u x‖^2) ≤
          ENNReal.ofReal (ind x * ‖u x‖^2) := by
      filter_upwards [vanish] with x hx
      set y := pos k x
      have hy := hpos k x
      have shell (h1 : t < ‖y - z‖) (h2 : ‖y - z‖ ≤ t + ε) :=
        hx y hy h1.le h2
      have w0 : 0 ≤ ‖u x‖^2 := sq_nonneg _
      have g0 : 0 ≤ ∑ j, ‖hardySectorGradient S u i j x‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      -- where the cutoff is nonzero, either the electron is inside or the vector vanishes
      have inside_or (hne : χU y ≠ 0) : ind x = 1 ∨ (u x = 0 ∧ ∀ j, hardySectorGradient S u i j x = 0) := by
        by_cases hyz : ‖y - z‖ ≤ t
        · exact Or.inl (memU hy hyz)
        · exact Or.inr (shell (lt_of_not_ge hyz) (suppU y hne))
      refine ⟨?_, ?_, ?_⟩
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hu0 : u x = 0
        · simp [hu0]
        have hdU : fderiv ℝ χU y = 0 := by
          by_contra hne
          exact hu0 (hx y hy (dU y hne).1 (dU y hne).2).1
        have hn : ‖fderiv ℝ (χk k) y‖ ≤ χU y * B := by
          rw [dχk, hdU, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rU y).1]
          exact mul_le_mul_of_nonneg_left (dB _) (rU y).1
        by_cases hχ : χU y = 0
        · rw [hχ, zero_mul] at hn
          have : ‖fderiv ℝ (χk k) y‖ = 0 := le_antisymm hn (norm_nonneg _)
          rw [this]; norm_num; exact mul_nonneg (by positivity) (mul_nonneg (ind01 x).1 w0)
        rcases inside_or hχ with h1 | h1
        · rw [h1, one_mul]
          have hn' : ‖fderiv ℝ (χk k) y‖ ≤ B := hn.trans (mul_le_of_le_one_left hB (rU y).2)
          have := pow_le_pow_left₀ (norm_nonneg _) hn' 2
          nlinarith
        · exact absurd h1.1 hu0
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hχ : χU y = 0
        · have : χk k y = 0 := by simp [χk, hχ]
          rw [this]; simp; exact mul_nonneg (ind01 x).1 g0
        rcases inside_or hχ with h1 | h1
        · rw [h1, one_mul]
          have h2 : χk k y ^ 2 ≤ 1 := pow_le_one₀ (χk01 k y).1 (χk01 k y).2
          nlinarith
        · have : ∑ j, ‖hardySectorGradient S u i j x‖^2 = 0 := by simp [h1.2]
          rw [this]; simp
      · rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hχ : χU y = 0
        · have : χk k y = 0 := by simp [χk, hχ]
          rw [this]; simp; exact mul_nonneg (ind01 x).1 w0
        rcases inside_or hχ with h1 | h1
        · rw [h1, one_mul]
          have h2 : χk k y ^ 2 ≤ 1 := pow_le_one₀ (χk01 k y).1 (χk01 k y).2
          nlinarith
        · rw [h1.1]; simp
    have mU' : Measurable fun x : SectorConfig (n+1) => ENNReal.ofReal (ind x * ‖u x‖^2) :=
      (mind.mul ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2)).ennreal_ofReal
    have mD' : Measurable fun x : SectorConfig (n+1) =>
        ENNReal.ofReal (ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2) :=
      (mind.mul (Finset.measurable_sum _ fun j _ =>
        (Lp.stronglyMeasurable (hardySectorGradient S u i j)).measurable.norm.pow_const 2)).ennreal_ofReal
    calc _ ≤ ENNReal.ofReal (4*δ*c k^2) *
          ((∫⁻ x, ENNReal.ofReal (2*B^2) * ENNReal.ofReal (ind x * ‖u x‖^2) ∂μ) +
            ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal (ind x * ∑ j, ‖hardySectorGradient S u i j x‖^2) ∂μ) +
          ENNReal.ofReal (1/(4*δ)) * ∫⁻ x, ENNReal.ofReal (ind x * ‖u x‖^2) ∂μ := by
          refine add_le_add (mul_le_mul_right (add_le_add ?_ ?_) _) (mul_le_mul_right ?_ _)
          · exact lintegral_mono_ae (good.mono fun x hx => hx.1)
          · exact lintegral_mono_ae (good.mono fun x hx => hx.2.1)
          · exact lintegral_mono_ae (good.mono fun x hx => hx.2.2)
      _ = ENNReal.ofReal (4*δ*c k^2) * (ENNReal.ofReal (2*B^2) * ENNReal.ofReal Iu +
            ENNReal.ofReal 2 * ENNReal.ofReal Id) + ENNReal.ofReal (1/(4*δ)) * ENNReal.ofReal Iu := by
          rw [lintegral_const_mul _ mU', lintegral_const_mul _ mD', eIu, eId]
      _ = _ := by
          rw [ennreal_combine (by positivity) (by positivity) Iu0 (by norm_num) Id0 (by positivity)]
  -- the pointwise cover of the field by the poles
  have cover (x : SectorConfig (n+1)) :
      ENNReal.ofReal (‖u x‖^2 * (ind x * T (x i).1)) ≤
        ∑ k ∈ J, ENNReal.ofReal (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) * ENNReal.ofReal (‖u x‖^2) +
          ENNReal.ofReal (4*m*Z/ρ₀ * (ind x * ‖u x‖^2)) := by
    by_cases hx : (x i).1 ∈ U
    swap
    · simp [ind, Set.indicator_of_notMem hx]
    obtain ⟨y₀, hy₀, hproj⟩ := hx
    have hy₀' : S.lift id y₀ = (x i).1 := hproj
    have hyz : ‖y₀ - z‖ ≤ t := by simpa [dist_eq_norm] using hy₀
    have h1 : ind x = 1 := memU hy₀' hyz
    rw [h1, one_mul, one_mul]
    have each (k : ι) (hk : k ∈ J) : c k / ‖y₀ - a k‖ ≤
        c k / ‖pos k x - a k‖ * χk k (pos k x)^2 + 4 * c k / ρ₀ := by
      have hck := (hc k hk).1
      by_cases hnear : ‖y₀ - a k‖ ≤ ρ₀/4
      · have hin : y₀ ∈ hardyChartRegion S (bk (a k)) :=
          hbk (a k) (by rw [mem_ball, dist_eq_norm]; linarith)
        have hp : pos k x = y₀ := by
          change hardyChartPosition S (bk (a k)) (x i).1 = y₀
          rw [← hy₀', hardyChartPosition_of_mem S _ hin]
        rw [hp]
        have : χk k y₀ = 1 := by simp [χk, oneU y₀ hyz, one₀ _ hnear]
        rw [this]
        have : 0 ≤ 4 * c k / ρ₀ := by positivity
        linarith
      · push Not at hnear
        have hpos' : 0 < ‖y₀ - a k‖ := by linarith [show 0 < ρ₀/4 by positivity]
        have t1 : c k / ‖y₀ - a k‖ ≤ c k / (ρ₀/4) := div_le_div_of_nonneg_left hck (by positivity) hnear.le
        have t2 : 0 ≤ c k / ‖pos k x - a k‖ * χk k (pos k x)^2 :=
          mul_nonneg (div_nonneg hck (norm_nonneg _)) (sq_nonneg _)
        have : c k / (ρ₀/4) = 4 * c k / ρ₀ := by field_simp
        linarith
    have sumc : ∑ k ∈ J, 4 * c k / ρ₀ ≤ 4*m*Z/ρ₀ := by
      have h := Finset.sum_le_card_nsmul J (fun k => 4 * c k / ρ₀) (4*Z/ρ₀)
        (fun k hk => by have := (hc k hk).2; gcongr)
      rw [nsmul_eq_mul] at h
      refine h.trans ?_
      have : (J.card : ℝ) * (4*Z/ρ₀) ≤ m * (4*Z/ρ₀) := mul_le_mul_of_nonneg_right hJ (by positivity)
      linarith [show m * (4*Z/ρ₀) = 4*m*Z/ρ₀ by ring]
    have real : ‖u x‖^2 * T (x i).1 ≤
        ∑ k ∈ J, (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) * ‖u x‖^2 + 4*m*Z/ρ₀ * ‖u x‖^2 := by
      have hT' := hT y₀ hy₀
      rw [hy₀'] at hT'
      have hs : ∑ k ∈ J, c k / ‖y₀ - a k‖ ≤
          ∑ k ∈ J, c k / ‖pos k x - a k‖ * χk k (pos k x)^2 + 4*m*Z/ρ₀ := by
        refine (Finset.sum_le_sum each).trans ?_
        rw [Finset.sum_add_distrib]; linarith
      have := mul_le_mul_of_nonneg_left (hT'.trans hs) (sq_nonneg ‖u x‖)
      rw [mul_add, Finset.mul_sum] at this
      convert this using 2
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    refine (ENNReal.ofReal_le_ofReal real).trans ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k hk => mul_nonneg (mul_nonneg
      (div_nonneg (hc k hk).1 (norm_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun k hk => mul_nonneg (mul_nonneg
      (div_nonneg (hc k hk).1 (norm_nonneg _)) (sq_nonneg _)) (sq_nonneg _))]
    gcongr with k hk
    exact (ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hc k hk).1 (norm_nonneg _)) (sq_nonneg _))).le
  -- integrate the cover
  have mF (k : ι) : Measurable fun x : SectorConfig (n+1) =>
      ENNReal.ofReal (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) * ENNReal.ofReal (‖u x‖^2) := by
    have mp : Measurable (pos k) := (measurePreserving_hardyChartPosition S (bk (a k))).measurable.comp
      (measurable_fst.comp (measurable_pi_apply i))
    have mV : Measurable fun y : Phys => c k / ‖y - a k‖ * χk k y^2 :=
      (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).mul
        ((smk k).continuous.measurable.pow_const 2)
    exact (mV.comp mp).ennreal_ofReal.mul
      ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (‖u x‖^2 * (ind x * T (x i).1)) ∂μ
      ≤ ∫⁻ x, (∑ k ∈ J, ENNReal.ofReal (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) *
          ENNReal.ofReal (‖u x‖^2)) + ENNReal.ofReal (4*m*Z/ρ₀ * (ind x * ‖u x‖^2)) ∂μ :=
        lintegral_mono cover
    _ = (∑ k ∈ J, ∫⁻ x, ENNReal.ofReal (c k / ‖pos k x - a k‖ * χk k (pos k x)^2) *
          ENNReal.ofReal (‖u x‖^2) ∂μ) + ENNReal.ofReal (4*m*Z/ρ₀ * Iu) := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun k _ => mF k), lintegral_finsetSum _ fun k _ => mF k]
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal (iU.const_mul _)
          (ae_of_all _ fun x => mul_nonneg (by positivity) (mul_nonneg (ind01 x).1 (sq_nonneg _))),
          integral_const_mul]
    _ ≤ (∑ k ∈ J, ENNReal.ofReal (4*δ*c k^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu)) +
          ENNReal.ofReal (4*m*Z/ρ₀ * Iu) := by
        gcongr with k hk
        exact pole k hk
    _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => by positivity),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun k hk => by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← IdSum]
        have bound : ∑ k ∈ J, (4*δ*c k^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu) ≤
            m * (4*δ*Z^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu) := by
          have h := Finset.sum_le_card_nsmul J (fun k => 4*δ*c k^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu)
            (4*δ*Z^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu) (fun k hk => by
              have hc2 : c k^2 ≤ Z^2 := pow_le_pow_left₀ (hc k hk).1 (hc k hk).2 2
              gcongr)
          rw [nsmul_eq_mul] at h
          exact h.trans (mul_le_mul_of_nonneg_right hJ (by positivity))
        have e : m * (4*δ*Z^2 * (2*B^2 * Iu + 2 * Id) + 1/(4*δ) * Iu) =
            (8*δ*(m*Z^2)) * Id + m*(8*δ*Z^2*B^2 + 1/(4*δ)) * Iu := by ring
        have h2 : (8*δ*(m*Z^2)) * Id ≤ 1/4 * Id := mul_le_mul_of_nonneg_right hδm Id0
        nlinarith

end ThermalCrystals.PhysicalBoundary
