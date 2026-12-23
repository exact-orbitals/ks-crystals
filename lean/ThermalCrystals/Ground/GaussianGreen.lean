module

public import ThermalCrystals.Ground.GaussianMassCalculus
public import ThermalCrystals.Uniqueness.FourierModesCartesian
public import ThermalCrystals.LowerBoundOfAverages

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Complex
open scoped ENNReal Real InnerProductSpace

namespace ThermalCrystals.Ground

/-! ## Fourier transform of the Gaussian kernel and of its Laplacian -/

/-- The constant `(2π)^{3/2}` of the three-dimensional Gaussian integral. -/
def gaussConst : ℝ := (2 * π) ^ (3 / 2 : ℝ)

theorem gaussConst_pos : 0 < gaussConst := by unfold gaussConst; positivity

private theorem gauss_cexp (r : ℝ) (ξ x : Phys) :
    (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      cexp (-((1 / (2 * r ^ 2) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + (-I) * (⟪ξ, x⟫_ℝ : ℂ)) := by
  rw [gaussKernel, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integrable_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    Integrable (fun x : Phys => (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
  simp_rw [gauss_cexp]
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by rw [Complex.ofReal_re]; positivity) (-I) ξ

/-- **Gaussian Fourier transform.** `∫ k_r(x) e^{-i ξ·x} dx = (2π)^{3/2} r³ e^{-r²|ξ|²/2}`. -/
theorem integral_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    ∫ x : Phys, (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
  simp_rw [gauss_cexp]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by rw [Complex.ofReal_re]; positivity) (-I) ξ, finrank_euclideanSpace,
    Fintype.card_fin]
  have hb : (π : ℂ) / ((1 / (2 * r ^ 2) : ℝ) : ℂ) = ((2 * π * r ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hpow : ((2 * π * r ^ 2 : ℝ) : ℂ) ^ (((3 : ℕ) : ℂ) / 2) =
      ((gaussConst * r ^ 3 : ℝ) : ℂ) := by
    rw [show (((3 : ℕ) : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [gaussConst, Real.mul_rpow (by positivity) (by positivity),
      show (r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num]
  rw [hb, hpow, Complex.ofReal_mul _ (Real.exp _), Complex.ofReal_exp]
  congr 2
  push_cast
  rw [neg_sq, Complex.I_sq]
  field_simp
  ring

theorem integrable_gaussKernel {r : ℝ} (hr : 0 < r) : Integrable (fun x : Phys => gaussKernel r x) := by
  have h := (integrable_gauss_fourier hr (0 : Phys)).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Real.norm_eq_abs, abs_of_pos (gaussKernel_pos r x)]

private theorem norm_phase (ξ x : Phys) : ‖cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Differentiation of the Gaussian Fourier transform in the radius, under the integral. -/
theorem hasDerivAt_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    HasDerivAt (fun s => ∫ x : Phys, (gaussKernel s x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)))
      (∫ x : Phys, ((‖x‖ ^ 2 / r ^ 3 * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) r := by
  have hmeas (t : ℝ) : AEStronglyMeasurable
      (fun x : Phys => (gaussKernel t x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussKernel
    fun_prop
  have hmeas' : AEStronglyMeasurable
      (fun x : Phys => ((‖x‖ ^ 2 / r ^ 3 * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussKernel
    fun_prop
  have hbound : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      ‖((‖x‖ ^ 2 / s ^ 3 * gaussKernel s x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤
        (8 / r) * gaussKernel (4 * r) x := by
    refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real]
    exact norm_gaussKernel_deriv_le hr hs x
  have hdiff : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      HasDerivAt (fun t => (gaussKernel t x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)))
        (((‖x‖ ^ 2 / s ^ 3 * gaussKernel s x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) s := by
    refine ae_of_all _ fun x s hs => ?_
    exact (hasDerivAt_gaussKernel x (by linarith [hs.1])).ofReal_comp.mul_const _
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => (gaussKernel t x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)))
    (F' := fun (t : ℝ) (x : Phys) => ((‖x‖ ^ 2 / t ^ 3 * gaussKernel t x : ℝ) : ℂ) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)))
    (x₀ := r) (s := Ioo (r / 2) (2 * r)) (bound := fun x : Phys => (8 / r) * gaussKernel (4 * r) x)
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall hmeas)
    (integrable_gauss_fourier hr ξ) hmeas' hbound
    ((integrable_gaussKernel (by positivity)).const_mul (8 / r)) hdiff
  exact hD.2

/-- **Radial moment.** `∫ (|x|²/r³) k_r(x) e^{-i ξ·x} dx = (2π)^{3/2} (3r² - r⁴|ξ|²) e^{-r²|ξ|²/2}`.
-/
theorem integral_moment_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    ∫ x : Phys, ((‖x‖ ^ 2 / r ^ 3 * gaussKernel r x : ℝ) : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((gaussConst * (3 * r ^ 2 - r ^ 4 * ‖ξ‖ ^ 2) * Real.exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
  set a := ‖ξ‖ ^ 2
  have hF : HasDerivAt (fun s : ℝ => ((gaussConst * s ^ 3 * Real.exp (-(s ^ 2 * a) / 2) : ℝ) : ℂ))
      (((gaussConst * (3 * r ^ 2 - r ^ 4 * a) * Real.exp (-(r ^ 2 * a) / 2) : ℝ) : ℂ)) r := by
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 * a) / 2) (-(2 * r * a) / 2) r := by
      have := ((hasDerivAt_pow 2 r).mul_const a).neg.div_const 2
      convert this using 1
      push_cast
      ring
    have h2 := ((hasDerivAt_pow 3 r).const_mul gaussConst).mul h1.exp
    have h3 := h2.ofReal_comp
    convert h3 using 1
    push_cast
    ring
  have hev : (fun s => ∫ x : Phys, (gaussKernel s x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) =ᶠ[nhds r]
      fun s : ℝ => ((gaussConst * s ^ 3 * Real.exp (-(s ^ 2 * a) / 2) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact integral_gauss_fourier hs ξ
  exact (hasDerivAt_gauss_fourier hr ξ).unique (hF.congr_of_eventuallyEq hev)

/-- **Fourier transform of the Gaussian Laplacian.** With `Δk_r = (|x|²/r⁴ - 3/r²) k_r`,
`∫ Δk_r(x) e^{-i ξ·x} dx = -|ξ|² ∫ k_r(x) e^{-i ξ·x} dx`. -/
theorem integral_lap_gauss_fourier {r : ℝ} (hr : 0 < r) (ξ : Phys) :
    ∫ x : Phys, (((‖x‖ ^ 2 / r ^ 4 - 3 / r ^ 2) * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * ∫ x : Phys, (gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  have hsplit : ∀ x : Phys, (((‖x‖ ^ 2 / r ^ 4 - 3 / r ^ 2) * gaussKernel r x : ℝ) : ℂ) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((1 / r : ℝ) : ℂ) * (((‖x‖ ^ 2 / r ^ 3 * gaussKernel r x : ℝ) : ℂ) *
        cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) -
      ((3 / r ^ 2 : ℝ) : ℂ) * ((gaussKernel r x : ℂ) * cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
    intro x
    have hr0 : r ≠ 0 := hr.ne'
    push_cast
    field_simp
  have hint' : Integrable (fun x : Phys => ((‖x‖ ^ 2 / r ^ 3 * gaussKernel r x : ℝ) : ℂ) *
      cexp (-I * (⟪ξ, x⟫_ℝ : ℂ))) := by
    refine ((integrable_gaussKernel (r := 4 * r) (by positivity)).const_mul (8 / r)).mono' ?_
      (ae_of_all _ fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold gaussKernel
      fun_prop
    · rw [norm_mul, norm_phase, mul_one, Complex.norm_real]
      exact norm_gaussKernel_deriv_le hr ⟨by linarith, by linarith⟩ x
  simp_rw [hsplit]
  rw [integral_sub (hint'.const_mul _) ((integrable_gauss_fourier hr ξ).const_mul _),
    integral_const_mul, integral_const_mul, integral_moment_gauss_fourier hr ξ,
    integral_gauss_fourier hr ξ]
  have hr0 : r ≠ 0 := hr.ne'
  push_cast
  field_simp
  ring

/-! ## Periodic lifts against Gaussian weights -/

section Lift

variable (L : Lattice)

/-- The lattice tiles cover physical space. -/
theorem iUnion_cellImage : (⋃ m : Fin 3 → ℤ, fromCoord L '' cellCube m) = univ := by
  ext y
  simp only [mem_univ, mem_iUnion, iff_true]
  refine ⟨fun i => ⌈toCoord L y i⌉ - 1, toCoord L y, fun i => ?_, fromCoord_toCoord L y⟩
  have h1 : toCoord L y i ≤ (⌈toCoord L y i⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌈toCoord L y i⌉ : ℝ) - 1 < toCoord L y i := by
    linarith [Int.ceil_lt_add_one (toCoord L y i)]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Almost-everywhere equal cell functions have almost-everywhere equal periodic lifts. -/
theorem ae_lift_congr {β : Type*} {u v : Cell → β} (h : u =ᵐ[μcell] v) :
    ∀ᵐ y : Phys, L.lift u y = L.lift v y := by
  have hq (m : Fin 3 → ℤ) : QuasiMeasurePreserving (L.lift (id : Cell → Cell))
      (volume.restrict (fromCoord L '' cellCube m)) μcell := by
    refine ⟨(measurable_liftId L).aemeasurable, ?_⟩
    rw [map_liftId_restrict_cellImage]
    exact Measure.smul_absolutelyContinuous
  have hall := (ae_restrict_iUnion_iff (μ := (volume : Measure Phys))
    (fun m : Fin 3 → ℤ => fromCoord L '' cellCube m) (fun y => L.lift u y = L.lift v y)).2
    fun m => (hq m).ae_eq_comp h
  rwa [iUnion_cellImage L, Measure.restrict_univ] at hall

/-- Lattice-sum bound: a shifted Gaussian against a periodic lift is controlled by the cell
integral. -/
theorem lintegral_gauss_lift_le (c : Phys) {r : ℝ} (hr : 0 < r) {F : Cell → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y : Phys, ENNReal.ofReal (gaussKernel r (y - c)) * F (L.lift id y) ≤
      (∑' m, ENNReal.ofReal (gaussCellMajorant L c r m)) *
        (ENNReal.ofReal |L.A.det| * ∫⁻ θ, F θ ∂μcell) := by
  rw [← setLIntegral_univ, ← iUnion_cellImage L,
    lintegral_iUnion (fun m => measurableSet_cellImage L m) (pairwiseDisjoint_cellImage L),
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum (fun m => ?_)
  calc
    (∫⁻ y in fromCoord L '' cellCube m, ENNReal.ofReal (gaussKernel r (y - c)) * F (L.lift id y)) ≤
        ∫⁻ y in fromCoord L '' cellCube m, ENNReal.ofReal (gaussCellMajorant L c r m) *
          F (L.lift id y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_cellImage L m)] with y hy
      gcongr
      exact gaussKernel_le_gaussCellMajorant L c hr m hy
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_lift_cellImage L m hF]

/-- The finite constant of the lattice-sum bound. -/
def gaussLiftConst (c : Phys) (r : ℝ) : ℝ :=
  (∑' m, gaussCellMajorant L c r m) * |L.A.det|

private theorem lintegral_gauss_dom_le (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {f : Phys → ℂ} (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) {h : Cell → ℂ}
    (hh : StronglyMeasurable h) :
    ∫⁻ y : Phys, ‖f y * L.lift h y‖ₑ ≤
      ENNReal.ofReal B * ((∑' m, ENNReal.ofReal (gaussCellMajorant L c r m)) *
        (ENNReal.ofReal |L.A.det| * ∫⁻ θ, ‖h θ‖ₑ ∂μcell)) := by
  calc
    ∫⁻ y : Phys, ‖f y * L.lift h y‖ₑ ≤
        ∫⁻ y : Phys, ENNReal.ofReal B * (ENNReal.ofReal (gaussKernel r (y - c)) *
          ‖h (L.lift id y)‖ₑ) := by
      refine lintegral_mono fun y => ?_
      rw [eNorm_mul]
      change ‖f y‖ₑ * ‖h (L.lift id y)‖ₑ ≤ _
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb y)
    _ = ENNReal.ofReal B * ∫⁻ y : Phys, ENNReal.ofReal (gaussKernel r (y - c)) *
          ‖h (L.lift id y)‖ₑ := by
      refine lintegral_const_mul _ ?_
      exact (ENNReal.measurable_ofReal.comp (by unfold gaussKernel; fun_prop)).mul
        (hh.measurable.eNorm.comp (measurable_liftId L))
    _ ≤ _ := by
      gcongr
      exact lintegral_gauss_lift_le L c hr hh.measurable.eNorm

private theorem lintegral_mk_eq {h : Cell → ℂ} (hh : AEStronglyMeasurable h μcell) :
    ∫⁻ θ, ‖hh.mk h θ‖ₑ ∂μcell = ∫⁻ θ, ‖h θ‖ₑ ∂μcell :=
  lintegral_congr_ae (hh.ae_eq_mk.mono fun θ hθ => by simp only [hθ])

private theorem lift_mk_ae {h : Cell → ℂ} (hh : AEStronglyMeasurable h μcell) (f : Phys → ℂ) :
    (fun y => f y * L.lift (hh.mk h) y) =ᵐ[volume] fun y => f y * L.lift h y := by
  filter_upwards [ae_lift_congr L hh.ae_eq_mk] with y hy
  rw [hy]

private theorem integrable_gauss_lift_of_sm (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {f : Phys → ℂ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) {h : Cell → ℂ} (hs : StronglyMeasurable h)
    (hfin : ∫⁻ θ, ‖h θ‖ₑ ∂μcell < ∞) :
    Integrable (fun y => f y * L.lift h y) volume := by
  refine ⟨hf.mul (hs.comp_measurable (measurable_liftId L)).aestronglyMeasurable, ?_⟩
  refine (lintegral_gauss_dom_le L c hr hB hb hs).trans_lt ?_
  have hsum : (∑' m, ENNReal.ofReal (gaussCellMajorant L c r m)) < ∞ :=
    (summable_gaussCellMajorant L c hr).tsum_ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hsum (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))

/-- A Gaussian-dominated weight against the periodic lift of an integrable cell function is
integrable on physical space. -/
theorem integrable_gauss_lift (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {f : Phys → ℂ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c))
    {h : Cell → ℂ} (hh : Integrable h μcell) :
    Integrable (fun y => f y * L.lift h y) volume :=
  (integrable_gauss_lift_of_sm L c hr hB hf hb hh.1.stronglyMeasurable_mk
    ((lintegral_mk_eq hh.1).trans_lt hh.2)).congr (lift_mk_ae L hh.1 f)

/-- The norm bound behind the continuity of `h ↦ ∫ f · lift h` on `L¹` of the cell. -/
theorem norm_integral_gauss_lift_le (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {f : Phys → ℂ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) {h : Cell → ℂ} (hh : Integrable h μcell) :
    ‖∫ y, f y * L.lift h y‖ ≤ B * gaussLiftConst L c r * ∫ θ, ‖h θ‖ ∂μcell := by
  have hs : StronglyMeasurable (hh.1.mk h) := hh.1.stronglyMeasurable_mk
  have hfin : ∫⁻ θ, ‖hh.1.mk h θ‖ₑ ∂μcell < ∞ := (lintegral_mk_eq hh.1).trans_lt hh.2
  have hint := integrable_gauss_lift_of_sm L c hr hB hf hb hs hfin
  rw [← integral_congr_ae (lift_mk_ae L hh.1 f),
    ← integral_congr_ae (hh.1.ae_eq_mk.mono fun θ hθ => by simp only [hθ] :
      (fun θ => ‖hh.1.mk h θ‖) =ᵐ[μcell] fun θ => ‖h θ‖)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hint.1, integral_norm_eq_lintegral_eNorm hs.aestronglyMeasurable]
  have hsum := summable_gaussCellMajorant L c hr
  have hmaj0 : ∀ m, 0 ≤ gaussCellMajorant L c r m := fun m => by
    unfold gaussCellMajorant; positivity
  have hle := lintegral_gauss_dom_le L c hr hB hb hs
  rw [← ENNReal.ofReal_tsum_of_nonneg hmaj0 hsum] at hle
  have hfin' : ENNReal.ofReal B * (ENNReal.ofReal (∑' m, gaussCellMajorant L c r m) *
      (ENNReal.ofReal |L.A.det| * ∫⁻ θ, ‖hh.1.mk h θ‖ₑ ∂μcell)) ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))).ne
  refine (ENNReal.toReal_mono hfin' hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (tsum_nonneg hmaj0),
    ENNReal.toReal_ofReal (abs_nonneg _), gaussLiftConst]
  ring

/-- Fourier coefficients of a physical weight `f` read through the periodic lift:
`f̃(n) = ∫ f(y) e_{-n}(y) dy`. -/
def liftCoeff (f : Phys → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∫ y, f y * L.lift (fun θ => UnitAddTorus.mFourier (-n) θ) y

private theorem integrable_mode_L1 (n : Fin 3 → ℤ) (u : Lp ℂ 1 μcell) :
    Integrable (fun θ => UnitAddTorus.mFourier n θ * u θ) μcell :=
  (L1.integrable_coeFn u).bdd_mul (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
    (ae_of_all _ (UnitAddTorus.mFourier n).norm_coe_le_norm)

/-- The integral against a Fourier mode as a linear functional on cell L¹. -/
private def modeLin (n : Fin 3 → ℤ) : Lp ℂ 1 μcell →ₗ[ℂ] ℂ where
  toFun u := ∫ θ, UnitAddTorus.mFourier n θ * u θ ∂μcell
  map_add' u v := by
    refine (integral_congr_ae ?_).trans
      (integral_add (integrable_mode_L1 n u) (integrable_mode_L1 n v))
    filter_upwards [Lp.coeFn_add u v] with θ hθ
    rw [hθ, Pi.add_apply, mul_add]
  map_smul' a u := by
    refine (integral_congr_ae ?_).trans (integral_const_mul a _)
    filter_upwards [Lp.coeFn_smul a u] with θ hθ
    rw [hθ, Pi.smul_apply, smul_eq_mul]
    ring

/-- Pairing with one Fourier mode, as a continuous functional on `L¹` of the cell. -/
private def modeCLM (n : Fin 3 → ℤ) : Lp ℂ 1 μcell →L[ℂ] ℂ :=
  (modeLin n).mkContinuous 1 fun u => by
    change ‖∫ θ, UnitAddTorus.mFourier n θ * u θ ∂μcell‖ ≤ 1 * ‖u‖
    rw [one_mul, L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (L1.integrable_coeFn u).norm (ae_of_all _ fun θ => ?_))
    change ‖UnitAddTorus.mFourier n θ * u θ‖ ≤ ‖u θ‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (((UnitAddTorus.mFourier n).norm_coe_le_norm θ).trans (le_of_eq UnitAddTorus.mFourier_norm))

private theorem modeCLM_apply (n : Fin 3 → ℤ) (u : Lp ℂ 1 μcell) :
    modeCLM n u = ∫ θ, UnitAddTorus.mFourier n θ * u θ ∂μcell := rfl

private theorem integrable_L1_μcell (u : Lp ℂ 1 μcell) : Integrable (⇑u) μcell :=
  L1.integrable_coeFn u

/-- The integral against a physically lifted cell function, as a linear functional. -/
private def liftLin (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {f : Phys → ℂ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) :
    Lp ℂ 1 μcell →ₗ[ℂ] ℂ where
  toFun u := ∫ y, f y * L.lift (⇑u) y
  map_add' u v := by
    refine (integral_congr_ae ?_).trans
      (integral_add (integrable_gauss_lift L c hr hB hf hb (integrable_L1_μcell u))
        (integrable_gauss_lift L c hr hB hf hb (integrable_L1_μcell v)))
    filter_upwards [ae_lift_congr L ((Lp.coeFn_add u v))] with y hy
    rw [hy]
    change f y * (u (L.lift id y) + v (L.lift id y)) = f y * u (L.lift id y) + f y * v (L.lift id y)
    ring
  map_smul' a u := by
    refine (integral_congr_ae ?_).trans (integral_const_mul a _)
    filter_upwards [ae_lift_congr L ((Lp.coeFn_smul a u))] with y hy
    rw [hy]
    change f y * (a • u (L.lift id y)) = a * (f y * u (L.lift id y))
    rw [smul_eq_mul]
    ring

/-- The continuous form of the Gaussian-dominated lift functional on cell L¹. -/
private def liftCLM (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {f : Phys → ℂ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) :
    Lp ℂ 1 μcell →L[ℂ] ℂ :=
  (liftLin L c hr hB hf hb).mkContinuous (B * gaussLiftConst L c r) fun u => by
    change ‖∫ y, f y * L.lift (⇑u) y‖ ≤ _
    rw [L1.norm_eq_integral_norm]
    exact norm_integral_gauss_lift_le L c hr hB hf hb (integrable_L1_μcell u)

private theorem liftCLM_apply (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {f : Phys → ℂ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c))
    (u : Lp ℂ 1 μcell) :
    liftCLM L c hr hB hf hb u = ∫ y, f y * L.lift (⇑u) y := rfl

private theorem integral_mode_mul_mode (n k : Fin 3 → ℤ) :
    ∫ θ, UnitAddTorus.mFourier n θ * UnitAddTorus.mFourier k θ ∂μcell =
      if n = -k then 1 else 0 := by
  have h := coeff_mFourier k (-n)
  rw [coeff, neg_neg] at h
  rw [h]
  by_cases hn : n = -k
  · simp [hn]
  · have : ¬ -n = k := fun e => hn (by rw [← e, neg_neg])
    simp [hn, this]

/-- **Fourier representation of a Gaussian-dominated weight against a periodic lift.** If the
lift coefficients `f̃(n)` of a Gaussian-dominated weight are absolutely summable, then for every
integrable cell function `h`, `∫ f · lift h = ∑ₙ f̃(n) ĥ(-n)`. -/
theorem integral_gauss_lift_eq_tsum (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {f : Phys → ℂ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ y, ‖f y‖ ≤ B * gaussKernel r (y - c)) (hsum : Summable fun n => ‖liftCoeff L f n‖)
    {h : Cell → ℂ} (hh : Integrable h μcell) :
    ∫ y, f y * L.lift h y = ∑' n, liftCoeff L f n * coeff h (-n) := by
  set Φ := liftCLM L c hr hB hf hb
  have hΨsum : Summable fun n => liftCoeff L f n • modeCLM n := by
    refine Summable.of_norm_bounded hsum fun n => ?_
    refine (norm_smul_le (liftCoeff L f n) (modeCLM n)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  set Ψ := ∑' n, liftCoeff L f n • modeCLM n
  have hΨ (u : Lp ℂ 1 μcell) :
      Ψ u = ∑' n, liftCoeff L f n * modeCLM n u := by
    rw [tsum_apply hΨsum]
    rfl
  have hdense : Dense ((Submodule.span ℂ (range (UnitAddTorus.mFourierLp (d := Fin 3) 1)) :
      Submodule ℂ (Lp ℂ 1 μcell)) : Set (Lp ℂ 1 μcell)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2
      (UnitAddTorus.span_mFourierLp_closure_eq_top ENNReal.one_ne_top)
  have hEq : Φ = Ψ := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨k, rfl⟩
    let g : Lp ℂ 1 μcell := UnitAddTorus.mFourierLp 1 k
    have hk : ∀ᵐ θ ∂μcell, g θ = UnitAddTorus.mFourier k θ := UnitAddTorus.coeFn_mFourierLp 1 k
    have hmode (n : Fin 3 → ℤ) : modeCLM n g = if n = -k then 1 else 0 := by
      rw [modeCLM_apply, ← integral_mode_mul_mode n k]
      refine integral_congr_ae ?_
      filter_upwards [hk] with θ hθ
      rw [hθ]
    change Φ g = Ψ g
    rw [hΨ g]
    simp_rw [hmode, mul_ite, mul_one, mul_zero]
    rw [tsum_ite_eq, liftCoeff, neg_neg, liftCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_lift_congr L hk] with y hy
    rw [hy]
  have hh' : Integrable h μcell := hh
  set u := hh'.toL1 h
  have hu : ∀ᵐ θ ∂μcell, u θ = h θ := hh'.coeFn_toL1
  have e1 : Φ u = ∫ y, f y * L.lift h y := by
    rw [liftCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_lift_congr L (hu)] with y hy
    rw [hy]
  have e2 : Ψ u = ∑' n, liftCoeff L f n * coeff h (-n) := by
    rw [hΨ]
    refine tsum_congr fun n => ?_
    rw [modeCLM_apply, coeff, neg_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu] with θ hθ
    rw [hθ]
  rw [← e1, ← e2, hEq]

end Lift

/-! ## The Gaussian and its Laplacian as lift weights -/

section GaussLift

variable (L : Lattice)

/-- The physical momentum of the Fourier mode `n`, as a vector of physical space. -/
def modeMomentum (n : Fin 3 → ℤ) : Phys := WithLp.toLp 2 (L.momentum 0 n)

theorem lift_mFourier_neg (n : Fin 3 → ℤ) (y : Phys) :
    L.lift (fun θ => UnitAddTorus.mFourier (-n) θ) y =
      cexp (-I * (⟪modeMomentum L n, y⟫_ℝ : ℂ)) := by
  rw [Uniqueness.lift_mFourier_exp]
  congr 1
  have hm : L.momentum 0 (-n) = -L.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  simp only [hm, modeMomentum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply,
    Fin.sum_univ_three]
  push_cast
  ring

theorem norm_modeMomentum_sq (n : Fin 3 → ℤ) :
    ‖modeMomentum L n‖ ^ 2 = -L.lapSymbol n := by
  rw [modeMomentum, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp only [Lattice.lapSymbol, Lattice.kin, Real.norm_eq_abs, sq_abs]
  ring

/-- Momenta dominate mode indices: `∑ nᵢ² ≤ C |p(n)|²`. -/
theorem sum_sq_le_modeMomentum (n : Fin 3 → ℤ) :
    (∑ i : Fin 3, (n i : ℝ) ^ 2) ≤
      ((∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2) / (4 * π ^ 2)) * ‖modeMomentum L n‖ ^ 2 := by
  rw [norm_modeMomentum_sq]
  set u : Fin 3 → ℝ := fun i => (n i : ℝ)
  set w : Fin 3 → ℝ := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit, Matrix.transpose_one, Matrix.one_mulVec]
  have hcs : ∀ i : Fin 3, (u i) ^ 2 ≤ (∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 := by
    intro i
    have hi : u i = ∑ j : Fin 3, L.A j i * w j := by
      conv_lhs => rw [hu]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j i) w
  have hsum_u : ∑ i : Fin 3, (u i) ^ 2 ≤
      (∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcs i
  have hlap : -L.lapSymbol n = 4 * π ^ 2 * ∑ j : Fin 3, (w j) ^ 2 := by
    unfold Lattice.lapSymbol Lattice.kin Lattice.momentum
    have hu0 : (fun i : Fin 3 => (n i : ℝ) + (0 : Fin 3 → ℝ) i) = u := by
      ext i; simp [u]
    have hmul : ∀ j : Fin 3,
        (((2 * π) • (Matrix.transpose L.A⁻¹).mulVec
          (fun i => (n i : ℝ) + (0 : Fin 3 → ℝ) i)) j) ^ 2 = 4 * π ^ 2 * (w j) ^ 2 := by
      intro j
      rw [hu0]
      simp only [Pi.smul_apply, smul_eq_mul, w]
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hpi : 0 < 4 * π ^ 2 := by positivity
  rw [hlap]
  calc ∑ i : Fin 3, (n i : ℝ) ^ 2
      ≤ (∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 := hsum_u
    _ = _ := by field_simp

/-- Gaussian decay in the mode momenta is summable over modes. -/
theorem summable_exp_modeMomentum {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin 3 → ℤ => Real.exp (-(a * ‖modeMomentum L n‖ ^ 2)) := by
  set C := (∑ i : Fin 3, ∑ j : Fin 3, (L.A j i) ^ 2) / (4 * π ^ 2) + 1
  have hC : 0 < C := by positivity
  set b := a / C
  have hb : 0 < b := div_pos ha hC
  let f : ℤ → ℝ := fun k => Real.exp (-(b * (k : ℝ) ^ 2))
  have h1 : Summable f := summable_exp_neg_mul_int_sq hb
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2 := by
    simpa [mul_assoc] using h1.mul_of_nonneg h23 (fun _ => (Real.exp_pos _).le)
      (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * f (n 1) * f (n 2) :=
    (fin3IntEquivProd.summable_iff
      (f := fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2)).mpr h123
  refine hsum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  simp only [f, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hle := sum_sq_le_modeMomentum L n
  have hle' : (∑ i : Fin 3, (n i : ℝ) ^ 2) ≤ C * ‖modeMomentum L n‖ ^ 2 :=
    hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rw [Fin.sum_univ_three] at hle'
  have hbC : b * C = a := div_mul_cancel₀ a hC.ne'
  nlinarith [sq_nonneg ‖modeMomentum L n‖]

/-- The Laplacian of the Gaussian kernel, `Δk_r(x) = (|x|²/r⁴ - 3/r²) k_r(x)`. -/
def gaussLap (r : ℝ) (x : Phys) : ℝ := (‖x‖ ^ 2 / r ^ 4 - 3 / r ^ 2) * gaussKernel r x

theorem liftCoeff_shift (c : Phys) (φ : Phys → ℝ) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (φ (y - c) : ℂ)) n =
      cexp (-I * (⟪modeMomentum L n, c⟫_ℝ : ℂ)) *
        ∫ x : Phys, (φ x : ℂ) * cexp (-I * (⟪modeMomentum L n, x⟫_ℝ : ℂ)) := by
  rw [liftCoeff, ← integral_const_mul]
  simp_rw [lift_mFourier_neg]
  rw [← integral_add_right_eq_self _ c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_right, inner_add_right]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

theorem liftCoeff_gauss (c : Phys) {r : ℝ} (hr : 0 < r) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n =
      cexp (-I * (⟪modeMomentum L n, c⟫_ℝ : ℂ)) *
        ((gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * ‖modeMomentum L n‖ ^ 2) / 2) : ℝ) : ℂ) := by
  rw [liftCoeff_shift L c (gaussKernel r), integral_gauss_fourier hr]

/-- The lift coefficients of the Gaussian Laplacian are the Laplacian symbol times those of the
Gaussian. -/
theorem liftCoeff_gaussLap (c : Phys) {r : ℝ} (hr : 0 < r) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => (gaussLap r (y - c) : ℂ)) n =
      (L.lapSymbol n : ℂ) * liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n := by
  rw [liftCoeff_shift L c (gaussLap r), liftCoeff_shift L c (gaussKernel r)]
  simp only [gaussLap]
  rw [integral_lap_gauss_fourier hr, norm_modeMomentum_sq]
  push_cast
  ring

theorem norm_liftCoeff_gauss (c : Phys) {r : ℝ} (hr : 0 < r) (n : Fin 3 → ℤ) :
    ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖ =
      gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * ‖modeMomentum L n‖ ^ 2) / 2) := by
  rw [liftCoeff_gauss L c hr, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by have := gaussConst_pos; positivity)]
  simp

theorem summable_liftCoeff_gauss (c : Phys) {r : ℝ} (hr : 0 < r) :
    Summable fun n => ‖liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n‖ := by
  simp_rw [norm_liftCoeff_gauss L c hr]
  refine ((summable_exp_modeMomentum L (a := r ^ 2 / 2) (by positivity)).mul_left
    (gaussConst * r ^ 3)).congr fun n => ?_
  congr 2
  ring

theorem summable_liftCoeff_gaussLap (c : Phys) {r : ℝ} (hr : 0 < r) :
    Summable fun n => ‖liftCoeff L (fun y => (gaussLap r (y - c) : ℂ)) n‖ := by
  have hl : ∀ n, L.lapSymbol n = -‖modeMomentum L n‖ ^ 2 := fun n => by
    rw [norm_modeMomentum_sq]; ring
  simp_rw [liftCoeff_gaussLap L c hr, norm_mul, norm_liftCoeff_gauss L c hr, Complex.norm_real,
    Real.norm_eq_abs, hl, abs_neg, abs_of_nonneg (sq_nonneg (‖modeMomentum L _‖))]
  -- `t e^{-r² t/2} ≤ (4/r²) e^{-r² t/4}`
  refine ((summable_exp_modeMomentum L (a := r ^ 2 / 4) (by positivity)).mul_left
    (gaussConst * r ^ 3 * (4 / r ^ 2))).of_nonneg_of_le
    (fun n => by have := gaussConst_pos; positivity) fun n => ?_
  set t := ‖modeMomentum L n‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hκ := gaussConst_pos
  have hkey : t * Real.exp (-(r ^ 2 * t) / 2) ≤ 4 / r ^ 2 * Real.exp (-(r ^ 2 / 4 * t)) := by
    have hsplit : Real.exp (-(r ^ 2 * t) / 2) =
        Real.exp (-(r ^ 2 / 4 * t)) * Real.exp (-(r ^ 2 / 4 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle : r ^ 2 / 4 * t ≤ Real.exp (r ^ 2 / 4 * t) := by
      linarith [Real.add_one_le_exp (r ^ 2 / 4 * t)]
    have hinv : Real.exp (r ^ 2 / 4 * t) * Real.exp (-(r ^ 2 / 4 * t)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hsplit]
    have hr2 : 0 < r ^ 2 := by positivity
    have h1 : t * Real.exp (-(r ^ 2 / 4 * t)) ≤ 4 / r ^ 2 := by
      have : r ^ 2 / 4 * t * Real.exp (-(r ^ 2 / 4 * t)) ≤ 1 := by
        calc r ^ 2 / 4 * t * Real.exp (-(r ^ 2 / 4 * t))
            ≤ Real.exp (r ^ 2 / 4 * t) * Real.exp (-(r ^ 2 / 4 * t)) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = 1 := hinv
      rw [le_div_iff₀ hr2]
      nlinarith
    calc t * (Real.exp (-(r ^ 2 / 4 * t)) * Real.exp (-(r ^ 2 / 4 * t)))
        = (t * Real.exp (-(r ^ 2 / 4 * t))) * Real.exp (-(r ^ 2 / 4 * t)) := by ring
      _ ≤ 4 / r ^ 2 * Real.exp (-(r ^ 2 / 4 * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  calc t * (gaussConst * r ^ 3 * Real.exp (-(r ^ 2 * t) / 2))
      = gaussConst * r ^ 3 * (t * Real.exp (-(r ^ 2 * t) / 2)) := by ring
    _ ≤ gaussConst * r ^ 3 * (4 / r ^ 2 * Real.exp (-(r ^ 2 / 4 * t))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = _ := by ring

theorem norm_gauss_le (c : Phys) {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖(gaussKernel r (y - c) : ℂ)‖ ≤ 1 * gaussKernel (4 * r) (y - c) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussKernel_pos _ _), one_mul]
  exact gaussKernel_mono hr (by linarith) _

theorem norm_gaussLap_le (c : Phys) {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖(gaussLap r (y - c) : ℂ)‖ ≤ 11 / r ^ 2 * gaussKernel (4 * r) (y - c) := by
  rw [Complex.norm_real, gaussLap]
  set x := y - c
  have h1 := norm_gaussKernel_deriv_le hr (show r ∈ Set.Ioo (r / 2) (2 * r) from ⟨by linarith, by linarith⟩) x
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := gaussKernel_pos r x; positivity)] at h1
  have hk := gaussKernel_mono hr (show r ≤ 4 * r by linarith) x
  have hk0 := gaussKernel_pos r x
  have hr0 : 0 < r := hr
  rw [Real.norm_eq_abs]
  have hsplit : (‖x‖ ^ 2 / r ^ 4 - 3 / r ^ 2) * gaussKernel r x =
      (1 / r) * (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) - 3 / r ^ 2 * gaussKernel r x := by
    field_simp
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc 1 / r * (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) + 3 / r ^ 2 * gaussKernel r x
      ≤ 1 / r * (8 / r * gaussKernel (4 * r) x) + 3 / r ^ 2 * gaussKernel (4 * r) x := by
        gcongr
    _ = 11 / r ^ 2 * gaussKernel (4 * r) x := by field_simp; ring

end GaussLift

/-! ## Gaussian Green identity for a periodic Laplacian pair -/

/-- **Gaussian Green identity.** If `g` is the periodic Laplacian of `ρ` in the sense of
Fourier coefficients (`IsLaplacian`), then against the Gaussian at any physical centre,
`∫ k_r(x) g(c + x) dx = ∫ Δk_r(x) ρ(c + x) dx` on physical space, with
`Δk_r = (|x|²/r⁴ - 3/r²) k_r`. -/
theorem IsLaplacian.integral_gauss (L : Lattice) {ρ g : Cell → ℝ} (hΔ : IsLaplacian L ρ g)
    (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∫ x : Phys, gaussKernel r x * L.lift g (c + x) =
      ∫ x : Phys, gaussLap r x * L.lift ρ (c + x) := by
  obtain ⟨hρ, hg, hcoeff⟩ := hΔ
  have h4r : 0 < 4 * r := by linarith
  have hmeas1 : AEStronglyMeasurable (fun y : Phys => (gaussKernel r (y - c) : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussKernel; fun_prop
  have hmeas2 : AEStronglyMeasurable (fun y : Phys => (gaussLap r (y - c) : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold gaussLap gaussKernel; fun_prop
  have hgC : Integrable (fun θ => (g θ : ℂ)) μcell := hg.ofReal
  have hρC : Integrable (fun θ => (ρ θ : ℂ)) μcell := hρ.ofReal
  have e1 := integral_gauss_lift_eq_tsum L c h4r zero_le_one hmeas1 (norm_gauss_le c hr)
    (summable_liftCoeff_gauss L c hr) hgC
  have e2 := integral_gauss_lift_eq_tsum L c h4r (by positivity) hmeas2 (norm_gaussLap_le c hr)
    (summable_liftCoeff_gaussLap L c hr) hρC
  have hsum : (∑' n, liftCoeff L (fun y => (gaussKernel r (y - c) : ℂ)) n *
      coeff (fun θ => (g θ : ℂ)) (-n)) =
      ∑' n, liftCoeff L (fun y => (gaussLap r (y - c) : ℂ)) n * coeff (fun θ => (ρ θ : ℂ)) (-n) := by
    refine tsum_congr fun n => ?_
    rw [hcoeff, liftCoeff_gaussLap L c hr, Lattice.lapSymbol, Lattice.lapSymbol, Lattice.kin,
      Lattice.kin]
    have hm : L.momentum 0 (-n) = -L.momentum 0 n := by
      funext i
      simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    simp only [hm, Pi.neg_apply, neg_sq]
    ring
  have hC : ((∫ x : Phys, gaussKernel r x * L.lift g (c + x) : ℝ) : ℂ) =
      ((∫ x : Phys, gaussLap r x * L.lift ρ (c + x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    have t1 : ∫ x : Phys, ((gaussKernel r x * L.lift g (c + x) : ℝ) : ℂ) =
        ∫ y : Phys, (gaussKernel r (y - c) : ℂ) * L.lift (fun θ => (g θ : ℂ)) y := by
      conv_rhs => rw [← integral_add_left_eq_self _ c]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [add_sub_cancel_left, Lattice.lift]
      push_cast
      ring
    have t2 : ∫ x : Phys, ((gaussLap r x * L.lift ρ (c + x) : ℝ) : ℂ) =
        ∫ y : Phys, (gaussLap r (y - c) : ℂ) * L.lift (fun θ => (ρ θ : ℂ)) y := by
      conv_rhs => rw [← integral_add_left_eq_self _ c]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [add_sub_cancel_left, Lattice.lift]
      push_cast
      ring
    rw [t1, t2, e1, e2, hsum]
  exact_mod_cast hC

end ThermalCrystals.Ground
