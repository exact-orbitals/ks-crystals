import ThermalCrystals.Ground.TransportChart
import ThermalCrystals.Ground.GroundLocalBudgetKinetic
import ThermalCrystals.FlowKineticApprox
import ThermalCrystals.FlowPhysical

/-!
# Signed transport: the kinetic comparison (P11)

For a many-electron form vector `w` on the supercell torus and a volume-preserving local flow
`φ` whose support ball lies strictly inside a fitting chart radius, the vector pulled back along
the configuration transport, `configPull S c (φ (-t)) h w = w ∘ configPush S c (φ (-t))`, is
again a form vector, and

`T(pulled w) - T(w) ≤ (ε + ε²/2) T_B(w)`, with `ε = exp(K|t|) - 1`,

where `T = (sectorKin S · ·).re` and `T_B = kineticBudget S (radialCoreBall S c R)` is the
kinetic budget of the flow ball (`kinetic_transport`). The statement is the designed one. No
hypothesis was added and the constant is the designed one.

Normalization of the constant: `sectorKin` is `½ ∑ |k|² |ŵ|²`, so that
`2 (sectorKin S w w).re = ∑_{i,k} ‖∂_{i,k} w‖²` (`hardySectorGradient_total`), while
`kineticBudget` is `∑_{i,k} ∫ 1_B(y_i) |∂_{i,k} w|²` without the factor `½`. The gradient at a
particle in the ball grows by at most `(1 + ε)`, so the form grows by at most
`½ ((1 + ε)² - 1) T_B = (ε + ε²/2) T_B`.

Route.

* *The torus map in reduced coordinates.* `liftPush` lifts `cellPush` to reduced coordinates;
  its derivative is the Jacobian `chartJacobian` of the one-body map at the chart
  representative, read in reduced coordinates (`hasFDerivAt_liftPush`). The Jacobian is
  continuous on the torus and is the identity outside the projected ball.
* *Classical representatives.* A continuous function with continuous Cartesian
  derivatives is a form vector, its Fourier gradient is its classical gradient, and its kinetic
  form is half the integral of the squared gradient (`classicalGradient_memH1`,
  `hardySectorGradient_of_classicalGradient`, `sectorKin_of_classicalGradient`).
* *Chain rule.* The pull-back of a trigonometric polynomial has the classical gradient
  `∑_k (Df)_{kj}(x_{q_i}) ∂_{i,k} u (push q)`. Its squared length at particle `i` is at most
  `(1 + ε)²` times that of `∇_i u` at the pushed point, and equal to it when the particle is
  outside the ball. Measure preservation and invariance of the ball give the comparison for
  trigonometric polynomials.
* *Limit.* The kinetic form is lower semicontinuous along `L²` convergence
  (`sectorKin_le_of_tendsto`), Fourier truncation does not increase it, and the kinetic budget
  converges along Fourier truncations of a form vector (`kineticBudget_truncate_tendsto`).

`kinetic_transport_map` is the same comparison for any injective `C¹` one-body map that is the
identity outside the ball and has derivative of norm at most `1 + ε`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary ThermalCrystals.Flow

namespace Transport

variable {n : ℕ}

/-! ## The induced torus map in reduced coordinates -/

/-- The displacement `f(x_θ) - x_θ` of the chart representative of the class of `y`. -/
def chartDisplacement (S : Lattice) (c : Phys) (f : Phys → Phys) (y : Reduced) : Phys :=
  f (chartPoint S c (toCell y)) - chartPoint S c (toCell y)

/-- The lift of the induced torus map to reduced coordinates. -/
def liftPush (S : Lattice) (c : Phys) (f : Phys → Phys) (y : Reduced) : Reduced :=
  y + toCoord S (chartDisplacement S c f y)

/-- The derivative of the one-body map at the chart representative of a torus point. -/
def chartJacobian (S : Lattice) (c : Phys) (f : Phys → Phys) (θ : Cell) : Phys →L[ℝ] Phys :=
  fderiv ℝ f (chartPoint S c θ)

private theorem toCell_add' (x y : Reduced) : toCell (x + y) = toCell x + toCell y := by
  funext k
  exact AddCircle.coe_add _ _ _

/-- The lift covers the induced torus map. -/
theorem toCell_liftPush (S : Lattice) (c : Phys) (f : Phys → Phys) (y : Reduced) :
    toCell (liftPush S c f y) = cellPush S c f (toCell y) := by
  have h1 := cellPoint_add S (chartPoint S c (toCell y))
    (f (chartPoint S c (toCell y)) - chartPoint S c (toCell y))
  rw [add_sub_cancel, cellPoint_chartPoint] at h1
  rw [liftPush, toCell_add', cellPush, h1]
  rfl

private theorem isClosed_radialCoreBall (S : Lattice) (c : Phys) (R : ℝ) :
    IsClosed (radialCoreBall S c R) := by
  have hc : Continuous fun v : Phys => toCell (toCoord S v) :=
    quotient_toCell.continuous.comp (physicalCoordinates S).continuous
  exact ((isCompact_closedBall c R).image hc).isClosed

section OneBody

variable {S : Lattice} {c : Phys} {R ρ : ℝ} {f : Phys → Phys}

/-- The chart displacement is `C¹` in reduced coordinates (C7). -/
theorem contDiff_chartDisplacement (hfit : ChartFits S ρ) (hR : R < ρ) (hf : ContDiff ℝ 1 f)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) : ContDiff ℝ 1 (chartDisplacement S c f) :=
  (cellPush_contDiff S c R ρ f hfit hR hf hid).1

/-- Outside the projected ball the Jacobian is the identity. -/
theorem chartJacobian_eq_id (hfit : ChartFits S ρ) (hR : R < ρ)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) {θ : Cell} (hθ : θ ∉ radialCoreBall S c R) :
    chartJacobian S c f θ = ContinuousLinearMap.id ℝ Phys := by
  have hx : R < ‖chartPoint S c θ - c‖ := by
    by_contra h
    exact hθ ((mem_radialCoreBall_iff_chartPoint hfit hR.le c θ).mpr (not_lt.mp h))
  have hopen : IsOpen {x : Phys | R < ‖x - c‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hev : f =ᶠ[𝓝 (chartPoint S c θ)] id := by
    filter_upwards [hopen.mem_nhds hx] with x hx'
    exact hid x (le_of_lt hx')
  rw [chartJacobian, hev.fderiv_eq, fderiv_id]

/-- The derivative of the chart displacement in reduced coordinates. -/
theorem hasFDerivAt_chartDisplacement (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (y : Reduced) :
    HasFDerivAt (chartDisplacement S c f)
      ((chartJacobian S c f (toCell y) - ContinuousLinearMap.id ℝ Phys).comp
        ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys)) y := by
  by_cases hθ : toCell y ∈ radialCoreBall S c R
  · set x₀ := chartPoint S c (toCell y) with hx₀
    have h0 : ‖x₀ - c‖ ≤ R := (mem_radialCoreBall_iff_chartPoint hfit hR.le c _).mp hθ
    have hcell : toCell y = toCell (toCoord S x₀) := (cellPoint_chartPoint S c (toCell y)).symm
    obtain ⟨m, hm⟩ := exists_intShift_of_toCell_eq hcell
    let A : Reduced → Phys := fun y' => (physicalCoordinates S).symm (y' - intShift m)
    have hAy : A y = x₀ := by
      change (physicalCoordinates S).symm (y - intShift m) = x₀
      rw [hm, add_sub_cancel_right]
      exact fromCoord_toCoord S x₀
    have hA : HasFDerivAt A ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys) y :=
      ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (intShift m))
    have hAc : ContinuousAt A y := hA.continuousAt
    have hopen : IsOpen {x : Phys | ‖x - c‖ < ρ} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hmem : A y ∈ {x : Phys | ‖x - c‖ < ρ} := by
      rw [hAy]
      exact lt_of_le_of_lt h0 hR
    have hev : chartDisplacement S c f =ᶠ[𝓝 y] fun y' => f (A y') - A y' := by
      filter_upwards [hAc.preimage_mem_nhds (hopen.mem_nhds hmem)] with y' hy'
      have hcp : toCell y' = cellPoint S (A y') := by
        change toCell y' = toCell (toCoord S (fromCoord S (y' - intShift m)))
        rw [toCoord_fromCoord, ← toCell_add_int (y' - intShift m) m, sub_add_cancel]
      have hchart : chartPoint S c (toCell y') = A y' := by
        rw [hcp]
        exact chartPoint_cellPoint S c ρ hfit (A y') (le_of_lt hy')
      rw [chartDisplacement, hchart]
    have hfA : HasFDerivAt (fun y' => f (A y') - A y')
        ((fderiv ℝ f (A y)).comp ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys) -
          ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys)) y :=
      (((hf.differentiable (by simp)) (A y)).hasFDerivAt.comp y hA).sub hA
    have hD : (chartJacobian S c f (toCell y) - ContinuousLinearMap.id ℝ Phys).comp
        ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys) =
        (fderiv ℝ f (A y)).comp ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys) -
          ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys) := by
      rw [hAy, chartJacobian, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
    rw [hD]
    exact hfA.congr_of_eventuallyEq hev
  · have hopen : IsOpen {y' : Reduced | toCell y' ∉ radialCoreBall S c R} :=
      (isClosed_radialCoreBall S c R).isOpen_compl.preimage quotient_toCell.continuous
    have hev : chartDisplacement S c f =ᶠ[𝓝 y] fun _ => (0 : Phys) := by
      filter_upwards [hopen.mem_nhds hθ] with y' hy'
      have hx : R < ‖chartPoint S c (toCell y') - c‖ := by
        by_contra h
        exact hy' ((mem_radialCoreBall_iff_chartPoint hfit hR.le c _).mpr (not_lt.mp h))
      rw [chartDisplacement, hid _ (le_of_lt hx), sub_self]
    rw [chartJacobian_eq_id hfit hR hid hθ, sub_self, ContinuousLinearMap.zero_comp]
    exact (hasFDerivAt_const (0 : Phys) y).congr_of_eventuallyEq hev

/-- The Jacobian is continuous on the torus. -/
theorem continuous_chartJacobian (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) :
    Continuous (chartJacobian S c f) := by
  apply quotient_toCell.isQuotientMap.continuous_iff.mpr
  have hdisp := contDiff_chartDisplacement hfit hR hf hid
  have hc : Continuous fun y : Reduced => ContinuousLinearMap.id ℝ Phys +
      (fderiv ℝ (chartDisplacement S c f) y).comp
        ((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced) :=
    continuous_const.add ((hdisp.continuous_fderiv (by simp)).clm_comp continuous_const)
  refine hc.congr fun y => ?_
  rw [(hasFDerivAt_chartDisplacement hfit hR hf hid y).fderiv]
  ext v
  simp

/-- The induced torus map is continuous. -/
theorem continuous_cellPush (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) :
    Continuous (cellPush S c f) := by
  apply quotient_toCell.isQuotientMap.continuous_iff.mpr
  have hdisp := (contDiff_chartDisplacement hfit hR hf hid).continuous
  have hc : Continuous fun y : Reduced => toCell (liftPush S c f y) :=
    quotient_toCell.continuous.comp
      (continuous_id.add ((physicalCoordinates S).continuous.comp hdisp))
  exact hc.congr fun y => toCell_liftPush S c f y

/-- The configuration transport is continuous. -/
theorem continuous_configPush (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) :
    Continuous (configPush S c f (n := n)) := by
  have hc := continuous_cellPush hfit hR hf hid
  unfold configPush
  exact continuous_pi fun i =>
    (hc.comp ((continuous_apply i).fst)).prodMk ((continuous_apply i).snd)

/-- The derivative of the lifted map is the Jacobian read in reduced coordinates. -/
theorem hasFDerivAt_liftPush (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (y : Reduced) :
    HasFDerivAt (liftPush S c f)
      (((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
        ((chartJacobian S c f (toCell y)).comp
          ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys))) y := by
  have h := (hasFDerivAt_id y).add
    (((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).hasFDerivAt.comp y
      (hasFDerivAt_chartDisplacement hfit hR hf hid y))
  have hD : ((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
      ((chartJacobian S c f (toCell y)).comp
        ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys)) =
      ContinuousLinearMap.id ℝ Reduced +
        ((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
          ((chartJacobian S c f (toCell y) - ContinuousLinearMap.id ℝ Phys).comp
            ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys)) := by
    ext v
    simp
  rw [hD]
  exact h

end OneBody

/-! ## Classical representatives -/

private theorem continuous_sectorDisplace (S : Lattice) (h : Fin n → Phys) :
    Continuous (sectorDisplace S h) := by
  unfold sectorDisplace
  fun_prop

private theorem hasDerivAt_sectorPhase_axis (S : Lattice) (m : SectorFreq n) (i : Fin n)
    (j : Fin 3) :
    HasDerivAt (fun t => sectorPhase S m (sectorAxis i j t))
      (Complex.I * (S.momentum 0 (m i) j : ℂ)) 0 := by
  simp_rw [sectorPhase_axis]
  let v := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hmode := ((Uniqueness.contDiff_lift_mFourier S (m i)).differentiable (by simp)
    ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ => S.lift _ (t • v)) _ 0 at hmode
  simpa only [v, zero_smul, Uniqueness.fderiv_lift_mFourier,
      Uniqueness.lift_mFourier_exp S (m i) 0, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero, Complex.exp_zero, mul_one] using hmode

private theorem translatedMode_integral (S : Lattice) (u : C(SectorConfig n, ℂ))
    (h : Fin n → Phys) (s : SectorSpin n) (m : SectorFreq n) :
    (∫ q, conj (sectorModeContinuous S s m q) * u (sectorDisplace S h q)
        ∂fermionConfigMeasure S n) =
      sectorCoeff S (sectorTranslate S h (continuousSectorLp S u)) s m := by
  rw [sectorCoeff, L2.inner_def]
  apply integral_congr_ae
  have ht := Lp.coeFn_compMeasurePreserving (continuousSectorLp S u)
    (sectorDisplace_preserving S h)
  filter_upwards [sectorMode_apply_ae S s m, ht,
    (sectorDisplace_preserving S h).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S n) u)] with q h₁ h₂ h₃
  change _ = inner ℂ (sectorMode S s m q) ((Lp.compMeasurePreserving _ _ _) q)
  simp only [RCLike.inner_apply, h₁, h₂, Function.comp_apply, h₃]
  exact mul_comm _ _

/-- **Fourier coefficients of a classical gradient.** If the continuous function `u` has the
continuous Cartesian derivatives `d`, the coefficients of `d i j` are `i p_{i,j}` times
those of `u`. -/
theorem classicalGradient_coeff (S : Lattice) (u : C(SectorConfig n, ℂ))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) (hd : HasSectorPhysicalGradient S u d)
    (i : Fin n) (j : Fin 3) (s : SectorSpin n) (m : SectorFreq n) :
    sectorCoeff S (continuousSectorLp S (d i j)) s m =
      sectorGradFactor S i j m * sectorCoeff S (continuousSectorLp S u) s m := by
  let χ := sectorModeContinuous S s m
  let shift := fun t => sectorDisplace S (sectorAxis i j t)
  let F (t : ℝ) (q : SectorConfig n) := conj (χ q) * u (shift t q)
  let D (t : ℝ) (q : SectorConfig n) := conj (χ q) * d i j (shift t q)
  have hc (w : C(SectorConfig n, ℂ)) (t : ℝ) : Continuous (fun q => conj (χ q) * w (shift t q)) :=
    (Complex.continuous_conj.comp χ.continuous).mul
      (w.continuous.comp (continuous_sectorDisplace S _))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := fermionConfigMeasure S n)
    (F := F) (F' := D) (bound := fun _ => ‖χ‖ * ‖d i j‖) (x₀ := (0 : ℝ)) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun t => (hc u t).aestronglyMeasurable)
    ((hc u 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc (d i j) 0).aestronglyMeasurable)
    (ae_of_all _ fun q t _ => by
      dsimp only [D]; rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (χ.norm_coe_le_norm q) ((d i j).norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))
    (integrable_const _) (ae_of_all _ fun q t _ => (hd i j q t).const_mul _)
  have hv (t : ℝ) : (∫ q, F t q ∂fermionConfigMeasure S n) =
      sectorPhase S m (sectorAxis i j t) * sectorCoeff S (continuousSectorLp S u) s m :=
    (translatedMode_integral S u _ s m).trans (sectorCoeff_translate ..)
  have hh := hi.2
  rw [show (fun t => ∫ q, F t q ∂fermionConfigMeasure S n) = _ from funext hv] at hh
  have hD : (∫ q, D 0 q ∂fermionConfigMeasure S n) =
      sectorCoeff S (continuousSectorLp S (d i j)) s m := by
    rw [sectorCoeff, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sectorMode_apply_ae S s m, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (fermionConfigMeasure S n) (d i j)] with q hx hy
    change conj (sectorModeValue S s m q) * d i j (sectorDisplace S (sectorAxis i j 0) q) =
      (continuousSectorLp S (d i j)) q * conj ((sectorMode S s m) q)
    rw [sectorDisplace_axis_zero, hx, hy, mul_comm]
  rw [hD] at hh
  exact hh.unique ((hasDerivAt_sectorPhase_axis S m i j).mul_const _)

/-- A continuous function with continuous classical Cartesian derivatives is in the form
domain. -/
theorem classicalGradient_memH1 (S : Lattice) (u : C(SectorConfig n, ℂ))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) (hd : HasSectorPhysicalGradient S u d) :
    sectorMemH1 S (continuousSectorLp S u) := by
  intro s
  have hmass (g : SpaceSpinL2 S n) : Summable fun m => ‖sectorCoeff S g s m‖ ^ 2 :=
    (sectorMode_orthonormal S s).inner_products_summable g
  have h := (hmass (continuousSectorLp S u)).add
    ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
        (hmass (continuousSectorLp S (d i j))).hasSum).summable)
  refine h.congr fun m => ?_
  simp only [classicalGradient_coeff S u d hd, norm_mul, mul_pow]
  simp_rw [← Finset.sum_mul]
  rw [sectorGradFactor_normSq_sum]
  ring

/-- The Fourier gradient of a classical representative is its classical gradient. -/
theorem hardySectorGradient_of_classicalGradient (S : Lattice) (u : C(SectorConfig n, ℂ))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) (hd : HasSectorPhysicalGradient S u d)
    (i : Fin n) (j : Fin 3) :
    hardySectorGradient S (continuousSectorLp S u) i j = continuousSectorLp S (d i j) := by
  apply sector_ext_coeff
  intro s m
  rw [sectorCoeff_hardySectorGradient S _ (classicalGradient_memH1 S u d hd),
    classicalGradient_coeff S u d hd]

/-- Squared norm of a continuous representative. -/
private theorem continuousSectorLp_norm_sq' (S : Lattice) (u : C(SectorConfig n, ℂ)) :
    ‖continuousSectorLp S u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂fermionConfigMeasure S n :=
  (integral_norm_sq_toLp (u.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))).symm

/-- The kinetic form of a classical representative is half the integral of its squared
classical gradient. -/
theorem sectorKin_of_classicalGradient (S : Lattice) (u : C(SectorConfig n, ℂ))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) (hd : HasSectorPhysicalGradient S u d) :
    2 * (sectorKin S (continuousSectorLp S u) (continuousSectorLp S u)).re =
      ∑ i, ∑ j, ∫ q, ‖d i j q‖ ^ 2 ∂fermionConfigMeasure S n := by
  rw [← hardySectorGradient_total S _ (classicalGradient_memH1 S u d hd)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hardySectorGradient_of_classicalGradient S u d hd, continuousSectorLp_norm_sq']

/-! ## Lower semicontinuity of the kinetic form -/

private theorem kinetic_terms_summable' (S : Lattice) {u : SpaceSpinL2 S n}
    (hu : sectorMemH1 S u) (s : SectorSpin n) :
    Summable (fun m => sectorSymbol S m * ‖sectorCoeff S u s m‖ ^ 2) :=
  (hu s).of_nonneg_of_le (fun m => mul_nonneg (sectorSymbol_nonneg S m) (sq_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (by linarith [sectorSymbol_nonneg S m]) (sq_nonneg _))

/-- Fourier truncation does not increase the kinetic form. -/
theorem sectorKin_truncate_le (S : Lattice) (M : ℕ) {u : SpaceSpinL2 S n}
    (hu : sectorMemH1 S u) :
    (sectorKin S (sectorTruncate S M u) (sectorTruncate S M u)).re ≤ (sectorKin S u u).re := by
  rw [realSectorKin_truncate, realSectorKin]
  exact Finset.sum_le_sum fun s _ =>
    (kinetic_terms_summable' S hu s).sum_le_tsum _ fun m _ =>
      mul_nonneg (sectorSymbol_nonneg S m) (sq_nonneg _)

private theorem sectorKin_truncate_tendsto (S : Lattice) {u : SpaceSpinL2 S n}
    (hu : sectorMemH1 S u) :
    Tendsto (fun M => (sectorKin S (sectorTruncate S M u) (sectorTruncate S M u)).re)
      atTop (𝓝 ((sectorKin S u u).re)) := by
  simp_rw [realSectorKin_truncate, realSectorKin]
  exact tendsto_finsetSum Finset.univ fun s _ =>
    (kinetic_terms_summable' S hu s).hasSum.comp (sectorCutoff_tendsto n)

private theorem continuous_truncated_kin' (S : Lattice) (M : ℕ) :
    Continuous (fun u : SpaceSpinL2 S n =>
      (sectorKin S (sectorTruncate S M u) (sectorTruncate S M u)).re) := by
  simp_rw [realSectorKin_truncate]
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro m _
  exact continuous_const.mul (((innerSL ℂ (sectorMode S s m)).continuous.norm).pow 2)

/-- **Lower semicontinuity of the kinetic form.** If form vectors `X M` converge in `L²` to `x`
and their kinetic forms are at most `b M`, with `b M` converging to `B`, then `x` is a form
vector with kinetic form at most `B`. -/
theorem sectorKin_le_of_tendsto (S : Lattice) {X : ℕ → SpaceSpinL2 S n} {x : SpaceSpinL2 S n}
    {b : ℕ → ℝ} {B : ℝ} (hX : Tendsto X atTop (𝓝 x)) (hmem : ∀ M, sectorMemH1 S (X M))
    (hle : ∀ M, (sectorKin S (X M) (X M)).re ≤ b M) (hb : Tendsto b atTop (𝓝 B)) :
    sectorMemH1 S x ∧ (sectorKin S x x).re ≤ B := by
  have hB (M : ℕ) : (sectorKin S (sectorTruncate S M x) (sectorTruncate S M x)).re ≤ B := by
    apply le_of_tendsto_of_tendsto'
      ((continuous_truncated_kin' S M).continuousAt.tendsto.comp hX) hb
    exact fun j => (sectorKin_truncate_le S M (hmem j)).trans (hle j)
  have hx := sectorMemH1_of_truncation_bound S x hB
  exact ⟨hx, le_of_tendsto' (sectorKin_truncate_tendsto S hx) hB⟩

/-! ## The kinetic budget as squared norms -/

/-- Restriction of sector vectors to the configurations whose particle `i` lies in `U`. -/
private def tagRestrict (S : Lattice) (U : Set Cell) (i : Fin n) :
    SpaceSpinL2 S n →L[ℂ] Lp ℂ 2 ((fermionConfigMeasure S n).restrict
      {q : SectorConfig n | (q i).1 ∈ U}) :=
  LpToLpRestrictCLM (SectorConfig n) ℂ ℂ (fermionConfigMeasure S n) 2
    {q : SectorConfig n | (q i).1 ∈ U}

private theorem tagRestrict_norm_sq (S : Lattice) (U : Set Cell) (i : Fin n)
    (g : SpaceSpinL2 S n) :
    ‖tagRestrict S U i g‖ ^ 2 =
      ∫ q in {q : SectorConfig n | (q i).1 ∈ U}, ‖g q‖ ^ 2 ∂fermionConfigMeasure S n := by
  have h := integral_norm_sq_toLp (Lp.memLp (tagRestrict S U i g))
  rw [Lp.toLp_coeFn] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ {q : SectorConfig n | (q i).1 ∈ U} g] with q hq
  change ‖(LpToLpRestrictCLM (SectorConfig n) ℂ ℂ (fermionConfigMeasure S n) 2
    {q : SectorConfig n | (q i).1 ∈ U} g) q‖ ^ 2 = _
  rw [hq]

/-- The real kinetic budget of a measurable window: the sum over particles and directions of
the integrals of the squared Fourier gradients over the configurations whose particle lies in
the window. -/
theorem kineticBudget_toReal (S : Lattice) {U : Set Cell} (hU : MeasurableSet U)
    (w : SpaceSpinL2 S n) :
    (kineticBudget S U w).toReal = ∑ i, ∑ k, ∫ q in {q : SectorConfig n | (q i).1 ∈ U},
      ‖hardySectorGradient S w i k q‖ ^ 2 ∂fermionConfigMeasure S n := by
  have hterm (i : Fin n) (k : Fin 3) :
      (∫⁻ q in {q : SectorConfig n | (q i).1 ∈ U},
        ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) ∂fermionConfigMeasure S n) =
      ENNReal.ofReal (∫ q in {q : SectorConfig n | (q i).1 ∈ U},
        ‖hardySectorGradient S w i k q‖ ^ 2 ∂fermionConfigMeasure S n) :=
    (ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp (hardySectorGradient S w i k)).integrable_norm_pow
        (by norm_num : (2 : ℕ) ≠ 0)).restrict)
      (ae_of_all _ fun _ => by positivity)).symm
  rw [kineticBudget_eq_sum S hU w]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun k _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)

private theorem hardySectorGradient_truncate (S : Lattice) (M : ℕ) (w : SpaceSpinL2 S n)
    (hw : sectorMemH1 S w) (i : Fin n) (k : Fin 3) :
    hardySectorGradient S (sectorTruncate S M w) i k =
      sectorTruncate S M (hardySectorGradient S w i k) := by
  apply sector_ext_coeff
  intro s m
  rw [sectorCoeff_hardySectorGradient S _ (sectorTruncate_smooth S M w).memH1,
    sectorCoeff_truncate, sectorCoeff_truncate, sectorCoeff_hardySectorGradient S w hw]
  split_ifs <;> simp

/-- **The kinetic budget converges along Fourier truncations** of a form vector. -/
theorem kineticBudget_truncate_tendsto (S : Lattice) {U : Set Cell} (hU : MeasurableSet U)
    (w : SpaceSpinL2 S n) (hw : sectorMemH1 S w) :
    Tendsto (fun M => (kineticBudget S U (sectorTruncate S M w)).toReal) atTop
      (𝓝 (kineticBudget S U w).toReal) := by
  simp_rw [kineticBudget_toReal S hU, ← tagRestrict_norm_sq,
    hardySectorGradient_truncate S _ w hw]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
  exact ((((tagRestrict S U i).continuous.tendsto _).comp
    (sectorTruncate_tendsto_L2 S (hardySectorGradient S w i k))).norm).pow 2

/-! ## The transported configuration in reduced coordinates -/

/-- The lift of the configuration transport to reduced coordinates. -/
def liftConfig (S : Lattice) (c : Phys) (f : Phys → Phys) (x : ReducedConfig n) :
    ReducedConfig n :=
  fun i => liftPush S c f (x i)

/-- The lift covers the configuration transport. -/
theorem configPush_flowPack (S : Lattice) (c : Phys) (f : Phys → Phys) (s : SectorSpin n)
    (x : ReducedConfig n) :
    configPush S c f (flowPack s x) = flowPack s (liftConfig S c f x) := by
  funext i
  exact Prod.ext (toCell_liftPush S c f (x i)).symm rfl

private theorem flowPack_axis' (S : Lattice) (s : SectorSpin n) (x : ReducedConfig n)
    (i : Fin n) (j : Fin 3) (t : ℝ) :
    sectorDisplace S (sectorAxis i j t) (flowPack s x) =
      flowPack s (x + t • physicalDirection S i j) := by
  funext k
  refine Prod.ext (funext fun a => ?_) rfl
  change ((toCoord S (sectorAxis i j t k) a : ℝ) : UnitAddCircle) + (x k a : UnitAddCircle) =
    ((x k a + t * physicalDirection S i j k a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, add_comm]
  congr 1
  classical
  by_cases h : k = i
  · subst k
    simp only [sectorAxis, physicalDirection, Pi.single_eq_same, toCoord]
    change (S.A⁻¹.mulVec (t • fun l => (EuclideanSpace.single j (1 : ℝ)) l) a :
        UnitAddCircle) =
      (t * S.A⁻¹.mulVec (fun l => (EuclideanSpace.single j (1 : ℝ)) l) a : ℝ)
    rw [Matrix.mulVec_smul]
    rfl
  · have hz : toCoord S (0 : Phys) = 0 := by
      ext l
      simp [toCoord, Matrix.mulVec, dotProduct]
    simp [sectorAxis, physicalDirection, Pi.single_eq_of_ne h, hz]

private theorem toCoord_eq_physicalCoordinates (S : Lattice) (x : Phys) :
    toCoord S x = physicalCoordinates S x := rfl

/-- A physical vector at particle `i`, read in reduced coordinates, expanded in the Cartesian
directions of that particle. -/
private theorem single_toCoord_eq_sum (S : Lattice) (i : Fin n) (w : Phys) :
    (Pi.single i (toCoord S w) : ReducedConfig n) =
      ∑ k, inner ℝ (EuclideanSpace.single k (1 : ℝ)) w • physicalDirection S i k := by
  have hw := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' w
  simp only [EuclideanSpace.basisFun_apply] at hw
  have h1 : toCoord S w = ∑ k, inner ℝ (EuclideanSpace.single k (1 : ℝ)) w •
      toCoord S (EuclideanSpace.single k (1 : ℝ)) := by
    simp_rw [toCoord_eq_physicalCoordinates]
    conv_lhs => rw [← hw]
    rw [map_sum]
    simp_rw [map_smul]
  funext l
  rw [Finset.sum_apply]
  by_cases hl : l = i
  · subst hl
    simp only [Pi.single_eq_same, Pi.smul_apply, physicalDirection]
    exact h1
  · simp [physicalDirection, Pi.single_eq_of_ne hl]

section ManyBody

variable {S : Lattice} {c : Phys} {R ρ : ℝ} {f : Phys → Phys}

private theorem hasFDerivAt_liftConfig (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (x : ReducedConfig n) :
    HasFDerivAt (liftConfig S c f (n := n))
      (ContinuousLinearMap.pi fun l : Fin n =>
        (((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
          ((chartJacobian S c f (toCell (x l))).comp
            ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys))).comp
          (ContinuousLinearMap.proj l)) x := by
  change HasFDerivAt (fun (y : ReducedConfig n) (l : Fin n) => liftPush S c f (y l)) _ x
  rw [hasFDerivAt_pi]
  intro l
  exact (hasFDerivAt_liftPush hfit hR hf hid (x l)).comp x (hasFDerivAt_apply (𝕜 := ℝ) l x)

private theorem liftConfig_deriv_direction (x : ReducedConfig n) (i : Fin n) (j : Fin 3) :
    (ContinuousLinearMap.pi fun l : Fin n =>
        (((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
          ((chartJacobian S c f (toCell (x l))).comp
            ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys))).comp
          (ContinuousLinearMap.proj l)) (physicalDirection S i j) =
      Pi.single i
        (toCoord S (chartJacobian S c f (toCell (x i)) (EuclideanSpace.single j 1))) := by
  funext l
  by_cases hl : l = i
  · subst hl
    have h1 : (physicalCoordinates S).symm (toCoord S (EuclideanSpace.single j (1 : ℝ))) =
        EuclideanSpace.single j (1 : ℝ) := fromCoord_toCoord S _
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, physicalDirection, Pi.single_eq_same,
      ContinuousLinearEquiv.coe_coe, h1]
    rfl
  · simp [physicalDirection, Pi.single_eq_of_ne hl]

/-- The pulled-back function `u ∘ configPush`. -/
private def pushRep (S : Lattice) (c : Phys) (f : Phys → Phys)
    (hΨ : Continuous (configPush S c f (n := n))) (u : C(SectorConfig n, ℂ)) :
    C(SectorConfig n, ℂ) :=
  u.comp ⟨configPush S c f, hΨ⟩

/-- The classical gradient of the pulled-back function:
`e_{i,j}(q) = ∑_k ⟨e_k, Df(x_{q_i}) e_j⟩ d_{i,k}(push q)`. -/
private def pushGrad (S : Lattice) (c : Phys) (f : Phys → Phys)
    (hΨ : Continuous (configPush S c f (n := n))) (hJ : Continuous (chartJacobian S c f))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) (i : Fin n) (j : Fin 3) :
    C(SectorConfig n, ℂ) where
  toFun q := ∑ k, ((inner ℝ (EuclideanSpace.single k (1 : ℝ))
    (chartJacobian S c f (q i).1 (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
      d i k (configPush S c f q)
  continuous_toFun := by
    refine continuous_finsetSum _ fun k _ => ?_
    refine (Complex.continuous_ofReal.comp ?_).mul ((d i k).continuous.comp hΨ)
    exact continuous_const.inner
      ((hJ.comp ((continuous_apply i).fst)).clm_apply continuous_const)

private theorem pushRep_toLp (hΨ : Continuous (configPush S c f (n := n)))
    (hpres : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) (u : C(SectorConfig n, ℂ)) :
    continuousSectorLp S (pushRep S c f hΨ u) =
      configPull S c f hpres (continuousSectorLp S u) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S n)
      (pushRep S c f hΨ u),
    Lp.coeFn_compMeasurePreserving (continuousSectorLp S u) hpres,
    hpres.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (fermionConfigMeasure S n) u)] with q h1 h2 h3
  rw [h1]
  change _ = (Lp.compMeasurePreserving (configPush S c f) hpres (continuousSectorLp S u)) q
  rw [h2]
  exact h3.symm

/-- **Chain rule on the torus.** The pulled-back trigonometric polynomial has the classical
gradient `pushGrad`. -/
private theorem pushRep_hasGradient (hfit : ChartFits S ρ) (hR : R < ρ)
    (hf : ContDiff ℝ 1 f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x)
    (hΨ : Continuous (configPush S c f (n := n))) (hJ : Continuous (chartJacobian S c f))
    (u : C(SectorConfig n, ℂ)) (hu : FlowSmoothRepresentative u) :
    HasSectorPhysicalGradient S (pushRep S c f hΨ u)
      (pushGrad S c f hΨ hJ (flowCoreGradient S u hu)) := by
  intro i j q t
  obtain ⟨s, x, rfl⟩ := flowPack_surj q
  simp_rw [flowPack_axis']
  let U : ReducedConfig n → ℂ := fun y => u (flowPack s y)
  have hU : ContDiff ℝ ∞ U := hu s
  have hval (y : ReducedConfig n) :
      pushRep S c f hΨ u (flowPack s y) = U (liftConfig S c f y) := by
    change u (configPush S c f (flowPack s y)) = _
    rw [configPush_flowPack]
  simp_rw [hval]
  have hline : HasDerivAt (fun τ : ℝ => x + τ • physicalDirection S i j)
      (physicalDirection S i j) t := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id t).smul_const (physicalDirection S i j)).const_add x
  have hcomp := ((hU.differentiable (by simp)
      (liftConfig S c f (x + t • physicalDirection S i j))).hasFDerivAt.comp
      (x + t • physicalDirection S i j)
      (hasFDerivAt_liftConfig hfit hR hf hid (x + t • physicalDirection S i j))).comp_hasDerivAt
    t hline
  have hvalue : pushGrad S c f hΨ hJ (flowCoreGradient S u hu) i j
        (flowPack s (x + t • physicalDirection S i j)) =
      ((fderiv ℝ U (liftConfig S c f (x + t • physicalDirection S i j))).comp
        (ContinuousLinearMap.pi fun l : Fin n =>
          (((physicalCoordinates S : Phys ≃L[ℝ] Reduced) : Phys →L[ℝ] Reduced).comp
            ((chartJacobian S c f (toCell ((x + t • physicalDirection S i j) l))).comp
              ((physicalCoordinates S).symm : Reduced →L[ℝ] Phys))).comp
            (ContinuousLinearMap.proj l))) (physicalDirection S i j) := by
    rw [ContinuousLinearMap.comp_apply, liftConfig_deriv_direction, single_toCoord_eq_sum,
      map_sum]
    change ∑ k, ((inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (chartJacobian S c f (toCell ((x + t • physicalDirection S i j) i))
        (EuclideanSpace.single j 1)) : ℝ) : ℂ) *
      flowCoreGradient S u hu i k
        (configPush S c f (flowPack s (x + t • physicalDirection S i j))) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [configPush_flowPack, flowCoreGradient_apply, map_smul, Complex.real_smul]
  rw [hvalue]
  exact hcomp

/-! ## The pointwise gradient bound -/

/-- For a real linear map `A` of physical space and a complex vector `z`, the transposed map
applied to `z` has squared length at most `‖A‖² |z|²`. -/
private theorem transpose_sq_le (A : Phys →L[ℝ] Phys) (z : Fin 3 → ℂ) :
    ∑ j, ‖∑ k, ((inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (A (EuclideanSpace.single j 1)) : ℝ) : ℂ) * z k‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ k, ‖z k‖ ^ 2 := by
  let a : Phys := WithLp.toLp 2 fun k => (z k).re
  let a' : Phys := WithLp.toLp 2 fun k => (z k).im
  have hterm (j : Fin 3) :
      ‖∑ k, ((inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (A (EuclideanSpace.single j 1)) : ℝ) : ℂ) * z k‖ ^ 2 =
      (ContinuousLinearMap.adjoint A a) j ^ 2 + (ContinuousLinearMap.adjoint A a') j ^ 2 := by
    have h1 : ∑ k, ((inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (A (EuclideanSpace.single j 1)) : ℝ) : ℂ) * z k =
        ((inner ℝ (A (EuclideanSpace.single j 1)) a : ℝ) : ℂ) +
          ((inner ℝ (A (EuclideanSpace.single j 1)) a' : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [a, a', PiLp.inner_apply, mul_comm]
      · simp [a, a', PiLp.inner_apply, mul_comm]
    rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
  simp_rw [hterm, Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
  have hA (x : Phys) : ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := (ContinuousLinearMap.adjoint A).le_opNorm x
    rw [LinearIsometryEquiv.norm_map] at h
    calc _ ≤ (‖A‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  have hz : ∑ k, ‖z k‖ ^ 2 = ‖a‖ ^ 2 + ‖a'‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a, a']
    ring
  rw [hz, mul_add]
  exact add_le_add (hA a) (hA a')

end ManyBody

/-! ## The kinetic comparison -/

section Comparison

variable {S : Lattice} {c : Phys} {R ρ : ℝ} {f : Phys → Phys}

/-- For an injective map that is the identity outside the ball of radius `R` about `c`, the
image of a torus point lies in the projected ball exactly when the point does. -/
theorem cellPush_mem_radialCoreBall_iff (hfit : ChartFits S ρ) (hR : R < ρ)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (hinj : Function.Injective f) (θ : Cell) :
    cellPush S c f θ ∈ radialCoreBall S c R ↔ θ ∈ radialCoreBall S c R := by
  constructor
  · intro h
    by_contra hθ
    rw [cellPush_eq_self S c (fun x hx => hid x hx.le) hθ] at h
    exact hθ h
  · intro hθ
    have hx : ‖chartPoint S c θ - c‖ ≤ R :=
      (mem_radialCoreBall_iff_chartPoint hfit hR.le c θ).mp hθ
    have hfx : ‖f (chartPoint S c θ) - c‖ ≤ R := by
      by_contra hcon
      rw [not_le] at hcon
      have h1 : f (chartPoint S c θ) = chartPoint S c θ := hinj (hid _ hcon.le)
      rw [h1] at hcon
      exact absurd hx (not_le.mpr hcon)
    exact ⟨f (chartPoint S c θ), mem_closedBall_iff_norm.mpr hfx, rfl⟩

/-- Pointwise bound: at particle `i` the squared gradient of the pulled-back function is the
squared gradient at the pushed point, times `(1 + ε)²` if the particle is in the ball. -/
private theorem pushGrad_sq_le (hfit : ChartFits S ρ) (hR : R < ρ)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x)
    (hΨ : Continuous (configPush S c f (n := n))) (hJ : Continuous (chartJacobian S c f))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) {ε : ℝ}
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 + ε) (i : Fin n) (q : SectorConfig n) :
    ∑ j, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ≤
      (1 + (2 * ε + ε ^ 2) * (radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) (q i).1) *
        ∑ k, ‖d i k (configPush S c f q)‖ ^ 2 := by
  have h := transpose_sq_le (chartJacobian S c f (q i).1) (fun k => d i k (configPush S c f q))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _))
  by_cases hq : (q i).1 ∈ radialCoreBall S c R
  · rw [Set.indicator_of_mem hq, mul_one]
    have h1 : ‖chartJacobian S c f (q i).1‖ ≤ 1 + ε := hbound _
    calc ‖chartJacobian S c f (q i).1‖ ^ 2 ≤ (1 + ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 1 + (2 * ε + ε ^ 2) := by ring
  · rw [Set.indicator_of_notMem hq, mul_zero, add_zero, chartJacobian_eq_id hfit hR hid hq]
    calc ‖ContinuousLinearMap.id ℝ Phys‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le 2
      _ = 1 := by ring

private theorem integral_comp_configPush
    (hpres : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) {F : SectorConfig n → ℝ} (hF : Measurable F) :
    ∫ q, F (configPush S c f q) ∂fermionConfigMeasure S n =
      ∫ q, F q ∂fermionConfigMeasure S n := by
  have h := integral_map hpres.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map (configPush S c f) (fermionConfigMeasure S n)))
  rw [hpres.map_eq] at h
  exact h.symm

private theorem integral_sum_add_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (a : ℝ) (g : Fin 3 → X → ℝ)
    (hg : ∀ k, Integrable (g k) μ) :
    ∫ q, ∑ k, (g k q + a * A.indicator (g k) q) ∂μ =
      ∑ k, ((∫ q, g k q ∂μ) + a * ∫ q in A, g k q ∂μ) := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun q => g k q + a * A.indicator (g k) q) μ :=
    fun k _ => (hg k).add (((hg k).indicator hA).const_mul a)
  rw [integral_finsetSum _ h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (hg k) (((hg k).indicator hA).const_mul a), integral_const_mul,
    integral_indicator hA]

/-- Integrated bound at particle `i`: measure preservation moves the pushed point back, and the
projected ball is invariant. -/
private theorem integral_pushGrad_le (hfit : ChartFits S ρ) (hR : R < ρ)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (hinj : Function.Injective f)
    (hΨ : Continuous (configPush S c f (n := n))) (hJ : Continuous (chartJacobian S c f))
    (hpres : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n))
    (d : Fin n → Fin 3 → C(SectorConfig n, ℂ)) {ε : ℝ}
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 + ε) (i : Fin n) :
    ∑ j, ∫ q, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      ∑ k, ((∫ q, ‖d i k q‖ ^ 2 ∂fermionConfigMeasure S n) +
        (2 * ε + ε ^ 2) * ∫ q in {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R},
          ‖d i k q‖ ^ 2 ∂fermionConfigMeasure S n) := by
  have hAm : MeasurableSet {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R} :=
    (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_radialCoreBall S c R)
  have hint (g : C(SectorConfig n, ℂ)) :
      Integrable (fun q => ‖g q‖ ^ 2) (fermionConfigMeasure S n) :=
    (g.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨H, hH⟩ : ∃ H : SectorConfig n → ℝ, ∀ q, H q = ∑ k, (‖d i k q‖ ^ 2 +
      (2 * ε + ε ^ 2) * ({q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R}.indicator
        (fun q' => ‖d i k q'‖ ^ 2) q)) := ⟨_, fun _ => rfl⟩
  have hHm : Measurable H := by
    rw [funext hH]
    exact Finset.measurable_sum _ fun k _ => ((d i k).continuous.norm.pow 2).measurable.add
      (measurable_const.mul (((d i k).continuous.norm.pow 2).measurable.indicator hAm))
  have hHint : Integrable H (fermionConfigMeasure S n) := by
    rw [funext hH]
    exact integrable_finsetSum _ fun k _ =>
      (hint (d i k)).add (((hint (d i k)).indicator hAm).const_mul _)
  have hpoint (q : SectorConfig n) :
      ∑ j, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ≤ H (configPush S c f q) := by
    refine (pushGrad_sq_le hfit hR hid hΨ hJ d hbound i q).trans (le_of_eq ?_)
    rw [hH]
    have hmem : configPush S c f q ∈ {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R} ↔
        (q i).1 ∈ radialCoreBall S c R :=
      cellPush_mem_radialCoreBall_iff hfit hR hid hinj (q i).1
    by_cases hq : (q i).1 ∈ radialCoreBall S c R
    · rw [Set.indicator_of_mem hq, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (hmem.mpr hq)]
      ring
    · rw [Set.indicator_of_notMem hq, mul_zero, add_zero, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_notMem (fun h => hq (hmem.mp h)), mul_zero, add_zero]
  have h1 : ∑ j, ∫ q, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ∂fermionConfigMeasure S n =
      ∫ q, ∑ j, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ∂fermionConfigMeasure S n :=
    (integral_finsetSum _ fun j _ => hint _).symm
  have h2 : ∫ q, ∑ j, ‖pushGrad S c f hΨ hJ d i j q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      ∫ q, H (configPush S c f q) ∂fermionConfigMeasure S n :=
    integral_mono (integrable_finsetSum _ fun j _ => hint _)
      (hpres.integrable_comp_of_integrable hHint) hpoint
  have h3 : ∫ q, H (configPush S c f q) ∂fermionConfigMeasure S n =
      ∫ q, H q ∂fermionConfigMeasure S n := integral_comp_configPush hpres hHm
  have h4 : ∫ q, H q ∂fermionConfigMeasure S n =
      ∑ k, ((∫ q, ‖d i k q‖ ^ 2 ∂fermionConfigMeasure S n) +
        (2 * ε + ε ^ 2) * ∫ q in {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R},
          ‖d i k q‖ ^ 2 ∂fermionConfigMeasure S n) := by
    rw [funext hH]
    exact integral_sum_add_indicator _ hAm _ (fun k q => ‖d i k q‖ ^ 2) fun k => hint (d i k)
  rw [h1, ← h4, ← h3]
  exact h2

/-- The kinetic comparison for the pull-back of a trigonometric polynomial. -/
private theorem pushRep_kin_le (hfit : ChartFits S ρ) (hR : R < ρ) (hf : ContDiff ℝ 1 f)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (hinj : Function.Injective f)
    (hΨ : Continuous (configPush S c f (n := n))) (hJ : Continuous (chartJacobian S c f))
    (hpres : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) {ε : ℝ} (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 + ε)
    (u : C(SectorConfig n, ℂ)) (hu : FlowSmoothRepresentative u) :
    2 * (sectorKin S (continuousSectorLp S (pushRep S c f hΨ u))
        (continuousSectorLp S (pushRep S c f hΨ u))).re ≤
      2 * (sectorKin S (continuousSectorLp S u) (continuousSectorLp S u)).re +
        (2 * ε + ε ^ 2) *
          (kineticBudget S (radialCoreBall S c R) (continuousSectorLp S u)).toReal := by
  have hd := flowCoreGradient_correct S u hu
  have hae (i : Fin n) (k : Fin 3) :
      (∫ q in {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R},
        ‖continuousSectorLp S (flowCoreGradient S u hu i k) q‖ ^ 2 ∂fermionConfigMeasure S n) =
      ∫ q in {q : SectorConfig n | (q i).1 ∈ radialCoreBall S c R},
        ‖flowCoreGradient S u hu i k q‖ ^ 2 ∂fermionConfigMeasure S n := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (fermionConfigMeasure S n) (flowCoreGradient S u hu i k))] with q hq
    rw [hq]
  rw [sectorKin_of_classicalGradient S _ _ (pushRep_hasGradient hfit hR hf hid hΨ hJ u hu),
    sectorKin_of_classicalGradient S u _ hd,
    kineticBudget_toReal S (measurableSet_radialCoreBall S c R)]
  simp_rw [hardySectorGradient_of_classicalGradient S u _ hd, hae]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact integral_pushGrad_le hfit hR hid hinj hΨ hJ hpres _ hbound i

end Comparison

/-- **Kinetic comparison for a one-body map.** Let `f` be a `C¹` injective map of physical
space that is the identity outside the ball of radius `R` about `c`, with `R` below a fitting
radius, and whose derivative has norm at most `1 + ε` everywhere. If the induced configuration
map preserves the configuration measure, the pull-back of a form vector `w` is a form vector,
and its kinetic form exceeds that of `w` by at most `(ε + ε²/2)` times the kinetic budget of
the projected ball. -/
theorem kinetic_transport_map (S : Lattice) (c : Phys) (R ρ ε : ℝ) (f : Phys → Phys)
    (hfit : ChartFits S ρ) (hR : R < ρ) (hf : ContDiff ℝ 1 f)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (hinj : Function.Injective f)
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 + ε) (n : ℕ)
    (h : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) (w : SpaceSpinL2 S n) (hw : sectorMemH1 S w) :
    sectorMemH1 S (configPull S c f h w) ∧
      (sectorKin S (configPull S c f h w) (configPull S c f h w)).re - (sectorKin S w w).re ≤
        (ε + ε ^ 2 / 2) * (kineticBudget S (radialCoreBall S c R) w).toReal := by
  have hΨ : Continuous (configPush S c f (n := n)) := continuous_configPush hfit hR hf hid
  have hJ : Continuous (chartJacobian S c f) := continuous_chartJacobian hfit hR hf hid
  have hBm : MeasurableSet (radialCoreBall S c R) := measurableSet_radialCoreBall S c R
  have hX : Tendsto (fun M => configPull S c f h (sectorTruncate S M w)) atTop
      (𝓝 (configPull S c f h w)) :=
    ((configPull S c f h).continuous.tendsto _).comp (sectorTruncate_tendsto_L2 S w)
  have heq (M : ℕ) : configPull S c f h (sectorTruncate S M w) =
      continuousSectorLp S (pushRep S c f hΨ (truncateRepresentative S M w)) := by
    rw [pushRep_toLp hΨ h, truncateRepresentative_toLp]
  have hmem (M : ℕ) : sectorMemH1 S (configPull S c f h (sectorTruncate S M w)) := by
    rw [heq]
    exact classicalGradient_memH1 S _ _ (pushRep_hasGradient hfit hR hf hid hΨ hJ _
      (truncateRepresentative_smooth S M w))
  have hle (M : ℕ) : (sectorKin S (configPull S c f h (sectorTruncate S M w))
      (configPull S c f h (sectorTruncate S M w))).re ≤
      (sectorKin S w w).re + (ε + ε ^ 2 / 2) *
        (kineticBudget S (radialCoreBall S c R) (sectorTruncate S M w)).toReal := by
    have h1 := pushRep_kin_le hfit hR hf hid hinj hΨ hJ h hbound
      (truncateRepresentative S M w) (truncateRepresentative_smooth S M w)
    rw [← heq, truncateRepresentative_toLp] at h1
    have h2 := sectorKin_truncate_le S M hw
    have h3 : (2 * ε + ε ^ 2) *
        (kineticBudget S (radialCoreBall S c R) (sectorTruncate S M w)).toReal =
        2 * ((ε + ε ^ 2 / 2) *
          (kineticBudget S (radialCoreBall S c R) (sectorTruncate S M w)).toReal) := by ring
    linarith
  have hb : Tendsto (fun M => (sectorKin S w w).re + (ε + ε ^ 2 / 2) *
      (kineticBudget S (radialCoreBall S c R) (sectorTruncate S M w)).toReal) atTop
      (𝓝 ((sectorKin S w w).re + (ε + ε ^ 2 / 2) *
        (kineticBudget S (radialCoreBall S c R) w).toReal)) :=
    ((kineticBudget_truncate_tendsto S hBm w hw).const_mul _).const_add _
  obtain ⟨hmemX, hleX⟩ := sectorKin_le_of_tendsto S hX hmem hle hb
  exact ⟨hmemX, by linarith⟩

/-- **(F2) Kinetic comparison (P11).** For a volume-preserving local flow whose support ball
lies strictly inside a fitting radius, the pulled-back vector stays in the form domain and its
kinetic form exceeds that of `w` by at most `(ε + ε²/2)` times the kinetic budget of the flow
ball, where `ε = exp(K|t|) - 1`. Regularity: `w ∈ H¹` only. -/
theorem kinetic_transport :
    ∀ (S : Lattice) (c : Phys) (R ρ V K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys),
    LocalFlow c R V K K₂ v φ → 0 ≤ R → R < ρ → ChartFits S ρ →
    ∀ (t : ℝ) (n : ℕ)
      (h : MeasurePreserving (configPush S c (φ (-t)) (n := n)) (fermionConfigMeasure S n)
        (fermionConfigMeasure S n)) (w : SpaceSpinL2 S n), sectorMemH1 S w →
      sectorMemH1 S (configPull S c (φ (-t)) h w) ∧
      (sectorKin S (configPull S c (φ (-t)) h w) (configPull S c (φ (-t)) h w)).re -
          (sectorKin S w w).re ≤
        (distortion K t + distortion K t ^ 2 / 2) *
          (kineticBudget S (radialCoreBall S c R) w).toReal := by
  intro S c R ρ V K K₂ v φ hL _ hR hfit t n h w hw
  refine kinetic_transport_map S c R ρ (distortion K t) (φ (-t)) hfit hR
    (hL.isFlow.contDiff_one hL.isField (-t))
    (fun x hx => hL.isFlow.apply_of_eq_zero hL.isField (hL.support x hx) (-t))
    (hL.isFlow.bijective hL.isField (-t)).injective (fun x => ?_) n h w hw
  have h1 := hL.isFlow.norm_fderiv_le hL.isField (-t) x
  rw [abs_neg] at h1
  unfold distortion
  linarith

end Transport

end ThermalCrystals.Ground
