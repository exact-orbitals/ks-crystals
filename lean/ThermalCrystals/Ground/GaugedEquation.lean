module

public import ThermalCrystals.Ground.FirstTagGauge
public import ThermalCrystals.Ground.LiftCutoffPlateau
public import ThermalCrystals.Ground.TailEquation

/-! # The column equation in the cusp gauge of the first tag

If `w` solves the column equation with the source `g` in a region where the cutoff `χ` is one, then
`h = χ e^(κ ‖x‖) w` solves it there with the source `e^(κ ‖x‖) g + (κ² / 2) h - κ (∂_r h + h / r)`,
where `r = ‖x‖` (`ColumnEquation.gauge`). -/

set_option linter.unusedSectionVars false


@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Local

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Where a column of finite energy vanishes, its gradient vanishes. -/
theorem energyGradient_zero_off {I : F →L[ℝ] H} {C : Set (Euclid n)} (closed : IsClosed C)
    {θ : energyGraph n I}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ C → energyValue I θ z = 0) (i : Fin n) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ C → energyGradient I i θ z = 0 := by
  have weak : HasWeakDerivative Cᶜ {i} (energyValue I θ) (energyGradient I i θ) :=
    hasWeakDerivative_single.mpr fun φ _ =>
      (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I θ) i).weak φ
  exact weak.unique closed.isOpen_compl (Lp.locallyL2 _) locallyL2_zero
    (HasWeakDerivative.zero.congr_left zero)

/-- A bounded factor preserves local square integrability. -/
theorem LocallyL2.bounded {U : Set (Euclid n)} {f : Euclid n → H} (hf : LocallyL2 U f)
    {a : Euclid n → ℝ} (meas : Measurable a) {C : ℝ} (bound : ∀ z, |a z| ≤ C) :
    LocallyL2 U fun z => a z • f z := by
  intro φ hφ
  have : (fun z => φ z • a z • f z) = fun z => a z • φ z • f z := funext fun z => smul_comm _ _ _
  rw [this]
  refine (hf φ hφ).of_le_mul (c := C) (meas.aestronglyMeasurable.smul (hf φ hφ).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)

/-- A cut multiplier is symmetric. -/
theorem inner_cutFunction_comm {χ : Cutoff n} {a : Euclid n → ℝ} {u v : Column n H}
    (hu : LocallyL2 univ fun z => a z • u z) (hv : LocallyL2 univ fun z => a z • v z) :
    inner ℝ (cutFunction χ fun z => a z • u z) v = inner ℝ u (cutFunction χ fun z => a z • v z) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cutFunction_ae hu (subset_univ (tsupport (⇑χ))),
    cutFunction_ae hv (subset_univ (tsupport (⇑χ)))] with z h₁ h₂
  rw [h₁, h₂]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]

/-- Columns with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_ae {u v : Column n H}
    (h : ∀ᵐ z ∂(volume : Measure (Euclid n)), u z = 0 ∨ v z = 0) : inner ℝ u v = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae (h.mono fun z hz => ?_)
  obtain hz | hz := hz <;> simp [hz]

end Local

section Fields

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f g : Euclid 6 → H}

theorem abs_direction_le (k : Fin 3) (z : Euclid 6) : |tagX z k / ‖tagX z‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (PiLp.norm_apply_le (tagX z) k) (norm_nonneg _)

/-- A coordinate of the unit vector `x / ‖x‖` is measurable. -/
theorem measurable_direction (k : Fin 3) : Measurable fun z : Euclid 6 => tagX z k / ‖tagX z‖ :=
  ((EuclideanSpace.proj k : Phys →L[ℝ] ℝ).continuous.comp tagX.continuous).measurable.div
    tagX.continuous.norm.measurable

theorem LocallyL2.gauge {U : Set (Euclid 6)} (openU : IsOpen U) (hf : LocallyL2 U f) (κ : ℝ) :
    LocallyL2 U fun z => gauge κ z • f z :=
  hf.field (m := fun z => LiftRegularity.gauge κ z • ContinuousLinearMap.id ℝ H) openU
    ((continuous_gauge κ).smul continuous_const).continuousOn

theorem LocallyL2.gaugeSlope {U : Set (Euclid 6)} (openU : IsOpen U) (hf : LocallyL2 U f) (κ : ℝ)
    (i : Fin 6) : LocallyL2 U fun z => gaugeSlope κ i z • f z := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
  · refine (((hf.gauge openU κ).bounded (measurable_direction k) (abs_direction_le k)).fibre
      (κ • ContinuousLinearMap.id ℝ H)).congr (.of_forall fun z _ => ?_)
    simp only [gaugeSlope_letterX, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    ring
  · simpa only [gaugeSlope_letterY, zero_smul] using locallyL2_zero

/-- The gradient of the gauged function. -/
def gaugeGradient (κ : ℝ) (i : Fin 6) (f g : Euclid 6 → H) (z : Euclid 6) : H :=
  gaugeSlope κ i z • f z + gauge κ z • g z

theorem LocallyL2.gaugeGradient (hf : LocallyL2 univ f) (hg : LocallyL2 univ g) (κ : ℝ)
    (i : Fin 6) : LocallyL2 univ (gaugeGradient κ i f g) :=
  (hf.gaugeSlope isOpen_univ κ i).add (hg.gauge isOpen_univ κ)

/-- The product rule for the gauge, through the axis. -/
theorem HasWeakDerivative.gauge_univ (κ : ℝ) {i : Fin 6} (hf : LocallyL2 univ f)
    (hg : LocallyL2 univ g) (weak : HasWeakDerivative univ {i} f g) :
    HasWeakDerivative univ {i} (fun z => LiftRegularity.gauge κ z • f z)
      (gaugeGradient κ i f g) := by
  have openU : IsOpen (univ ∩ {z : Euclid 6 | tagX z ≠ 0}) :=
    isOpen_univ.inter (isOpen_ne_fun tagX.continuous continuous_const)
  refine .of_punctured isOpen_univ tagX tagX_ne_zero (hf.gauge isOpen_univ κ)
    (hf.gaugeGradient hg κ i) inv_tagX_memLp ?_
  have := (weak.mono (subset_univ _)).gauge openU (fun z hz => hz.2) κ 0
    (hf.mono (subset_univ _)) (hg.mono (subset_univ _))
  simp only [sub_zero] at this
  exact this

/-- The derivative of `(x_k / ‖x‖) f` along `x_k`. -/
def directionGradient (k : Fin 3) (f g : Euclid 6 → H) (z : Euclid 6) : H :=
  (‖tagX z‖⁻¹ * (1 - (tagX z k / ‖tagX z‖) ^ 2)) • f z + (tagX z k / ‖tagX z‖) • g z

private theorem hasDerivAt_direction (k : Fin 3) {z : Euclid 6} (hz : tagX z ≠ 0) :
    HasDerivAt (fun t : ℝ => tagX (z + t • EuclideanSpace.single (letterX k) (1:ℝ)) k /
      ‖tagX (z + t • EuclideanSpace.single (letterX k) (1:ℝ))‖)
      (‖tagX z‖⁻¹ * (1 - (tagX z k / ‖tagX z‖) ^ 2)) 0 := by
  have pos : 0 < ‖tagX z‖ := norm_pos_iff.mpr hz
  have line : HasDerivAt (fun t : ℝ => tagX (z + t • EuclideanSpace.single (letterX k) (1:ℝ)))
      (EuclideanSpace.single k (1:ℝ)) 0 := by
    simp only [map_add, map_smul, tagX_single_letterX]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single k (1:ℝ))).const_add
      (tagX z)
  have norm : HasDerivAt (fun t : ℝ => ‖tagX (z + t • EuclideanSpace.single (letterX k) (1:ℝ))‖)
      (tagX z k / ‖tagX z‖) 0 := by
    have := line.norm_sq.sqrt (by simpa using hz)
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at this
    convert this using 1
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    field_simp
  have coord : HasDerivAt (fun t : ℝ => tagX (z + t • EuclideanSpace.single (letterX k) (1:ℝ)) k)
      1 0 := by
    have := (EuclideanSpace.proj k : Phys →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) line
    exact this.congr_deriv (by simp)
  have := coord.div norm (by simpa using hz)
  simp only [zero_smul, add_zero] at this
  exact this.congr_deriv (by field_simp)

private theorem abs_directionSlope_le (k : Fin 3) (z : Euclid 6) :
    |1 - (tagX z k / ‖tagX z‖) ^ 2| ≤ 1 := by
  have := (sq_le_one_iff_abs_le_one _).mpr (abs_direction_le k z)
  rw [abs_of_nonneg (by linarith)]
  linarith [sq_nonneg (tagX z k / ‖tagX z‖)]

theorem LocallyL2.directionGradient {g : Fin 3 → Euclid 6 → H} (hf : LocallyL2 univ f)
    (hg : ∀ k, LocallyL2 univ (g k)) (weak : ∀ k, HasWeakDerivative univ {letterX k} f (g k))
    (k : Fin 3) : LocallyL2 univ (directionGradient k f (g k)) := by
  refine LocallyL2.add ?_ ((hg k).bounded (measurable_direction k) (abs_direction_le k))
  have meas : Measurable fun z : Euclid 6 => 1 - (tagX z k / ‖tagX z‖) ^ 2 :=
    measurable_const.sub ((measurable_direction k).pow_const 2)
  refine ((hardy_tagX hf hg weak).1.bounded meas (abs_directionSlope_le k)).congr
    (.of_forall fun z _ => ?_)
  rw [smul_smul, mul_comm]

private theorem continuousOn_direction (k : Fin 3) {U : Set (Euclid 6)}
    (off : ∀ z ∈ U, ‖tagX z‖ ≠ 0) :
    ContinuousOn (fun z : Euclid 6 => tagX z k / ‖tagX z‖) U :=
  ((EuclideanSpace.proj k : Phys →L[ℝ] ℝ).continuous.comp tagX.continuous).continuousOn.div
    tagX.continuous.norm.continuousOn off

private theorem continuousOn_directionSlope (k : Fin 3) {U : Set (Euclid 6)}
    (off : ∀ z ∈ U, ‖tagX z‖ ≠ 0) :
    ContinuousOn (fun z : Euclid 6 => ‖tagX z‖⁻¹ * (1 - (tagX z k / ‖tagX z‖) ^ 2)) U :=
  (tagX.continuous.norm.continuousOn.inv₀ off).mul
    (continuousOn_const.sub ((continuousOn_direction k off).pow 2))

/-- The product rule for a scalar factor. -/
private theorem scalar_field {a a' : Euclid 6 → ℝ} {g : Euclid 6 → H} {i : Fin 6}
    {U : Set (Euclid 6)} (openU : IsOpen U) (cont : ContinuousOn a U) (cont' : ContinuousOn a' U)
    (deriv : ∀ z ∈ U, HasDerivAt (fun t : ℝ => a (z + t • EuclideanSpace.single i (1:ℝ))) (a' z) 0)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g) (weak : HasWeakDerivative U {i} f g) :
    HasWeakDerivative U {i} (fun z => a z • f z) fun z => a' z • f z + a z • g z :=
  weak.field (m := fun z => a z • ContinuousLinearMap.id ℝ H)
    (m' := fun z => a' z • ContinuousLinearMap.id ℝ H) openU (cont.smul continuousOn_const)
    (cont'.smul continuousOn_const)
    (fun z hz => (deriv z hz).smul_const (ContinuousLinearMap.id ℝ H)) hf hg

private theorem direction_field {g : Euclid 6 → H} {k : Fin 3} {U : Set (Euclid 6)} (openU : IsOpen U)
    (off : ∀ z ∈ U, tagX z ≠ 0) (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (weak : HasWeakDerivative U {letterX k} f g) :
    HasWeakDerivative U {letterX k} (fun z => (tagX z k / ‖tagX z‖) • f z)
      (directionGradient k f g) :=
  have off' (z) (hz : z ∈ U) : ‖tagX z‖ ≠ 0 := norm_ne_zero_iff.mpr (off z hz)
  scalar_field openU (continuousOn_direction k off') (continuousOn_directionSlope k off')
    (fun z hz => hasDerivAt_direction k (off z hz)) hf hg weak

/-- The product rule for a coordinate of the unit vector, through the axis. -/
theorem HasWeakDerivative.direction {g : Fin 3 → Euclid 6 → H} (hf : LocallyL2 univ f)
    (hg : ∀ k, LocallyL2 univ (g k)) (weak : ∀ k, HasWeakDerivative univ {letterX k} f (g k))
    (k : Fin 3) : HasWeakDerivative univ {letterX k} (fun z => (tagX z k / ‖tagX z‖) • f z)
      (directionGradient k f (g k)) := by
  have openU : IsOpen (univ ∩ {z : Euclid 6 | tagX z ≠ 0}) :=
    isOpen_univ.inter (isOpen_ne_fun tagX.continuous continuous_const)
  exact .of_punctured isOpen_univ tagX tagX_ne_zero
    (hf.bounded (measurable_direction k) (abs_direction_le k)) (hf.directionGradient hg weak k)
    inv_tagX_memLp (direction_field openU (fun z hz => hz.2) (hf.mono (subset_univ _))
      ((hg k).mono (subset_univ _)) ((weak k).mono (subset_univ _)))

end Fields

section Equation

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {U : Set (Euclid 6)} {κ₀ ζ : ℝ} {g : Euclid 6 → H}
  {w θ : energyGraph 6 I} {χ : Cutoff 6}

private theorem value_weak (w : energyGraph 6 I) (i : Fin 6) :
    HasWeakDerivative univ {i} (energyValue I w) (energyGradient I i w) :=
  hasWeakDerivative_single.mpr fun φ _ =>
    (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I w) i).weak φ

private theorem gauged_value (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff 6) (w : energyGraph 6 I) :
    I.compLpL 2 volume (cutFunction χ fun z => gauge κ z • energyTransverse I w z) =
      cutFunction χ fun z => gauge κ z • energyValue I w z := by
  refine Lp.ext ?_
  filter_upwards [I.coeFn_compLpL (cutFunction χ fun z => gauge κ z • energyTransverse I w z),
    cutFunction_ae ((Lp.locallyL2 (energyTransverse I w)).gauge isOpen_univ κ)
      (subset_univ (tsupport (⇑χ))),
    cutFunction_ae ((Lp.locallyL2 (energyValue I w)).gauge isOpen_univ κ)
      (subset_univ (tsupport (⇑χ))), I.coeFn_compLpL (energyTransverse I w)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, map_smul, map_smul, ← h₄]
  rfl

/-- The gradient of `χ e^(κ ‖x‖) u`, as a column. -/
def gaugeRow (κ : ℝ) (χ : Cutoff 6) (i : Fin 6) (u g : Column 6 H) : Column 6 H :=
  cutFunction (cutDeriv i χ) (fun z => gauge κ z • u z) + cutFunction χ (gaugeGradient κ i u g)

private theorem gaugeRow_derivative {u g : Column 6 H} {i : Fin 6} (κ : ℝ) (χ : Cutoff 6)
    (weak : HasWeakDerivative univ {i} u g) :
    HasCoordinateDerivative i (cutFunction χ fun z => gauge κ z • u z) (gaugeRow κ χ i u g) := by
  have hu : LocallyL2 univ (u : Euclid 6 → H) := Lp.locallyL2 u
  have hg : LocallyL2 univ (g : Euclid 6 → H) := Lp.locallyL2 g
  have weak' : HasWeakDerivative univ {i} (fun z => gauge κ z • u z) (gaugeGradient κ i u g) :=
    weak.gauge_univ κ hu hg
  exact weak'.cut (hu.gauge isOpen_univ κ) (hu.gaugeGradient hg κ i) (subset_univ _)

private theorem gauged_weakGradient (κ : ℝ) (χ : Cutoff 6) (w : energyGraph 6 I) :
    HasHilbertWeakGradientN (cutFunction χ fun z => gauge κ z • energyValue I w z)
      fun i => gaugeRow κ χ i (energyValue I w) (energyGradient I i w) :=
  HasCoordinateDerivative.weakGradient fun i =>
    gaugeRow_derivative κ χ (value_weak w i)

theorem gauged_rows (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff 6) (w : energyGraph 6 I) :
    HasHilbertWeakGradientN
      (I.compLpL 2 volume (cutFunction χ fun z => gauge κ z • energyTransverse I w z))
      fun i => gaugeRow κ χ i (energyValue I w) (energyGradient I i w) :=
  (gauged_value I κ χ w).symm ▸ gauged_weakGradient κ χ w

/-- The column `χ e^(κ ‖x‖) w`, as a column of finite energy. -/
def gaugeEnergy (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff 6) (w : energyGraph 6 I) : energyGraph 6 I :=
  energyOf I (cutFunction χ fun z => gauge κ z • energyTransverse I w z)
    (fun i => gaugeRow κ χ i (energyValue I w) (energyGradient I i w)) (gauged_rows I κ χ w)

/-- The value of `χ e^(κ ‖x‖) w`. -/
theorem gaugeEnergy_value (κ : ℝ) (w : energyGraph 6 I) :
    energyValue I (gaugeEnergy I κ χ w) = cutFunction χ fun z => gauge κ z • energyValue I w z :=
  gauged_value I κ χ w

/-- The gradient of `χ e^(κ ‖x‖) w`. -/
theorem gaugeEnergy_gradient (κ : ℝ) (w : energyGraph 6 I) (i : Fin 6) :
    energyGradient I i (gaugeEnergy I κ χ w) =
      gaugeRow κ χ i (energyValue I w) (energyGradient I i w) := gradientRow_energyRows _ _ i

/-- The cut function of a sum. -/
theorem cutFunction_add {n : ℕ} {f g : Euclid n → H} (hf : LocallyL2 univ f) (hg : LocallyL2 univ g)
    (φ : Cutoff n) : cutFunction φ (fun z => f z + g z) = cutFunction φ f + cutFunction φ g := by
  refine Lp.ext ?_
  filter_upwards [cutFunction_ae (hf.add hg) (subset_univ (tsupport (⇑φ))),
    cutFunction_ae hf (subset_univ (tsupport (⇑φ))), cutFunction_ae hg (subset_univ
      (tsupport (⇑φ))), Lp.coeFn_add (cutFunction φ f) (cutFunction φ g)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, smul_add]

/-- The derivative of the cutoff vanishes on the support of the test function. -/
private theorem inner_edge {n : ℕ} {U C : Set (Euclid n)} (openU : IsOpen U) (sub : C ⊆ U)
    {χ : Cutoff n} (one : ∀ z ∈ U, χ z = 1) (i : Fin n) {f : Euclid n → H} (hf : LocallyL2 univ f)
    {v : Column n H} (hv : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ C → v z = 0) :
    inner ℝ (cutFunction (cutDeriv i χ) f) v = 0 := by
  refine inner_eq_zero_of_ae ?_
  filter_upwards [cutFunction_ae hf (subset_univ (tsupport (⇑(cutDeriv i χ)))), hv] with z h₁ h₂
  by_cases hz : z ∈ C
  · left
    rw [h₁, cutDeriv_eq_zero_of_plateau χ openU one (sub hz) i, zero_smul]
  · exact .inr (h₂ hz)

private theorem inner_gaugeRow {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) (i : Fin 6) (u g : Column 6 H) {v : Column 6 H}
    (hv : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0) :
    inner ℝ (gaugeRow κ χ i u g) v = inner ℝ (cutFunction χ fun z => gaugeSlope κ i z • u z) v +
      inner ℝ (cutFunction χ fun z => gauge κ z • g z) v := by
  have hu : LocallyL2 univ (u : Euclid 6 → H) := Lp.locallyL2 u
  have hg : LocallyL2 univ (g : Euclid 6 → H) := Lp.locallyL2 g
  rw [gaugeRow, inner_add_left, inner_edge openU sub one i (hu.gauge isOpen_univ κ) hv, zero_add,
    ← inner_add_left]
  exact congrArg (inner ℝ · v)
    (cutFunction_add (hu.gaugeSlope isOpen_univ κ i) (hg.gauge isOpen_univ κ) χ)

/-- Integration by parts for a coordinate of the unit vector. -/
private theorem inner_direction {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) {f : Euclid 6 → H} {g : Fin 3 → Euclid 6 → H} (hf : LocallyL2 univ f)
    (hg : ∀ k, LocallyL2 univ (g k)) (weak : ∀ k, HasWeakDerivative univ {letterX k} f (g k))
    (k : Fin 3) {v v' : Column 6 H} (hv : HasCoordinateDerivative (letterX k) v v')
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0) :
    inner ℝ (cutFunction χ fun z => (tagX z k / ‖tagX z‖) • f z) v' =
      -inner ℝ (cutFunction χ (directionGradient k f (g k))) v := by
  have loc : LocallyL2 univ fun z => (tagX z k / ‖tagX z‖) • f z :=
    hf.bounded (measurable_direction k) (abs_direction_le k)
  have parts := ((HasWeakDerivative.direction hf hg weak k).cut loc
    (hf.directionGradient hg weak k) (φ := χ) (subset_univ _)).inner_eq_neg hv
  rw [inner_add_left, inner_edge openU sub one _ loc zero, zero_add] at parts
  rw [parts, neg_neg]

private theorem cutFunction_smul {n : ℕ} {f : Euclid n → H} (hf : LocallyL2 univ f) (κ : ℝ)
    (φ : Cutoff n) : cutFunction φ (fun z => κ • f z) = κ • cutFunction φ f := by
  refine Lp.ext ?_
  filter_upwards [cutFunction_ae (hf.fibre (κ • ContinuousLinearMap.id ℝ H))
      (subset_univ (tsupport (⇑φ))), cutFunction_ae hf (subset_univ (tsupport (⇑φ))),
    Lp.coeFn_smul κ (cutFunction φ f)] with z h₁ h₂ h₃
  rw [h₃, Pi.smul_apply, h₂, smul_comm κ]
  exact h₁

private theorem slope_smul (κ : ℝ) (k : Fin 3) (f : Euclid 6 → H) :
    (fun z => gaugeSlope κ (letterX k) z • f z) =
      fun z => κ • (tagX z k / ‖tagX z‖) • gauge κ z • f z := by
  funext z
  rw [gaugeSlope_letterX, smul_smul, smul_smul]

/-- The first-order terms of the gauged equation, along `x_k`. -/
def gaugeCommutator (κ : ℝ) (χ : Cutoff 6) (k : Fin 3) (u g : Column 6 H) : Column 6 H :=
  cutFunction χ (directionGradient k (fun z => gauge κ z • u z)
      (gaugeGradient κ (letterX k) u g)) +
    cutFunction χ fun z => (tagX z k / ‖tagX z‖) • gauge κ z • g z

/-- The gauge passes from one gradient to the other, up to the derivative of the gauge. -/
private theorem inner_gaugeRow_comm {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) (i : Fin 6) (u g : Column 6 H) {v g' : Column 6 H}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0)
    (zero' : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → g' z = 0) :
    inner ℝ (gaugeRow κ χ i u g) g' = inner ℝ g (gaugeRow κ χ i v g') +
      (inner ℝ (cutFunction χ fun z => gaugeSlope κ i z • u z) g' -
        inner ℝ (cutFunction χ fun z => gaugeSlope κ i z • g z) v) := by
  have loc (f : Column 6 H) : LocallyL2 univ (f : Euclid 6 → H) := Lp.locallyL2 f
  have slope (f : Column 6 H) := (loc f).gaugeSlope isOpen_univ κ i
  have gauged (f : Column 6 H) := (loc f).gauge isOpen_univ κ
  have edge : cutFunction (cutDeriv i χ) (fun z => gauge κ z • v z) = 0 := by
    refine Lp.ext ?_
    filter_upwards [cutFunction_ae (gauged v) (subset_univ (tsupport (⇑(cutDeriv i χ)))), zero,
      Lp.coeFn_zero H 2 (volume : Measure (Euclid 6))] with z h₁ h₂ h₃
    rw [h₁, h₃, Pi.zero_apply]
    by_cases hz : z ∈ C
    · rw [cutDeriv_eq_zero_of_plateau χ openU one (sub hz) i, zero_smul]
    · rw [h₂ hz, smul_zero, smul_zero]
  have row : gaugeRow κ χ i v g' = cutFunction χ (fun z => gaugeSlope κ i z • v z) +
      cutFunction χ fun z => gauge κ z • g' z := by
    rw [gaugeRow, edge, zero_add]
    exact cutFunction_add (slope v) (gauged g') χ
  rw [inner_gaugeRow openU sub one κ i u g zero', row, inner_add_right,
    ← inner_cutFunction_comm (slope g) (slope v), ← inner_cutFunction_comm (gauged g) (gauged g')]
  ring

private theorem gradient_letterY {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) (k : Fin 3) (u g : Column 6 H) {v g' : Column 6 H}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0)
    (zero' : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → g' z = 0) :
    inner ℝ (gaugeRow κ χ (letterY k) u g) g' = inner ℝ g (gaugeRow κ χ (letterY k) v g') := by
  have none (f v : Column 6 H) :
      inner ℝ (cutFunction χ fun z => gaugeSlope κ (letterY k) z • f z) v = 0 := by
    refine inner_eq_zero_of_ae ?_
    filter_upwards [cutFunction_ae ((Lp.locallyL2 f).gaugeSlope isOpen_univ κ (letterY k))
      (subset_univ (tsupport (⇑χ)))] with z h
    left
    rw [h, gaugeSlope_letterY, zero_smul, smul_zero]
  rw [inner_gaugeRow_comm openU sub one κ _ u g zero zero', none, none, sub_zero, add_zero]

private theorem gradient_letterX {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) {u v : Column 6 H} {g : Fin 3 → Column 6 H} {g' : Column 6 H}
    {k : Fin 3} (weak : ∀ k, HasWeakDerivative univ {letterX k} u (g k))
    (hv : HasCoordinateDerivative (letterX k) v g')
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0)
    (zero' : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → g' z = 0) :
    inner ℝ (gaugeRow κ χ (letterX k) u (g k)) g' =
      inner ℝ (g k) (gaugeRow κ χ (letterX k) v g') -
        κ * inner ℝ (gaugeCommutator κ χ k u (g k)) v := by
  have loc (f : Column 6 H) : LocallyL2 univ (f : Euclid 6 → H) := Lp.locallyL2 f
  have direction (f : Column 6 H) :
      LocallyL2 univ fun z => (tagX z k / ‖tagX z‖) • gauge κ z • f z :=
    ((loc f).gauge isOpen_univ κ).bounded (measurable_direction k) (abs_direction_le k)
  have parts := inner_direction openU sub one ((loc u).gauge isOpen_univ κ)
    (fun k => (loc u).gaugeGradient (loc (g k)) κ (letterX k))
    (fun k => (weak k).gauge_univ κ (loc u) (loc (g k))) k hv zero
  rw [inner_gaugeRow_comm openU sub one κ _ u (g k) zero zero', slope_smul, slope_smul,
    cutFunction_smul (direction u), cutFunction_smul (direction (g k)), real_inner_smul_left,
    real_inner_smul_left, parts, gaugeCommutator, inner_add_left]
  ring

private theorem sum_letters {M : Type*} [AddCommMonoid M] (a : Fin 6 → M) :
    ∑ i, a i = ∑ k, a (letterX k) + ∑ k, a (letterY k) := Fin.sum_univ_add (a := 3) (b := 3) a

private theorem gradient_sum {U C : Set (Euclid 6)} (openU : IsOpen U) (sub : C ⊆ U)
    (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) {u v : Column 6 H} {g g' : Fin 6 → Column 6 H}
    (weak : ∀ i, HasWeakDerivative univ {i} u (g i)) (hv : ∀ i, HasCoordinateDerivative i v (g' i))
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → v z = 0)
    (zero' : ∀ i, ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → g' i z = 0) :
    ∑ i, inner ℝ (gaugeRow κ χ i u (g i)) (g' i) = ∑ i, inner ℝ (g i) (gaugeRow κ χ i v (g' i)) -
      κ * ∑ k, inner ℝ (gaugeCommutator κ χ k u (g (letterX k))) v := by
  rw [sum_letters, sum_letters]
  have first (k : Fin 3) := gradient_letterX openU sub one κ (g := fun k => g (letterX k)) (k := k)
    (fun k => weak (letterX k)) (hv (letterX k)) zero (zero' _)
  have second (k : Fin 3) := gradient_letterY openU sub one κ k u (g (letterY k)) zero
    (zero' (letterY k))
  simp only [first, second, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem combine {a b t t' s s' r κ : ℝ} (left : a = t + 1 / 2 * s)
    (right : b = t' + 1 / 2 * s') (transverse : t = t') (gradient : s = s' - κ * r) :
    a = b - κ / 2 * r := by
  rw [left, right, transverse, gradient]
  ring

/-- The energy form of the gauged column. -/
private theorem inner_gaugeEnergy {U C : Set (Euclid 6)} (openU : IsOpen U) (closed : IsClosed C)
    (sub : C ⊆ U) (one : ∀ z ∈ U, χ z = 1) (κ : ℝ)
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → energyValue I θ z = 0) :
    inner ℝ (gaugeEnergy I κ χ w) θ = inner ℝ w (gaugeEnergy I κ χ θ) -
      (κ / 2) * ∑ k, inner ℝ (gaugeCommutator κ χ k (energyValue I w)
        (energyGradient I (letterX k) w)) (energyValue I θ) := by
  have transverse : inner ℝ (energyTransverse I (gaugeEnergy I κ χ w)) (energyTransverse I θ) =
      inner ℝ (energyTransverse I w) (energyTransverse I (gaugeEnergy I κ χ θ)) :=
    inner_cutFunction_comm ((Lp.locallyL2 _).gauge isOpen_univ κ)
      ((Lp.locallyL2 _).gauge isOpen_univ κ)
  have gradient := gradient_sum openU sub one κ (g := fun i => energyGradient I i w)
    (g' := fun i => energyGradient I i θ) (value_weak w)
    (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I θ)) zero
    (energyGradient_zero_off closed zero)
  have left := energy_inner I (gaugeEnergy I κ χ w) θ
  have right := energy_inner I w (gaugeEnergy I κ χ θ)
  simp only [gaugeEnergy_gradient] at left right
  exact combine left right transverse gradient

/-- Where the cutoff is one, the gradient of the cut and gauged column is the gradient of the
gauged function. -/
theorem gaugeRow_ae {U : Set (Euclid 6)} (openU : IsOpen U) (one : ∀ z ∈ U, χ z = 1) (κ : ℝ)
    (i : Fin 6) (u g : Column 6 H) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      gaugeRow κ χ i u g z = gaugeGradient κ i u g z := by
  have hu : LocallyL2 univ (u : Euclid 6 → H) := Lp.locallyL2 u
  have hg : LocallyL2 univ (g : Euclid 6 → H) := Lp.locallyL2 g
  filter_upwards [cutFunction_ae (hu.gauge isOpen_univ κ)
      (subset_univ (tsupport (⇑(cutDeriv i χ)))),
    cutFunction_ae (hu.gaugeGradient hg κ i) (subset_univ (tsupport (⇑χ))),
    Lp.coeFn_add (cutFunction (cutDeriv i χ) fun z => gauge κ z • u z)
      (cutFunction χ (gaugeGradient κ i u g))] with z h₁ h₂ h₃ hz
  rw [gaugeRow, h₃, Pi.add_apply, h₁, h₂, one z hz, cutDeriv_eq_zero_of_plateau χ openU one hz i,
    zero_smul, zero_add, one_smul]

private theorem commutator_algebra (r p κ e : ℝ) (x y : H) :
    (r * (1 - p ^ 2)) • e • x + p • ((κ * p * e) • x + e • y) + p • e • y =
      (r * (1 - p ^ 2) - κ * p ^ 2) • e • x + (2 * p) • ((κ * p * e) • x + e • y) := by
  module

private theorem gaugeCommutator_ae {U : Set (Euclid 6)} (one : ∀ z ∈ U, χ z = 1) (κ : ℝ)
    {u : Column 6 H} {g : Fin 3 → Column 6 H}
    (weak : ∀ k, HasWeakDerivative univ {letterX k} u (g k)) (k : Fin 3) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → gaugeCommutator κ χ k u (g k) z =
      (‖tagX z‖⁻¹ * (1 - (tagX z k / ‖tagX z‖) ^ 2) - κ * (tagX z k / ‖tagX z‖) ^ 2) •
          gauge κ z • u z +
        (2 * (tagX z k / ‖tagX z‖)) • gaugeGradient κ (letterX k) u (g k) z := by
  have hu : LocallyL2 univ (u : Euclid 6 → H) := Lp.locallyL2 u
  have hg (k) : LocallyL2 univ (g k : Euclid 6 → H) := Lp.locallyL2 _
  have first := (hu.gauge isOpen_univ κ).directionGradient
    (fun k => hu.gaugeGradient (hg k) κ (letterX k))
    (fun k => (weak k).gauge_univ κ hu (hg k)) k
  have second : LocallyL2 univ fun z => (tagX z k / ‖tagX z‖) • gauge κ z • g k z :=
    ((hg k).gauge isOpen_univ κ).bounded (measurable_direction k) (abs_direction_le k)
  filter_upwards [cutFunction_ae first (subset_univ (tsupport (⇑χ))),
    cutFunction_ae second (subset_univ (tsupport (⇑χ))),
    Lp.coeFn_add (cutFunction χ (directionGradient k (fun z => gauge κ z • u z)
      (gaugeGradient κ (letterX k) u (g k))))
      (cutFunction χ fun z => (tagX z k / ‖tagX z‖) • gauge κ z • g k z)] with z h₁ h₂ h₃ hz
  rw [gaugeCommutator, h₃, Pi.add_apply, h₁, h₂, one z hz, one_smul, one_smul,
    directionGradient, gaugeGradient, gaugeSlope_letterX]
  exact commutator_algebra _ _ _ _ _ _

/-- The source of the gauged equation, for a column `h` with the gradient `v` along `x`. -/
def gaugedSource (κ : ℝ) (g h : Euclid 6 → H) (v : Fin 3 → Euclid 6 → H) (z : Euclid 6) : H :=
  gauge κ z • g z - κ • (∑ k, (tagX z k / ‖tagX z‖) • v k z + ‖tagX z‖⁻¹ • h z) +
    (κ ^ 2 / 2) • h z

private theorem commutator_sum (p : Fin 3 → ℝ) (unit : ∑ k, p k ^ 2 = 1) (r κ : ℝ) (x : H)
    (y : Fin 3 → H) :
    (κ / 2) • ∑ k, ((r * (1 - p k ^ 2) - κ * p k ^ 2) • x + (2 * p k) • y k) =
      κ • (∑ k, p k • y k + r • x) - (κ ^ 2 / 2) • x := by
  have scalar : ∑ k, (r * (1 - p k ^ 2) - κ * p k ^ 2) = 2 * r - κ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, unit,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  have double : ∑ k, (2 * p k) • y k = (2:ℝ) • ∑ k, p k • y k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, scalar, double]
  module

private theorem direction_unit {z : Euclid 6} (off : tagX z ≠ 0) :
    ∑ k, (tagX z k / ‖tagX z‖) ^ 2 = 1 := by
  have pos : ‖tagX z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr off)
  simp only [div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem source_algebra (e κ κ₀ ζ : ℝ) (q : Fin 3 → ℝ) (g u c h : H) (v : Fin 3 → H)
    (value : h = e • u) : e • (g + κ₀ • u - ζ • ∑ k, q k • v k) - (κ • c - (κ ^ 2 / 2) • h) =
      e • g - κ • c + (κ ^ 2 / 2) • h + κ₀ • h - ζ • ∑ k, q k • e • v k := by
  have sum : ∑ k, q k • e • v k = e • ∑ k, q k • v k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [sum, value]
  module

private theorem coe_sub_smul_sum (a : Column 6 H) (t : ℝ) (b : Fin 3 → Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), (a - t • ∑ k, b k : Column 6 H) z =
      a z - t • ∑ k, b k z := by
  filter_upwards [Lp.coeFn_sub a (t • ∑ k, b k), Lp.coeFn_smul t (∑ k, b k),
    Lp.coeFn_add (b 0 + b 1) (b 2), Lp.coeFn_add (b 0) (b 1)] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, Fin.sum_univ_three, h₃, Pi.add_apply, h₄, Pi.add_apply,
    Fin.sum_univ_three]

/-- Where the cutoff is one, the source of the cut equation is the gauged source. -/
private theorem gaugedSource_ae {U : Set (Euclid 6)} (openU : IsOpen U) (one : ∀ z ∈ U, χ z = 1)
    (κ : ℝ) {G u h : Column 6 H} {v v' : Fin 6 → Column 6 H}
    (weak : ∀ i, HasWeakDerivative univ {i} u (v i))
    (hh : h = cutFunction χ fun z => gauge κ z • u z) (hv : ∀ i, v' i = gaugeRow κ χ i u (v i))
    (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = g z + κ₀ • u z - ζ • ∑ k, (tagY z k / ‖tagY z‖) • v (letterY k) z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      ((cutFunction χ fun z => gauge κ z • G z) - (κ / 2) • ∑ k, gaugeCommutator κ χ k u
        (v (letterX k)) : Column 6 H) z =
      gaugedSource κ g h (fun k => v' (letterX k)) z + κ₀ • h z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • v' (letterY k) z := by
  obtain rfl : v' = fun i => gaugeRow κ χ i u (v i) := funext hv
  subst hh
  have gradient (i) := gaugeRow_ae openU one κ i u (v i)
  filter_upwards [source, cutFunction_ae ((Lp.locallyL2 u).gauge isOpen_univ κ)
      (subset_univ (tsupport (⇑χ))), ae_all_iff.mpr gradient, ae_all_iff.mpr
      (gaugeCommutator_ae one κ fun k => weak (letterX k)), ae_ne_zero tagX_ne_zero,
    cutFunction_ae ((Lp.locallyL2 G).gauge isOpen_univ κ) (subset_univ (tsupport (⇑χ))),
    coe_sub_smul_sum (cutFunction χ fun z => gauge κ z • G z) (κ / 2) fun k =>
      gaugeCommutator κ χ k u (v (letterX k))]
    with z h₁ h₂ h₃ h₄ off h₅ h₆ hz
  rw [one z hz, one_smul] at h₂ h₅
  have vertical (k : Fin 3) : gaugeRow κ χ (letterY k) u (v (letterY k)) z =
      gauge κ z • v (letterY k) z := by
    rw [h₃ _ hz, gaugeGradient, gaugeSlope_letterY, zero_smul, zero_add]
  have horizontal (k : Fin 3) := h₃ (letterX k) hz
  simp only [gaugedSource, vertical, horizontal]
  rw [h₆, h₅, h₁ hz, Finset.sum_congr rfl fun k _ => h₄ k hz,
    commutator_sum _ (direction_unit off), ← h₂]
  exact source_algebra _ _ _ _ _ _ _ _ _ _ h₂

/-- Multiplication by the gauge keeps an admissible test function admissible. -/
private theorem gauge_test {U C : Set (Euclid 6)} (κ : ℝ)
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → energyValue I θ z = 0)
    (fixed : ∀ᵐ z ∂(volume : Measure (Euclid 6)), N (energyValue I θ z) = energyValue I θ z)
    (compact : IsCompact C) (sub : C ⊆ U) : InteriorEnergyTest I U (gaugeEnergy I κ χ θ) ∧
      ∀ᵐ z ∂(volume : Measure (Euclid 6)), N (energyValue I (gaugeEnergy I κ χ θ) z) =
        energyValue I (gaugeEnergy I κ χ θ) z := by
  have form : ∀ᵐ z ∂(volume : Measure (Euclid 6)), energyValue I (gaugeEnergy I κ χ θ) z =
      χ z • gauge κ z • energyValue I θ z := by
    rw [gaugeEnergy_value]
    exact cutFunction_ae ((Lp.locallyL2 _).gauge isOpen_univ κ) (subset_univ (tsupport (⇑χ)))
  refine ⟨⟨C, compact, sub, ?_⟩, ?_⟩
  · filter_upwards [form, zero] with z h h' hz
    rw [h, h' hz, smul_zero, smul_zero]
  · filter_upwards [form, fixed] with z h h'
    rw [h, map_smul, map_smul, h']

private theorem inner_sub_smul_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (t : ℝ) (b : Fin 3 → E) (v : E) :
    inner ℝ (a - t • ∑ k, b k) v = inner ℝ a v - t * ∑ k, inner ℝ (b k) v := by
  rw [inner_sub_left, real_inner_smul_left, sum_inner]

private theorem gauge_law {U C : Set (Euclid 6)} (openU : IsOpen U) (compact : IsCompact C)
    (sub : C ⊆ U) (one : ∀ z ∈ U, χ z = 1) (κ : ℝ) {G : Column 6 H}
    (zero : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ C → energyValue I θ z = 0)
    (law : inner ℝ w (gaugeEnergy I κ χ θ) = inner ℝ G (energyValue I (gaugeEnergy I κ χ θ))) :
    inner ℝ (gaugeEnergy I κ χ w) θ = inner ℝ ((cutFunction χ fun z => gauge κ z • G z) -
      (κ / 2) • ∑ k, gaugeCommutator κ χ k (energyValue I w) (energyGradient I (letterX k) w))
        (energyValue I θ) := by
  have move : inner ℝ G (energyValue I (gaugeEnergy I κ χ θ)) =
      inner ℝ (cutFunction χ fun z => gauge κ z • G z) (energyValue I θ) := by
    rw [gaugeEnergy_value]
    exact (inner_cutFunction_comm ((Lp.locallyL2 G).gauge isOpen_univ κ)
      ((Lp.locallyL2 (energyValue I θ)).gauge isOpen_univ κ)).symm
  exact (inner_gaugeEnergy openU compact.isClosed sub one κ zero).trans
    ((congrArg (· - _) (law.trans move)).trans (inner_sub_smul_sum _ _ _ _).symm)

/-- **The column equation in the cusp gauge.** -/
theorem ColumnEquation.gauge {U : Set (Euclid 6)} (openU : IsOpen U) (one : ∀ z ∈ U, χ z = 1)
    (κ : ℝ) (eq : ColumnEquation I N U κ₀ ζ g w) :
    ColumnEquation I N U κ₀ ζ (gaugedSource κ g (energyValue I (gaugeEnergy I κ χ w)) fun k =>
      energyGradient I (letterX k) (gaugeEnergy I κ χ w)) (gaugeEnergy I κ χ w) := by
  obtain ⟨G, source, law⟩ := eq.source
  refine ⟨_, gaugedSource_ae (v := fun i => energyGradient I i w)
    (v' := fun i => energyGradient I i (gaugeEnergy I κ χ w)) openU one κ (value_weak w)
    (gaugeEnergy_value κ w) (gaugeEnergy_gradient κ w) source, ?_⟩
  rintro θ ⟨C, compact, sub, zero⟩ fixed
  obtain ⟨test, fixed'⟩ := gauge_test (χ := χ) κ zero fixed compact sub
  exact gauge_law openU compact sub one κ zero (law _ test fixed')

end Equation

end ThermalCrystals.Ground.LiftRegularity
