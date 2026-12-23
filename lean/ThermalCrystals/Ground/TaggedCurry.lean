module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-valued columns of square-integrable functions on a product

For `f : X → Y → ℂ` jointly strongly measurable, `curryL2 ν f x` is the slice `f x` as an
element of `L²(ν)` whenever it is square integrable, and `0` otherwise. With `ν` separable
(countably generated `Y`, s-finite `ν`) the column `x ↦ curryL2 ν f x` is strongly measurable,
`‖curryL2 ν f x‖² = ∫ ‖f x y‖² dν`, and `∫⁻ ‖curryL2 ν f x‖ₑ² dμ = ∫⁻ ‖f‖ₑ² d(μ × ν)` when the
right side is finite. So an `L²(μ × ν)` function is a Bochner square-integrable `L²(ν)`-valued
function of its first variable.

This is the analytic carrier of the tagged column: `X` is the tag position and `Y` collects the
ensemble index, the tag spin and the spectators.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

section Generic

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- `L²` membership through the squared `eNorm` lintegral. -/
theorem memLp_two_iff_lintegral {E : Type*} [NormedAddCommGroup E] {g : Y → E}
    (hg : AEStronglyMeasurable g ν) : MemLp g 2 ν ↔ ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν < ∞ := by
  have h := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := ν) (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top hg
  have hpow : ∀ y, ‖g y‖ₑ ^ (2 : ℝ≥0∞).toReal = ‖g y‖ₑ ^ 2 := fun y => by
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast]
    norm_num
  simp only [hpow] at h
  exact h

private theorem ofReal_sq_norm (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The squared `L²` norm of a function in `L²(ν)` is its squared lintegral. -/
theorem norm_sq_toLp {g : Y → ℂ} (hg : MemLp g 2 ν) :
    ‖hg.toLp g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂ν := by
  set u := hg.toLp g
  have hmass : (∫ y, ‖u y‖ ^ 2 ∂ν) = ‖u‖ ^ 2 := by
    calc
      _ = ∫ y, (inner ℂ (u y) (u y)).re ∂ν :=
        integral_congr_ae (ae_of_all _ fun y => (inner_self_eq_norm_sq (𝕜 := ℂ) (u y)).symm)
      _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u u)
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [← hmass]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun y hy => by simp only [u, hy])

theorem integral_norm_sq_eq_lintegral {g : Y → ℂ} (hg : AEStronglyMeasurable g ν) :
    (∫ y, ‖g y‖ ^ 2 ∂ν) = (∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hg.norm.pow 2)]
  simp only [ofReal_sq_norm]

end Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

open Classical in
variable (ν) in
/-- The slice `f x` as an element of `L²(ν)` when square integrable, and `0` otherwise. -/
def curryL2 (f : X → Y → ℂ) (x : X) : Lp ℂ 2 ν :=
  if h : MemLp (f x) 2 ν then h.toLp (f x) else 0

variable {f : X → Y → ℂ} {x : X}

omit [MeasurableSpace X] in
theorem curryL2_of_memLp (h : MemLp (f x) 2 ν) : curryL2 ν f x = h.toLp (f x) := by
  simp [curryL2, h]

omit [MeasurableSpace X] in
theorem curryL2_of_not_memLp (h : ¬ MemLp (f x) 2 ν) : curryL2 ν f x = 0 := by
  simp [curryL2, h]

omit [MeasurableSpace X] in
theorem coeFn_curryL2 (h : MemLp (f x) 2 ν) : ⇑(curryL2 ν f x) =ᵐ[ν] f x := by
  rw [curryL2_of_memLp h]
  exact h.coeFn_toLp

omit [MeasurableSpace X] in
theorem norm_sq_curryL2 (h : MemLp (f x) 2 ν) :
    ‖curryL2 ν f x‖ ^ 2 = ∫ y, ‖f x y‖ ^ 2 ∂ν := by
  rw [curryL2_of_memLp h]
  exact norm_sq_toLp h

omit [MeasurableSpace X] in
theorem eNorm_sq_curryL2 (h : MemLp (f x) 2 ν) :
    ‖curryL2 ν f x‖ₑ ^ 2 = ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν := by
  have hfin := (memLp_two_iff_lintegral h.aestronglyMeasurable).1 h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_curryL2 h,
    integral_norm_sq_eq_lintegral h.aestronglyMeasurable, ENNReal.ofReal_toReal hfin.ne]

omit [MeasurableSpace X] in
theorem eNorm_sq_curryL2_le (f : X → Y → ℂ) (x : X) :
    ‖curryL2 ν f x‖ₑ ^ 2 ≤ ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν := by
  by_cases h : MemLp (f x) 2 ν
  · exact (eNorm_sq_curryL2 h).le
  · rw [curryL2_of_not_memLp h]
    simp

omit [MeasurableSpace X] in
/-- The inner product of a fixed vector with a column entry is a slice integral. -/
theorem inner_curryL2 (g : Lp ℂ 2 ν) (h : MemLp (f x) 2 ν) :
    ⟪g, curryL2 ν f x⟫_ℂ = ∫ y, conj (g y) * f x y ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((coeFn_curryL2 h).mono fun y hy => ?_)
  simp only [hy, RCLike.inner_apply]
  ring

/-! ## Measurability of the column -/

/-- In a separable metric space, measurability follows from measurability of all distances to
fixed points. -/
theorem measurable_of_dist {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.SeparableSpace β] {F : X → β}
    (h : ∀ b, Measurable fun x => dist (F x) b) : Measurable F := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense β
  refine measurable_of_isOpen fun U hU => ?_
  let T : Set (β × ℚ) := {p | p.1 ∈ D ∧ Metric.ball p.1 p.2 ⊆ U}
  have hT : T.Countable := (hDc.prod (Set.countable_univ (α := ℚ))).mono
    fun p (hp : p ∈ T) => (⟨hp.1, Set.mem_univ _⟩ : p ∈ D ×ˢ (Set.univ : Set ℚ))
  have hU' : U = ⋃ p ∈ T, Metric.ball p.1 (p.2 : ℝ) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
      obtain ⟨d, hdD, hd⟩ := hDd.exists_dist_lt z (show 0 < ε / 4 by positivity)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show dist z d < ε / 2 by linarith)
      refine mem_iUnion₂.2 ⟨(d, r), ⟨hdD, fun w hw => hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball] at hw ⊢
        have := dist_triangle w d z
        rw [dist_comm d z] at this
        linarith
      · rw [Metric.mem_ball]
        exact hr1
    · exact iUnion₂_subset fun p hp => hp.2
  rw [hU', preimage_iUnion₂]
  exact MeasurableSet.biUnion hT fun p _ => measurableSet_lt (h p.1) measurable_const

variable [SFinite ν]

private theorem slice_stronglyMeasurable (hf : StronglyMeasurable (uncurry f)) (x : X) :
    StronglyMeasurable (f x) :=
  hf.comp_measurable measurable_prodMk_left

private theorem measurable_slice_lintegral (hf : StronglyMeasurable (uncurry f)) :
    Measurable fun x => ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν :=
  (hf.measurable.eNorm.pow_const 2).lintegral_prod_right'

theorem measurableSet_memLp (hf : StronglyMeasurable (uncurry f)) :
    MeasurableSet {x | MemLp (f x) 2 ν} := by
  have : {x | MemLp (f x) 2 ν} = {x | ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν < ∞} := by
    ext x
    exact memLp_two_iff_lintegral (slice_stronglyMeasurable hf x).aestronglyMeasurable
  rw [this]
  exact measurableSet_lt (measurable_slice_lintegral hf) measurable_const

/-- The column of a jointly strongly measurable function is strongly measurable in `L²(ν)`. -/
theorem stronglyMeasurable_curryL2 [MeasurableSpace.CountablyGenerated Y]
    (hf : StronglyMeasurable (uncurry f)) : StronglyMeasurable (curryL2 ν f) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp ℂ 2 ν) := borel _
  have : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (measurable_of_dist fun b => ?_)
  set A := {x | MemLp (f x) 2 ν}
  have hA : MeasurableSet A := measurableSet_memLp hf
  have hinner : Measurable fun x => ∫ y, conj (b y) * f x y ∂ν := by
    have hb : StronglyMeasurable fun p : X × Y => b p.2 :=
      (Lp.stronglyMeasurable b).comp_measurable measurable_snd
    have hprod : StronglyMeasurable fun p : X × Y => conj (b p.2) * uncurry f p :=
      (hb.star).mul hf
    exact (hprod.integral_prod_right' (ν := ν)).measurable
  let G : X → ℝ := fun x => Real.sqrt ((∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν).toReal -
      2 * (∫ y, conj (b y) * f x y ∂ν).re + ‖b‖ ^ 2)
  have hG : Measurable G :=
    (((measurable_slice_lintegral hf).ennreal_toReal.sub
      (measurable_const.mul (Complex.measurable_re.comp hinner))).add measurable_const).sqrt
  have heq : (fun x => dist (curryL2 ν f x) b) = A.piecewise G (fun _ => ‖b‖) := by
    funext x
    by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx, dist_eq_norm]
      have hsq : ‖curryL2 ν f x - b‖ ^ 2 = (∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν).toReal -
          2 * (∫ y, conj (b y) * f x y ∂ν).re + ‖b‖ ^ 2 := by
        rw [@norm_sub_sq ℂ, norm_sq_curryL2 hx, integral_norm_sq_eq_lintegral hx.aestronglyMeasurable,
          ← inner_curryL2 b hx, ← inner_conj_symm, RCLike.conj_re, RCLike.re_to_complex]
      simp only [G, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    · rw [piecewise_eq_of_notMem _ _ _ hx, curryL2_of_not_memLp hx, dist_zero_left]
  rw [heq]
  exact Measurable.piecewise hA hG measurable_const

/-! ## Square integrability of the column -/

theorem lintegral_eNorm_sq_curryL2_le (hf : StronglyMeasurable (uncurry f)) :
    ∫⁻ x, ‖curryL2 ν f x‖ₑ ^ 2 ∂μ ≤ ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) := by
  rw [lintegral_prod _ (hf.measurable.eNorm.pow_const 2).aemeasurable]
  exact lintegral_mono fun x => eNorm_sq_curryL2_le f x

theorem ae_memLp_slice (hf : StronglyMeasurable (uncurry f))
    (hfin : ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) < ∞) : ∀ᵐ x ∂μ, MemLp (f x) 2 ν := by
  rw [lintegral_prod _ (hf.measurable.eNorm.pow_const 2).aemeasurable] at hfin
  filter_upwards [ae_lt_top (measurable_slice_lintegral hf) hfin.ne] with x hx
  exact (memLp_two_iff_lintegral (slice_stronglyMeasurable hf x).aestronglyMeasurable).2 hx

theorem ae_eNorm_sq_curryL2 (hf : StronglyMeasurable (uncurry f))
    (hfin : ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) < ∞) :
    ∀ᵐ x ∂μ, ‖curryL2 ν f x‖ₑ ^ 2 = ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν :=
  (ae_memLp_slice hf hfin).mono fun _ hx => eNorm_sq_curryL2 hx

theorem lintegral_eNorm_sq_curryL2 (hf : StronglyMeasurable (uncurry f))
    (hfin : ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) < ∞) :
    ∫⁻ x, ‖curryL2 ν f x‖ₑ ^ 2 ∂μ = ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) := by
  rw [lintegral_prod _ (hf.measurable.eNorm.pow_const 2).aemeasurable]
  exact lintegral_congr_ae (ae_eNorm_sq_curryL2 hf hfin)

/-- An `L²(μ × ν)` function is a Bochner square-integrable `L²(ν)`-valued column. -/
theorem memLp_curryL2 [MeasurableSpace.CountablyGenerated Y]
    (hf : StronglyMeasurable (uncurry f))
    (hfin : ∫⁻ p, ‖uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) < ∞) : MemLp (curryL2 ν f) 2 μ :=
  (memLp_two_iff_lintegral (stronglyMeasurable_curryL2 hf).aestronglyMeasurable).2
    ((lintegral_eNorm_sq_curryL2_le hf).trans_lt hfin)

end ThermalCrystals.Ground
