module

public import ThermalCrystals.ForceBalanceFoldedCurrentBound
public import ThermalCrystals.GibbsShortRangeSlices
public import ThermalCrystals.L2Norm

/-! # The product of an `L²` function and the root of a density in `L³` -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.ForceBalance
private theorem sqrt_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (mf : AEStronglyMeasurable f μ) (hf : ∀ x, 0≤f x) (p : ℝ≥0∞) :
    eLpNorm (fun x => Real.sqrt (f x)) p μ = (eLpNorm f (p*ENNReal.ofReal (1/2:ℝ)) μ)^(1/2:ℝ) := by
  simpa only [Real.norm_of_nonneg (hf _),← Real.sqrt_eq_rpow] using (eLpNorm_norm_rpow (p:=p) f mf (by norm_num : (0:ℝ)<1/2))

/-- If the density of `v` in electron `i` is in `L³`, then the density of `Re (ū v)` is in
`L^{3/2}`, with norm at most `‖u‖` times the root of the `L³` norm. -/
theorem folded_product_three_halves {N l : ℕ} (L : Lattice) (hl : 1≤l)
    (i : Fin N) (u v : SpaceSpinL2 (L.supercell l hl) N)
    (hv : MemLp (tagSquareDensity L hl i v) 3 μcell) :
    MemLp (tagRealProduct L hl i u v) (3/2) μcell ∧
      lpNorm (tagRealProduct L hl i u v) (3/2) μcell ≤ ‖u‖ * Real.sqrt (lpNorm (tagSquareDensity L hl i v) 3 μcell) := by
  let A := tagSquareDensity L hl i u
  let B := tagSquareDensity L hl i v
  let C := tagRealProduct L hl i u v
  have mD (w : SpaceSpinL2 (L.supercell l hl) N) : Measurable (tagSquareDensity L hl i w) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have nn (w : SpaceSpinL2 (L.supercell l hl) N) (x) : 0 ≤ tagSquareDensity L hl i w x := ENNReal.toReal_nonneg
  have mC : Measurable C := (((mD (u+v)).sub (mD u)).sub (mD v)).div_const _
  let a x := Real.sqrt (A x)
  let b x := Real.sqrt (B x)
  have point : ∀ᵐ x ∂μcell, ‖C x‖ ≤ ‖a x*b x‖ := by
    filter_upwards [tag_real_product_cauchy L hl i u v] with x hx
    change ‖C x‖ ≤ ‖Real.sqrt (A x)*Real.sqrt (B x)‖
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ←Real.sqrt_mul (nn _ _),←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hx
  let : ENNReal.HolderTriple 2 6 (3/2) := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]
  have bound := (eLpNorm_mono_ae (p:=3/2) mC.aestronglyMeasurable point).trans
    (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=6) (r:=3/2) (mD u).sqrt.aestronglyMeasurable (mD v).sqrt.aestronglyMeasurable)
  have powA : eLpNorm a 2 μcell = (eLpNorm A 1 μcell)^(1/2:ℝ) := by
    rw [sqrt_norm (mD u).aestronglyMeasurable (nn u),
      show (2:ℝ≥0∞)*ENNReal.ofReal (1/2) = 1 from by
        rw [← show ENNReal.ofReal 2=2 from by norm_num,← ENNReal.ofReal_mul (by norm_num)]; norm_num]
  have powB : eLpNorm b 6 μcell = (eLpNorm B 3 μcell)^(1/2:ℝ) := by
    rw [sqrt_norm (mD v).aestronglyMeasurable (nn v),
      show (6:ℝ≥0∞)*ENNReal.ofReal (1/2) = 3 from by
        rw [← show ENNReal.ofReal 6=6 from by norm_num,← ENNReal.ofReal_mul (by norm_num)]; norm_num]
  rw [powA,powB] at bound
  have hA : Integrable A μcell := (tagSquareLaw_data L hl i u).2.1
  have finite : (eLpNorm A 1 μcell)^(1/2:ℝ) * (eLpNorm B 3 μcell)^(1/2:ℝ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (memLp_one_iff_integrable.mpr hA).eLpNorm_lt_top.ne) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv.eLpNorm_lt_top.ne)
  refine ⟨bound.trans_lt finite,?_⟩
  have real := ENNReal.toReal_mono finite.ne bound
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at real
  have mass := tag_square_window L hl i u univ MeasurableSet.univ
  simp only [preimage_univ,Measure.restrict_univ] at mass
  rw [integral_norm_sq_Lp] at mass
  have eA : (eLpNorm A 1 μcell).toReal = ‖u‖^2 := by
    change lpNorm A 1 μcell = _
    rw [lpNorm_one_eq_integral_norm hA.aestronglyMeasurable]
    simpa only [A,Real.norm_of_nonneg (nn u _)] using mass
  change (eLpNorm C (3/2) μcell).toReal ≤ ‖u‖*Real.sqrt (eLpNorm B 3 μcell).toReal
  simpa only [eA,Real.sqrt_sq (norm_nonneg _)] using real

end ThermalCrystals.ForceBalance
