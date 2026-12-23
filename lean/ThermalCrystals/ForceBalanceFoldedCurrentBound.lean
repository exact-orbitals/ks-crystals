module

public import ThermalCrystals.ForceBalanceTagSquareLaw
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # The Cauchy–Schwarz inequality for densities of one electron -/

@[expose] public noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal
namespace ThermalCrystals.ForceBalance
variable {N l : ℕ} (L : Lattice) (hl : 1≤l)
local notation "S" => L.supercell l hl

/-- The integral over a set of the density of electron `i`, summed over the lattice translates, is
the integral of `|u|²` over the configurations with electron `i` in the preimage of the set. -/
theorem tag_square_window (i : Fin N) (u : SpaceSpinL2 S N) (A : Set Cell) (meas : MeasurableSet A) :
    ∫ x in A, tagSquareDensity L hl i u x ∂μcell =
      ∫ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' A, ‖u q‖^2 ∂fermionConfigMeasure S N := by
  let D := tagSquareDensity L hl i u
  let ν := tagSquareLaw L hl i u
  let τ (q : SectorConfig N) := l • (q i).1
  let μ := fermionConfigMeasure S N
  let V q := ENNReal.ofReal (‖u q‖^2)
  obtain ⟨rep,_⟩ := tagSquareLaw_data L hl i u
  have md : Measurable D := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mt : Measurable τ := by dsimp [τ]; fun_prop
  have eval : (∫ x in A, (1:ℝ) ∂ν) = ∫ x in A, D x ∂μcell := by
    rw [show ν = _ from rep,setIntegral_withDensity_eq_setIntegral_toReal_smul md.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ meas]
    simp only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (show 0≤D _ from ENNReal.toReal_nonneg)]
  rw [←eval]
  change (∫ x in A, (1:ℝ) ∂Measure.map τ (μ.withDensity V)) = _
  rw [setIntegral_map meas (by fun_prop) mt.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ (meas.preimage mt)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_one]
  rfl

/-- The density of `Re (ū v)` in electron `i`, defined by polarization. -/
def tagRealProduct (i : Fin N) (u v : SpaceSpinL2 S N) (x : Cell) : ℝ :=
  (tagSquareDensity L hl i (u+v) x - tagSquareDensity L hl i u x - tagSquareDensity L hl i v x)/2

private theorem quadratic_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B P : X → ℝ) (a : ℝ) (hiA : Integrable A μ) (hiB : Integrable B μ) (hiP : Integrable P μ) :
    (∫ x, B x*(a*a)+(P x-A x-B x)*a+A x ∂μ) =
      (∫ x, B x ∂μ)*(a*a)+((∫ x, P x ∂μ)-(∫ x, A x ∂μ)-(∫ x, B x ∂μ))*a+∫ x, A x ∂μ := by
  have first : Integrable (fun x => B x*(a*a)) μ := hiB.mul_const _
  have sub : Integrable (fun x => P x-A x) μ := hiP.sub hiA
  have diff : Integrable (fun x => P x-A x-B x) μ := sub.sub hiB
  have second : Integrable (fun x => (P x-A x-B x)*a) μ := diff.mul_const _
  have both : Integrable (fun x => B x*(a*a)+(P x-A x-B x)*a) μ := first.add second
  rw [integral_add both hiA,integral_add first second,integral_mul_const,integral_mul_const,
    integral_sub sub hiB,integral_sub hiP hiA]

/-- The Cauchy–Schwarz inequality `|Re (ū v)|² ≤ |u|² |v|²` for the densities of one electron,
almost everywhere. -/
theorem tag_real_product_cauchy (i : Fin N) (u v : SpaceSpinL2 S N) :
    ∀ᵐ x ∂μcell, (tagRealProduct L hl i u v x)^2 ≤ tagSquareDensity L hl i u x * tagSquareDensity L hl i v x := by
  let A := tagSquareDensity L hl i u
  let B := tagSquareDensity L hl i v
  let P := tagSquareDensity L hl i (u+v)
  let C := tagRealProduct L hl i u v
  let τ (q : SectorConfig N) := l • (q i).1
  let ν := fermionConfigMeasure S N
  have di (w : SpaceSpinL2 S N) := (tagSquareLaw_data L hl i w).2.1
  have si (w : SpaceSpinL2 S N) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have ae (t : ℚ) : ∀ᵐ x ∂μcell, 0 ≤ B x*((t:ℝ)*t) + ((2*C x)*(t:ℝ)) + A x := by
    let a : ℝ := t
    let h := fun x => B x*(a*a) + (P x-A x-B x)*a + A x
    have hi : Integrable h μcell := (((di v).mul_const _).add ((((di (u+v)).sub (di u)).sub (di v)).mul_const _)).add (di u)
    have nn := ae_nonneg_of_forall_setIntegral_nonneg hi (fun T hT _ => by
      change 0≤∫ x in T, B x*(a*a) + (P x-A x-B x)*a + A x ∂μcell
      have dw (w : SpaceSpinL2 S N) := (di w).integrableOn (s:=T)
      have sw (w : SpaceSpinL2 S N) := (si w).integrableOn (s:=τ ⁻¹' T)
      rw [quadratic_integral _ A B P a (dw u) (dw v) (dw (u+v))]
      simp only [A,B,P,tag_square_window L hl i _ T hT]
      rw [← quadratic_integral _ _ _ _ a (sw u) (sw v) (sw (u+v))]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u v)] with q hq
      simp only [hq,Pi.zero_apply,Pi.add_apply,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
      nlinarith [sq_nonneg ((u q).re+a*(v q).re),sq_nonneg ((u q).im+a*(v q).im)])
    filter_upwards [nn] with x hx
    change 0≤h x at hx
    dsimp [h,a,A,B,P,C,tagRealProduct] at hx ⊢
    linarith
  filter_upwards [ae_all_iff.mpr ae] with x hx
  have pos (t : ℝ) : 0 ≤ B x*(t*t) + (2*C x)*t + A x := by
    exact Rat.denseRange_cast.induction_on (p:=fun s : ℝ => 0 ≤ B x*(s*s)+(2*C x)*s+A x) t
      (isClosed_le continuous_const (by fun_prop)) hx
  have discr := discrim_le_zero pos
  change _ ≤ A x*B x
  dsimp only [discrim] at discr
  nlinarith

end ThermalCrystals.ForceBalance
