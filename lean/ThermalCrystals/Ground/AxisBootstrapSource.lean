import ThermalCrystals.Ground.AxisBootstrapLocalError
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The actual Coulomb right-hand side and its scaling exponents -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The residual W may have either transverse Coulomb pole. -/
def physicalSource {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z ζ : ℝ) (u g W : Chart d → E) (z : Chart d) :=
  (Z*pole (2*d+1) z.1 + ζ*pole 1 z.2) • u z + g z + W z

def SourceOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Chart d → E) (q p h a b c r : ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict (ball 0 r),
    ‖f z‖ ≤ a*radius z^q*poles z + b*radius z^p + c*radius z^h*poles z

theorem physicalSource_on {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z ζ : ℝ) (u g W : Chart d → E) {q p h A B C r : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖u z‖≤A*radius z^q)
    (hg : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖≤B*radius z^p)
    (hW : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖≤C*radius z^h*poles z) :
    SourceOn (physicalSource Z ζ u g W) q p h ((|Z|+|ζ|)*A) B C r := by
  filter_upwards [hu,hg,hW] with z hz gz Wz
  have hX := pole_nonneg (2*d+1) z.1
  have hY := pole_nonneg 1 z.2
  have hv : |Z*pole (2*d+1) z.1 + ζ*pole 1 z.2| ≤ (|Z|+|ζ|)*poles z := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul,abs_of_nonneg hX,abs_of_nonneg hY,poles]
    nlinarith [mul_nonneg (abs_nonneg Z) hY, mul_nonneg (abs_nonneg ζ) hX]
  have hbil := mul_le_mul hv hz (norm_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (poles_nonneg _))
  unfold physicalSource
  rw [show ((|Z|+|ζ|)*A)*radius z^q*poles z=((|Z|+|ζ|)*poles z)*(A*radius z^q) by ring]
  refine (norm_add_le ..).trans (add_le_add ?_ Wz)
  refine (norm_add_le ..).trans (add_le_add ?_ gz)
  simpa only [norm_smul,Real.norm_eq_abs] using hbil

/-- Total budget at observation radius t, using a source window of radius 2t. -/
def budget (d : ℕ) (q p h a b c t : ℝ) :=
  poleBudget d q h a c (2*t)*t + regularBudget d p b (2*t)*t^2

def poleFactor (d : ℕ) (q : ℝ) := (8:ℝ)^q*chartPoleConstant d*2^(2*d+5)
def regularFactor (d : ℕ) (p : ℝ) := (8:ℝ)^p*volumeConstant d*2^(dimension d)

theorem budget_normalized (d : ℕ) (q p h a b c β : ℝ) {t : ℝ} (ht : 0<t) :
    budget d q p h a b c t =
      (a*poleFactor d q*t^(q+1-β) + b*regularFactor d p*t^(p+2-β) +
        c*poleFactor d h*t^(h+1-β))*t^β := by
  have hx (z : ℝ) : t^(z-β)*t^β=t^z := by rw [← Real.rpow_add ht,sub_add_cancel]
  have h1 (z : ℝ) : t^(z+1-β)*t^β=t^z*t := by rw [hx,Real.rpow_add_one ht.ne']
  have h2 : t^(p+2-β)*t^β=t^p*t^2 := by rw [hx,Real.rpow_add ht,Real.rpow_two]
  unfold budget regularBudget poleBudget poleFactor regularFactor
  rw [show 4*(2*t)=(8:ℝ)*t by ring]
  simp only [Real.mul_rpow (by norm_num : (0:ℝ)≤8) ht.le]
  linear_combination -(a*(8:ℝ)^q*chartPoleConstant d*2^(2*d+5))*h1 q -
    (b*(8:ℝ)^p*volumeConstant d*2^(dimension d))*h2 -
    (c*(8:ℝ)^h*chartPoleConstant d*2^(2*d+5))*h1 h

/-- Only the raw source coefficients occur in this small-scale condition. -/
def VanishingBudget {d : ℕ} {E : Type*} [NormedAddCommGroup E] (f : Chart d → E) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ q p h a b c R : ℝ,
    0≤q ∧ 0≤p ∧ 0≤h ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ 0<R ∧ SourceOn f q p h a b c R ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, budget d q p h a b c t ≤ ε*t^β

private theorem tendsto_power {s : ℝ} (hs : 0<s) :
    Tendsto (fun t : ℝ => t^s) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hs.ne'] using
    ((Real.continuous_rpow_const (le_of_lt hs)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

theorem SourceOn.vanishingBudget {d : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Chart d → E}
    {q p h a b c R β : ℝ} (hs : SourceOn f q p h a b c R)
    (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hR : 0<R)
    (hβq : β<q+1) (hβp : β<p+2) (hβh : β<h+1) : VanishingBudget f β := by
  intro ε hε
  refine ⟨q,p,h,a,b,c,R,hq,hp,hh,ha,hb,hc,hR,hs,?_⟩
  have lim := (((tendsto_power (sub_pos.mpr hβq)).const_mul (a*poleFactor d q)).add
    ((tendsto_power (sub_pos.mpr hβp)).const_mul (b*regularFactor d p))).add
    ((tendsto_power (sub_pos.mpr hβh)).const_mul (c*poleFactor d h))
  simp only [mul_zero,add_zero] at lim
  filter_upwards [self_mem_nhdsWithin, lim.eventually_lt_const hε] with t ht hsmall
  rw [budget_normalized d q p h a b c β ht]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg ht.le _)

/-- At the critical regular-source degree the coefficient can be arbitrarily
small on a smaller ball. The other two coefficients may depend on this choice. -/
theorem vanishingBudget_critical {d : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Chart d → E}
    {q p h β : ℝ} (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (hβq : β<q+1) (hβp : β=p+2)
    (hβh : β<h+1) (hs : ∀ b : ℝ, 0<b → ∃ a c R : ℝ, 0≤a ∧ 0≤c ∧ 0<R ∧ SourceOn f q p h a b c R) :
    VanishingBudget f β := by
  intro ε hε
  let b := ε/(2*(1+|regularFactor d p|))
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨a,c,R,ha,hc,hR,hS⟩ := hs b hb
  refine ⟨q,p,h,a,b,c,R,hq,hp,hh,ha,hb.le,hc,hR,hS,?_⟩
  have lb : b*regularFactor d p < ε := by
    have he : b*(2*(1+|regularFactor d p|))=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (regularFactor d p)) hb.le,
      mul_nonneg hb.le (abs_nonneg (regularFactor d p))]
  have lim := ((((tendsto_power (sub_pos.mpr hβq)).const_mul (a*poleFactor d q)).add_const
    (b*regularFactor d p)).add ((tendsto_power (sub_pos.mpr hβh)).const_mul (c*poleFactor d h)))
  simp only [mul_zero,zero_add,add_zero] at lim
  filter_upwards [self_mem_nhdsWithin, lim.eventually_lt_const lb] with t ht hsmall
  rw [budget_normalized d q p h a b c β ht,← hβp,sub_self,Real.rpow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg ht.le _)

end ThermalCrystals.Ground.AxisBootstrap
