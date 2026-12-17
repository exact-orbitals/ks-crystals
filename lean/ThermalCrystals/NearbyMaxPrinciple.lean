import ThermalCrystals.NearbyWeakResolvent
import ThermalCrystals.NearbyMagneticTruncation

/-! Essential supremum contraction for the actual weighted magnetic resolvent.
The threshold test uses firm monotonicity of the radial truncation. -/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
namespace ThermalCrystals.Nearby
open ThermalCrystals.Quotient NearbyTruncation

private theorem radial_margin {l : ℝ} (hl : 0 ≤ l) (u f : ℂ) (hf : ‖f‖ ≤ l) :
    ‖radial l u‖^2 ≤ (conj u * radial l u).re - (conj f * radial l u).re := by
  have hz : radial l f = 0 := by simp [radial,not_lt.mpr hf]
  have hh := radial_firm hl u f
  rw [hz,sub_zero,inner_sub_left] at hh
  simpa only [Complex.inner,mul_comm,RCLike.re_to_complex] using hh

private def pair (g : Cell → ℝ) (u η : Cell → ℂ) (x : Cell) : ℂ :=
  (g x : ℂ)^2 * (conj (u x) * η x)

private theorem pair_re (g : Cell → ℝ) (u η : Cell → ℂ) (x : Cell) :
    (pair g u η x).re = g x^2 * (conj (u x)*η x).re := by
  rw [pair,← Complex.ofReal_pow,Complex.re_ofReal_mul]

private theorem pair_integrable {g : Cell → ℝ} (hg : MemLp (fun x => (g x : ℂ)) ∞ μcell)
    {u η : Cell → ℂ} (hu : MemLp u 2 μcell) (hη : MemLp η 2 μcell) :
    Integrable (pair g u η) μcell := by
  have hs : MemLp (fun x => (g x : ℂ)^2) ∞ μcell := by
    simpa only [pow_two] using hg.fun_mul (r := ∞) hg
  exact (Uniqueness.inner2_pair_integrable hu hη).mul_of_top_right hs

/-- Every nonnegative essential bound for the input holds for the weak solution.
Strict positivity of the weight is needed only to recover the Haar-a.e. bound. -/
theorem magnetic_resolvent_bound {L : Lattice} {κ : Fin 3 → ℝ} {g : Cell → ℝ} {h l : ℝ}
    {f u : Cell → ℂ} (hr : IsMagneticResolvent L κ g h f u) (hh : 0 ≤ h)
    (hg : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hpos : ∀ᵐ x ∂μcell, g x ≠ 0)
    (hf : MemLp f 2 μcell) (hl : 0 ≤ l) (hbound : ∀ᵐ x ∂μcell, ‖f x‖ ≤ l) :
    ∀ᵐ x ∂μcell, ‖u x‖ ≤ l := by
  obtain ⟨hu,he⟩ := hr
  let η := fun x => radial l (u x)
  have hη : MemH1 η := radial_memH1 hl hu
  let P (x : Cell) := (pair g u η x).re - (pair g f η x).re
  have hP : Integrable P μcell := (pair_integrable hg hu.1 hη.1).re.sub (pair_integrable hg hf hη.1).re
  have hmargin : ∀ᵐ x ∂μcell, g x^2 * ‖η x‖^2 ≤ P x := by
    filter_upwards [hbound] with x hx
    simpa only [P,pair_re,← mul_sub] using
      mul_le_mul_of_nonneg_left (radial_margin hl (u x) (f x) hx) (sq_nonneg (g x))
  let Q (i : Fin 3) := pair g (covGrad L κ hu i) (covGrad L κ hη i)
  have hi (i) := pair_integrable hg (Lp.memLp (covGrad L κ hu i)) (Lp.memLp (covGrad L κ hη i))
  have hQ (i : Fin 3) : 0 ≤ (∫ x, Q i x ∂μcell).re := by
    rw [show (∫ x, Q i x ∂μcell).re = ∫ x, (Q i x).re ∂μcell from (integral_re (hi i)).symm]
    apply integral_nonneg_of_ae
    filter_upwards [covGrad_truncation L κ hu hl i] with x hx
    rw [show (Q i x).re = _ from pair_re g _ _ x]
    exact mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hx.2.1)
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hQ i)
  have heq := he η hη
  change (h:ℂ)/2 * (∑ i, ∫ x, Q i x ∂μcell) + (∫ x, pair g u η x ∂μcell) =
    ∫ x, pair g f η x ∂μcell at heq
  have hre := congrArg Complex.re heq
  rw [Complex.add_re,show (h:ℂ)/2 = ((h/2:ℝ):ℂ) from by push_cast; rfl,
    Complex.re_ofReal_mul,Complex.re_sum] at hre
  have hPnn : 0 ≤ᵐ[μcell] P := hmargin.mono fun x hx => (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hx
  have hInt : (∫ x, P x ∂μcell) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hPnn)
    change (∫ x, (pair g u η x).re - (pair g f η x).re ∂μcell) ≤ 0
    have iu : Integrable (fun x => (pair g u η x).re) μcell := (pair_integrable hg hu.1 hη.1).re
    have hfη : Integrable (fun x => (pair g f η x).re) μcell := (pair_integrable hg hf hη.1).re
    rw [integral_sub iu hfη,
      show (∫ x, (pair g u η x).re ∂μcell) = (∫ x, pair g u η x ∂μcell).re from integral_re (pair_integrable hg hu.1 hη.1),
      show (∫ x, (pair g f η x).re ∂μcell) = (∫ x, pair g f η x ∂μcell).re from integral_re (pair_integrable hg hf hη.1)]
    linarith only [hre,mul_nonneg (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)) hsum]
  have hPa := (integral_eq_zero_iff_of_nonneg_ae hPnn hP).mp hInt
  filter_upwards [hmargin,hPa,hpos] with x hm hz hn
  change P x = 0 at hz
  rw [hz] at hm
  have hη0 : ‖η x‖^2 ≤ 0 := le_of_not_gt fun ht => (not_lt_of_ge hm) (mul_pos (sq_pos_of_ne_zero hn) ht)
  change ‖radial l (u x)‖^2 ≤ 0 at hη0
  rw [norm_radial hl] at hη0
  have h₀ : height l (u x) ≤ 0 := by nlinarith
  exact sub_nonpos.mp ((le_max_left _ _).trans h₀)

end ThermalCrystals.Nearby
