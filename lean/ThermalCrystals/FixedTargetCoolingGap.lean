import ThermalCrystals.FixedTargetCoolingZone
import ThermalCrystals.NearbyGroundForm
import ThermalCrystals.QuotientDivision
import ThermalCrystals.Uniqueness.KatoH1
import ThermalCrystals.Uniqueness.Coercivity

/-! The ground transform on the reciprocal strip converts occupied mass on
a ground-orbital sublevel into an energy gap. All estimates use the ordinary
periodic magnetic form of the same local potential. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.FixedTargetCooling
open Uniqueness ThermalCrystals.Quotient

/-- The kinetic energy of every H¹ periodic test pays a fixed cost per unit
mass on the reciprocal strip. -/
theorem strip_kinetic_form {L : Lattice} {s : ℝ} (hs : 0 ≤ s)
    {κ : Fin 3 → ℝ} (hk : κ ∈ interiorStrip s) {u : Cell → ℂ} (hu : MemH1 u) :
    (2*kinCoercConst L*s^2) * (∫ x, ‖u x‖^2 ∂μcell) ≤ (kinForm L κ u u).re := by
  have h := (parseval hu.1).mul_left (2*kinCoercConst L*s^2)
  have h' := hasSum_kinetic_norm_sq L κ hu
  rw [← h.tsum_eq,← h'.tsum_eq]
  exact h.summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_right (interiorStrip_kinetic_floor L hs hk n) (sq_nonneg _)) h'.summable

/-- The spectral energy above the real Γ ground bounds the spatial mass
of each normalized band on the part where that ground does not exceed R.
The ground's lower bound enters uniformly and its upper bound is only used
to justify the ordinary form products at the individual potential. -/
theorem retained_band_gap {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ}
    {e m R s : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    (hk : κ ∈ interiorStrip s) (E : Eigenbasis L v κ) (i : ℕ)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (floor : ∀ᵐ x ∂μcell, m ≤ g x)
    (hiB : MemLp (E.φ i) ∞ μcell) :
    (2*kinCoercConst L*s^2)*m^2*(∫ x in {x | g x ≤ R}, ‖E.φ i x‖^2 ∂μcell) ≤
      R^2*((E.ε i)-e) := by
  let f := E.φ i
  let u x := f x / (g x : ℂ)
  have hu := memH1_div_of_floor (E.eigen i).1.1 hiB hg.1.1 hm floor
  have huB : MemLp u ∞ μcell := by
    simpa only [u,div_eq_mul_inv] using hiB.fun_mul (r := ∞) (memLp_top_inv_of_floor hg.1.1 hm floor)
  have hrec : (fun x => (g x : ℂ)*u x) =ᵐ[μcell] f := by
    filter_upwards [floor] with x hx
    dsimp only [u]
    field_simp [show (g x:ℂ) ≠ 0 by exact_mod_cast (hm.trans_le hx).ne']
  have hform := nearby_ground_form_core hg hgB κ hu huB hu huB
  rw [MeasurableEigen.form_congr_ae _ _ _ hrec hrec,MeasurableEigen.inner2_congr_ae hrec hrec,
    (E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i] at hform
  simp only [ite_true,mul_one] at hform
  let D (a : Fin 3) := covGrad L κ hu a
  have hreal (a : Fin 3) : (∫ x, (g x:ℂ)^2 * (conj (D a x)*D a x) ∂μcell) =
      ((∫ x, (g x)^2 * ‖D a x‖^2 ∂μcell : ℝ):ℂ) := by
    simp only [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,integral_complex_ofReal]
  change ((E.ε i:ℝ):ℂ)-(e:ℂ) = (1/2:ℂ)*∑ a, ∫ x, (g x:ℂ)^2 *
    (conj (D a x)*D a x) ∂μcell at hform
  simp_rw [hreal] at hform
  have hident : E.ε i-e = (1/2:ℝ)*∑ a, ∫ x, g x^2 * ‖D a x‖^2 ∂μcell := by
    apply Complex.ofReal_injective
    push_cast
    exact hform
  have hgReal : MemLp g ∞ μcell := by simpa using hgB.re
  have hg2 : MemLp (fun x => g x^2) ∞ μcell := by simpa only [pow_two] using hgReal.fun_mul (r := ∞) hgReal
  have hweighted (a : Fin 3) : m^2 * (∫ x, ‖D a x‖^2 ∂μcell) ≤ ∫ x, g x^2 * ‖D a x‖^2 ∂μcell := by
    have hD := (Lp.memLp (D a)).integrable_norm_pow (p := 2) (by decide)
    rw [← integral_const_mul]
    apply integral_mono_ae (hD.const_mul _) (hD.mul_of_top_right hg2)
    filter_upwards [floor] with x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hx 2) (sq_nonneg _)
  have hkin : m^2*(kinForm L κ u u).re ≤ E.ε i-e := by
    rw [hident,kinForm_eq_covGrad L κ hu hu,
      show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,Complex.re_sum]
    simp_rw [inner2_self_re (Lp.memLp _)]
    have hw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun a _ => hweighted a
    rw [← Finset.mul_sum] at hw
    change m^2*((1/2)*∑ a, ∫ x, ‖D a x‖^2 ∂μcell) ≤ _
    linarith only [hw]
  let G := 2*kinCoercConst L*s^2
  have hG : 0 ≤ G := by dsimp only [G]; positivity [kinCoercConst_pos L]
  have hgap : G*m^2*(∫ x, ‖u x‖^2 ∂μcell) ≤ E.ε i-e := by
    have hh := mul_le_mul_of_nonneg_left (strip_kinetic_form (L := L) (u := u) hs hk hu) (sq_nonneg m)
    dsimp only [G]
    linarith only [hh,hkin]
  have meas : NullMeasurableSet {x | g x ≤ R} μcell :=
    nullMeasurableSet_le hgReal.aemeasurable aemeasurable_const
  have mass : (∫ x in {x | g x ≤ R}, ‖f x‖^2 ∂μcell) ≤ R^2 * ∫ x, ‖u x‖^2 ∂μcell := by
    have hi := (E.memL2 i).integrable_norm_pow (p := 2) (by decide)
    have hU := hu.1.integrable_norm_pow (p := 2) (by decide)
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := {x | g x ≤ R}) (hU.const_mul (R^2)) (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    apply integral_mono_ae hi.integrableOn (hU.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem₀ meas,ae_restrict_of_ae floor,ae_restrict_of_ae hrec] with x hx hpos heq
    have hnorm := congrArg norm heq
    change ‖(g x:ℂ)*u x‖ = ‖f x‖ at hnorm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm.trans_le hpos)] at hnorm
    rw [← hnorm,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm.trans_le hpos).le hx 2) (sq_nonneg _)
  calc
    _ ≤ G*m^2*(R^2*(∫ x, ‖u x‖^2 ∂μcell)) := mul_le_mul_of_nonneg_left mass (mul_nonneg hG (sq_nonneg _))
    _ = R^2*(G*m^2*(∫ x, ‖u x‖^2 ∂μcell)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (sq_nonneg _)

/-- A positive real Γ eigenfunction is below every band of the reduced
zone. The zero-width strip is the whole zone, and the ground-transform
bound requires no gap or ordering of the given eigenbasis. -/
theorem ground_floor_le_fibre {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ}
    {e m : ℝ} (hm : 0 < m) (hk : κ ∈ BZ) (E : Eigenbasis L v κ) (i : ℕ)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (floor : ∀ᵐ x ∂μcell, m ≤ g x)
    (hiB : MemLp (E.φ i) ∞ μcell) : e ≤ E.ε i := by
  have hstrip : κ ∈ interiorStrip 0 := by simpa [interiorStrip, BZ] using hk
  have gap := retained_band_gap (R := 1) hm (s := 0) le_rfl hstrip E i hg hgB floor hiB
  exact sub_nonneg.mp (by simpa using gap)

end ThermalCrystals.FixedTargetCooling
