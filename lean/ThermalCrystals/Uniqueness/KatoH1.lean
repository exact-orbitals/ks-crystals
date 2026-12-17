import ThermalCrystals.Uniqueness.KatoPolynomial
import ThermalCrystals.LatticeSums
import ThermalCrystals.Uniqueness.FourierApprox
import ThermalCrystals.Uniqueness.Fatou
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals.Inputs

/-- The canonical kinetic diagonal has a genuinely summable nonnegative real
series, with value exactly the real part of the existing Fourier form. -/
theorem hasSum_kinetic_norm_sq (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemH1 f) :
    HasSum (fun n => L.kin κ n * ‖coeff f n‖ ^ 2) (kinForm L κ f f).re := by
  have hh := (summable_kinForm L κ hf hf).hasSum.mapL Complex.reCLM
  have he (n : Fin 3 → ℤ) : (L.kin κ n : ℂ) * (conj (coeff f n) * coeff f n) =
      ((L.kin κ n * ‖coeff f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    norm_cast
  convert hh using 1
  · funext n
    change L.kin κ n * ‖coeff f n‖ ^ 2 =
      ((L.kin κ n : ℂ) * (conj (coeff f n) * coeff f n)).re
    rw [he,Complex.ofReal_re]
  · rfl

/-- Infinitesimal potential form bound on the entire exact Fourier-H¹ domain.
The Euclidean input is transferred by cutoffs, finite Fourier polynomials,
L² convergence, a.e. subsequence extraction and Fatou with finite upper bounds. -/
theorem kato_h1_form_bound (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun θ => |v θ| * ‖f θ‖ ^ 2) μcell ∧
        (∫ θ, |v θ| * ‖f θ‖ ^ 2 ∂μcell) ≤
          ε * (kinForm L 0 f f).re + C * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  intro ε hε
  obtain ⟨C,hC,hpoly⟩ := kato_fourier_polynomial_bound L hInput hv ε hε
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨s,hae⟩ := exists_fourier_polynomials_ae hf.1
  let p : ℕ → Cell → ℂ := fun k θ => ∑ n ∈ s k, coeff f n * UnitAddTorus.mFourier n θ
  have hkin := hasSum_kinetic_norm_sq L 0 hf
  have hmass := parseval hf.1
  have hi (k : ℕ) : Integrable (fun θ => |v θ| * ‖p k θ‖ ^ 2) μcell := (hpoly (s k) (coeff f)).1
  have hb (k : ℕ) : (∫ θ, |v θ| * ‖p k θ‖ ^ 2 ∂μcell) ≤
      ε * (kinForm L 0 f f).re + C * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
    refine (hpoly (s k) (coeff f)).2.trans ?_
    have hEk := hkin.summable.sum_le_tsum (s k) (fun n _ => mul_nonneg (kin_nonneg L 0 n) (sq_nonneg _))
    have hMk := hmass.summable.sum_le_tsum (s k) (fun _ _ => sq_nonneg _)
    rw [hkin.tsum_eq] at hEk
    rw [hmass.tsum_eq] at hMk
    exact add_le_add (mul_le_mul_of_nonneg_left hEk hε.le) (mul_le_mul_of_nonneg_left hMk hC)
  have hlim : ∀ᵐ θ ∂μcell, Tendsto (fun k => |v θ| * ‖p k θ‖ ^ 2) atTop
      (𝓝 (|v θ| * ‖f θ‖ ^ 2)) := by
    filter_upwards [hae] with θ hθ
    exact (hθ.norm.pow 2).const_mul |v θ|
  exact integrable_nonneg_ae_limit_le μcell hi
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hlim hb

/-- The canonical Kato form domain is exactly the fixed Fourier-H¹ domain.
The potential integrability half is a proved consequence of the cited input,
not an extra periodic hypothesis. -/
theorem formDom_iff_memH1_kato (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) (f : Cell → ℂ) : FormDom v f ↔ MemH1 f := by
  constructor
  · exact fun hf => hf.1
  · intro hf
    obtain ⟨C,hC,hb⟩ := kato_h1_form_bound L hInput hv 1 zero_lt_one
    exact ⟨hf,(hb f hf).1⟩
end ThermalCrystals.Uniqueness
