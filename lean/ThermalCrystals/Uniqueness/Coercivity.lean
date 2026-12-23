module

public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.FDSpectralTail

/-! The kinetic energy of a Bloch fibre bounds the H¹ norm, uniformly in the quasi-momentum. -/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

theorem inner2_self_re {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    (inner2 f f).re = ∫ x, ‖f x‖ ^ 2 ∂μcell := by
  have hi := inner2_pair_integrable hf hf
  change Complex.reCLM (∫ x, conj (f x) * f x ∂μcell) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  congr 1
  funext x
  simp only [Complex.reCLM_apply, Complex.conj_mul']
  norm_cast

theorem form_self_re (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) {f : Cell → ℂ} (hf : FormDom v f) :
    Integrable (fun x => v x * ‖f x‖ ^ 2) μcell ∧
    (form L v κ f f).re = (kinForm L κ f f).re + ∫ x, v x * ‖f x‖ ^ 2 ∂μcell := by
  have hi := potential_pair_integrable hv hf hf
  have he (x : Cell) : Complex.reCLM ((v x : ℂ) * (conj (f x) * f x)) =
      v x * ‖f x‖ ^ 2 := by
    rw [Complex.conj_mul']
    simp only [Complex.reCLM_apply]
    norm_cast
  constructor
  · exact (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall he)
  · change (kinForm L κ f f).re + Complex.reCLM (∫ x, (v x : ℂ) * (conj (f x) * f x) ∂μcell) = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    congr 1
    exact integral_congr_ae (Eventually.of_forall he)

/-- The kinetic energy plus a multiple of the `L²` norm bounds the H¹ norm, uniformly in the
quasi-momentum. -/
theorem kinetic_h1_coercive (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {f : Cell → ℂ} (hf : MemH1 f) :
    kinCoercConst L * (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) ≤
      (kinForm L κ f f).re + 7 * kinCoercConst L * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  have hk := FDSpectralTail.kinetic_fourier_hasSum L κ hf
  have hm := parseval hf.1
  have hs := hk.add (hm.mul_left (7 * kinCoercConst L))
  have ht := (hf.2.mul_left (kinCoercConst L)).tsum_le_tsum
    (fun n => ?_) hs.summable
  · simpa only [tsum_mul_left, hs.tsum_eq] using ht
  · have hh := kin_ge_of_mem_BZ L hκ n
    have hn := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖coeff f n‖)
    nlinarith
end ThermalCrystals.Uniqueness
