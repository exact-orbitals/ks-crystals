module

public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.FourierCoefficients

/-!
# The covariant derivative of a periodic H¹ function

In reduced coordinates the derivative `∂_i + i k_i` multiplies the Fourier coefficient at `n` by
`i` times the `i`-th component of `2π A⁻ᵀ(n+κ)`. -/

open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

private lemma grad_coeff_summable (L : Lattice) (κ : Fin 3 → ℝ)
    {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3) :
    Summable (fun n => (L.momentum κ n i)^2 * ‖coeff f n‖^2) := by
  have h := (FDSpectralTail.kinetic_fourier_hasSum L κ hf).summable.mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  have hi := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => (L.momentum κ n k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖coeff f n‖)
  unfold Lattice.kin
  linarith

/-- The component `i` of `(∇ + ik) f`, as an element of `L²`. -/
def covGrad (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3) :
    Lp ℂ 2 μcell :=
  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
    ⟨fun n => (I * (L.momentum κ n i : ℂ)) * coeff f n, by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using grad_coeff_summable L κ hf i⟩

theorem coeff_covGrad (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) (n : Fin 3 → ℤ) :
    coeff (covGrad L κ hf i) n = (I * (L.momentum κ n i : ℂ)) * coeff f n := by
  rw [coeff_coeFn_eq_repr, covGrad, LinearIsometryEquiv.apply_symm_apply]

/-- Parseval's identity for the inner product of two functions. -/
theorem hasSum_coeff_pair {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    HasSum (fun n => conj (coeff f n) * coeff g n) (inner2 f g) := by
  let F := cellToLp hf
  let G := cellToLp hg
  have heq : inner2 F G = inner2 f g := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change conj (hf.toLp f x) * hg.toLp g x = _
    rw [hx, hy]
  rw [← heq]
  apply (UnitAddTorus.hasSum_prod_mFourierCoeff F G).congr_fun
  intro n
  change conj (coeff f n) * coeff g n =
    conj (UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n) * UnitAddTorus.mFourierCoeff (G : Cell → ℂ) n
  rw [mFourierCoeff_eq_coeff F n, mFourierCoeff_eq_coeff G n,
    coeff_congr_ae (show (F : Cell → ℂ) =ᵐ[μcell] f from hf.coeFn_toLp),
    coeff_congr_ae (show (G : Cell → ℂ) =ᵐ[μcell] g from hg.coeFn_toLp)]

set_option maxHeartbeats 1000000 in
/-- The kinetic form is half the sum of the inner products of the covariant derivatives, at every
quasi-momentum. -/
theorem kinForm_eq_covGrad (L : Lattice) (κ : Fin 3 → ℝ) {f g : Cell → ℂ}
    (hf : MemH1 f) (hg : MemH1 g) :
    kinForm L κ f g = (1/2 : ℂ) * ∑ i, inner2 (covGrad L κ hf i) (covGrad L κ hg i) := by
  have hh := (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    hasSum_coeff_pair (Lp.memLp (covGrad L κ hf i)) (Lp.memLp (covGrad L κ hg i))).mul_left (1/2 : ℂ)
  unfold kinForm
  refine (hh.congr_fun ?_).tsum_eq
  intro n
  simp only [coeff_covGrad, map_mul, Complex.conj_I, Complex.conj_ofReal, Lattice.kin,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring_nf
  simp

/-- The covariant derivative is determined by its Fourier coefficients. -/
theorem covGrad_eq_of_coeff (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) (d : Lp ℂ 2 μcell)
    (hd : ∀ n, coeff d n = (I * (L.momentum κ n i : ℂ)) * coeff f n) :
    covGrad L κ hf i = d := by
  apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
  apply lp.ext
  funext n
  rw [← coeff_coeFn_eq_repr, ← coeff_coeFn_eq_repr, coeff_covGrad, hd]

/-- A function in `L²` is in H¹ if its Fourier coefficients, multiplied by each component of the
momentum, are square summable. -/
theorem memH1_of_summable_gradient_sq (L : Lattice) {f : Cell → ℂ}
    (hf : MemLp f 2 μcell)
    (hs : ∀ i : Fin 3, Summable fun n : Fin 3 → ℤ => (L.momentum 0 n i)^2 * ‖coeff f n‖^2) :
    MemH1 f := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hm := (parseval hf).summable
  have hkin : Summable fun n => L.kin 0 n * ‖coeff f n‖^2 := by
    apply ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => (hs i).hasSum).summable.mul_left (1/2 : ℝ)).congr
    intro n
    simp only [Lattice.kin, ← Finset.sum_mul, mul_assoc]
  have hall := ((hm.mul_left (7*c)).add hkin).mul_left c⁻¹
  refine ⟨hf, Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hall⟩
  have hlow := kin_ge_of_mem_BZ L (κ := 0) (by simp [BZ, Set.mem_pi]) n
  change c * (∑ i : Fin 3, (n i : ℝ)^2) - 6*c ≤ L.kin 0 n at hlow
  change _ ≤ c⁻¹ * (7*c*‖coeff f n‖^2 + L.kin 0 n*‖coeff f n‖^2)
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  nlinarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖coeff f n‖)]

/-- A function in `L²` is in H¹ if it has three weak partial derivatives in `L²`. -/
theorem memH1_of_gradient_coeff (L : Lattice) {f : Cell → ℂ}
    (hf : MemLp f 2 μcell) (d : Fin 3 → Lp ℂ 2 μcell)
    (hd : ∀ i n, coeff (d i) n = (I * (L.momentum 0 n i : ℂ)) * coeff f n) :
    MemH1 f := by
  apply memH1_of_summable_gradient_sq L hf
  intro i
  simpa only [hd, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs] using (parseval (Lp.memLp (d i))).summable

/-- The covariant derivative is the ordinary derivative plus a constant times the function. -/
theorem covGrad_eq_zero_add (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) :
    covGrad L κ hf i = covGrad L 0 hf i + (I * (L.momentum κ 0 i : ℂ)) • hf.1.toLp f := by
  have hadd : L.momentum κ = fun n => L.momentum 0 n + L.momentum κ 0 := by
    funext n
    have he : (fun j : Fin 3 => (n j : ℝ) + κ j) = (fun j => (n j : ℝ)) + κ := rfl
    simp [Lattice.momentum, he, Matrix.mulVec_add, smul_add]
  apply covGrad_eq_of_coeff
  intro n
  have hraw : (covGrad L 0 hf i + (I * (L.momentum κ 0 i : ℂ)) • hf.1.toLp f : Lp ℂ 2 μcell)
      =ᵐ[μcell] fun x => covGrad L 0 hf i x + (I * (L.momentum κ 0 i : ℂ)) • f x := by
    filter_upwards [Lp.coeFn_add (covGrad L 0 hf i) ((I * (L.momentum κ 0 i : ℂ)) • hf.1.toLp f),
      Lp.coeFn_smul (I * (L.momentum κ 0 i : ℂ)) (hf.1.toLp f), hf.1.coeFn_toLp] with x hx hs hx'
    simp only [hx, hs, Pi.add_apply, Pi.smul_apply, hx']
  rw [coeff_congr_ae hraw n]
  change coeff ((covGrad L 0 hf i : Cell → ℂ) + (I * (L.momentum κ 0 i : ℂ)) • f) n = _
  rw [coeff_add (Lp.memLp _) (hf.1.const_smul _), coeff_smul, coeff_covGrad]
  conv_rhs => rw [hadd]
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring

/-- The weak derivatives of a real function are real. -/
theorem covGrad_zero_conj_ae (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f)
    (hreal : (fun x => conj (f x)) =ᵐ[μcell] f) (i : Fin 3) :
    (fun x => conj (covGrad L 0 hf i x)) =ᵐ[μcell] covGrad L 0 hf i := by
  let d := covGrad L 0 hf i
  have hm : MemLp (fun x => conj (d x)) 2 μcell :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp d
  have heq : covGrad L 0 hf i = hm.toLp _ := by
    apply covGrad_eq_of_coeff
    intro n
    rw [coeff_congr_ae hm.coeFn_toLp, coeff_conj, show d = covGrad L 0 hf i from rfl,
      coeff_covGrad, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← coeff_conj, coeff_congr_ae hreal]
    have hn : L.momentum 0 (-n) = - L.momentum 0 n := by
      have hfreq : (fun j : Fin 3 => (((-n) j : ℤ) : ℝ)) = -(fun j => (n j : ℝ)) := by ext; simp
      simp only [Lattice.momentum, Pi.zero_apply, add_zero, hfreq, Matrix.mulVec_neg, smul_neg]
    rw [hn]
    simp
  exact hm.coeFn_toLp.symm.trans (heq ▸ Filter.EventuallyEq.rfl)

end ThermalCrystals.Quotient
