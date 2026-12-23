module

public import ThermalCrystals.QuotientCovProducts
public import ThermalCrystals.FourierCoefficients

/-! The orbital identity `¼ Δ|φ|² = v |φ|² + ½ |(∇ + ik) φ|² - ε |φ|²` for a bounded weak
eigenfunction of a Bloch fibre, in Fourier coefficients and as an identity of distributions. -/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

local notation "Modes" => Fin 3 → ℤ
private abbrev wave (n : Modes) (x : Cell) := UnitAddTorus.mFourier n x
/-- The `n`-th Fourier coefficient of `f̄ g`. -/
private def cross (f g : Cell → ℂ) (n : Modes) := coeff (fun x => conj (f x) * g x) n
private lemma waveB (n : Modes) : MemLp (wave n) ∞ μcell :=
  MemLp.of_bound (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable 1
    (.of_forall fun x => (norm_mFourier_apply n x).le)

private lemma ip_neg (L : Lattice) (n : Modes) (i : Fin 3) : momentumFactor L (-n) i = -momentumFactor L n i := by
  have h : (fun j : Fin 3 => (((-n) j : ℤ) : ℝ)) = -(fun j => (n j : ℝ)) := by ext; simp
  have hm : L.momentum 0 (-n) = -L.momentum 0 n := by
    simp only [Lattice.momentum, Pi.zero_apply, add_zero, h, Matrix.mulVec_neg, smul_neg]
  simp only [momentumFactor,hm,Pi.neg_apply,Complex.ofReal_neg,mul_neg]

private lemma ip_conj (L : Lattice) (n : Modes) (i : Fin 3) : conj (momentumFactor L n i) = -momentumFactor L n i := by
  simp [momentumFactor]

private lemma cross_conj (f g : Cell → ℂ) (n : Modes) :
    conj (cross f g (-n)) = cross g f n := by
  unfold cross
  rw [← coeff_conj]
  apply coeff_congr_ae
  filter_upwards with x
  simp [mul_comm]

private lemma cross_self (f : Cell → ℂ) (n : Modes) :
    cross f f n = coeff (fun x => ((‖f x‖^2 : ℝ) : ℂ)) n := by
  apply coeff_congr_ae
  filter_upwards with x
  rw [mul_comm,Complex.mul_conj']
  norm_cast

private lemma covGrad_wave (L : Lattice) (k : Modes) (i : Fin 3) :
    (covGrad L 0 (memH1_mFourier k) i : Cell → ℂ) =ᵐ[μcell]
      fun x => momentumFactor L k i * wave k x := by
  have hm : MemLp (fun x => momentumFactor L k i * wave k x) 2 μcell := (memH1_mFourier k).1.const_mul _
  have he : covGrad L 0 (memH1_mFourier k) i = hm.toLp _ := by
    apply covGrad_eq_of_coeff
    intro n
    rw [coeff_congr_ae hm.coeFn_toLp]
    change coeff (momentumFactor L k i • wave k) n = _
    rw [coeff_smul]
    simp only [coeff_mFourier]
    split_ifs with h
    · subst n; rfl
    · simp
  rw [he]
  exact hm.coeFn_toLp

private lemma wave_cross (n : Modes) {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    Integrable (fun x => wave (-n) x * (conj (f x) * g x)) μcell := by
  apply memLp_one_iff_integrable.mp
  exact (waveB _).fun_mul (r := 1) (hf.star.fun_mul (r := 1) hg)

private lemma component (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (hB : MemLp f ∞ μcell) (n : Modes) (i : Fin 3) :
    let d := covGrad L κ hf i
    let h := memH1_mul (memH1_mFourier (-n)) hf (waveB _) hB
    inner2 d (covGrad L κ h i) = cross d d n + momentumFactor L (-n) i * cross d f n := by
  intro d h
  have he := covGrad_mul L κ (memH1_mFourier (-n)) hf (waveB _) hB i
  have hw := covGrad_wave L (-n) i
  unfold inner2 cross coeff
  rw [← integral_const_mul, ←integral_add (wave_cross n (Lp.memLp d) (Lp.memLp d))
    ((wave_cross n (Lp.memLp d) hf.1).const_mul (momentumFactor L (-n) i))]
  apply integral_congr_ae
  filter_upwards [he,hw] with x hx hy
  rw [hx,hy]
  change conj (d x) * (momentumFactor L (-n) i * wave (-n) x * f x + wave (-n) x * d x) = _
  unfold wave
  ring

private lemma test_equation (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ} {f : Cell → ℂ} {ε : ℝ}
    (he : IsWeakEigen L v κ f ε) (hB : MemLp f ∞ μcell) (n : Modes) :
    let d := covGrad L κ he.1.1
    (1/2:ℂ) * ∑ i, (cross (d i) (d i) n + momentumFactor L (-n) i * cross (d i) f n)
      + coeff (fun x => (v x : ℂ) * ((‖f x‖^2 : ℝ) : ℂ)) n = (ε : ℂ) * cross f f n := by
  intro d
  let h := memH1_mul (memH1_mFourier (-n)) he.1.1 (waveB _) hB
  have dom : FormDom v (fun x => wave (-n) x * f x) := by
    refine ⟨h, ?_⟩
    simpa only [wave,norm_mul,norm_mFourier_apply,one_mul] using he.1.2
  have eq := he.2 _ dom
  unfold form at eq
  rw [kinForm_eq_covGrad L κ he.1.1 dom.1] at eq
  have hcomp (i) : inner2 (d i) (covGrad L κ dom.1 i) =
      cross (d i) (d i) n + momentumFactor L (-n) i * cross (d i) f n := component L κ he.1.1 hB n i
  have hp : (∫ x, (v x : ℂ) * (conj (f x) * (wave (-n) x * f x)) ∂μcell) =
      coeff (fun x => (v x : ℂ) * ((‖f x‖^2 : ℝ) : ℂ)) n := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = wave (-n) x * (v x * _)
    push_cast
    rw [←Complex.mul_conj']
    ring
  have hi : inner2 f (fun x => wave (-n) x * f x) = cross f f n := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = wave (-n) x * (conj (f x) * f x)
    ring
  simpa only [←hcomp,←hp,←hi] using eq

private lemma cross_derivative (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (hB : MemLp f ∞ μcell) (i : Fin 3) (n : Modes) :
    let d := covGrad L κ hf i
    cross d f n + cross f d n = momentumFactor L n i * cross f f n := by
  intro d
  let h := memH1_mul (memH1_conj hf) hf hB.star hB
  have he := covGrad_mul_add L (-κ) κ (memH1_conj hf) hf hB.star hB i
  rw [neg_add_cancel] at he
  have he' : (covGrad L 0 h i : Cell → ℂ) =ᵐ[μcell]
      ((fun x => conj (d x) * f x) + fun x => conj (f x) * d x) := by
    filter_upwards [he,covGrad_conj L κ hf i] with x hx hxc
    exact hx.trans (by rw [hxc]; rfl)
  unfold cross
  rw [←coeff_add (f := fun x => conj (d x)*f x) (g := fun x => conj (f x)*d x)
    ((Lp.memLp d).star.fun_mul (r := 2) hB) (hB.star.fun_mul (r := 2) (Lp.memLp d)),
    ←coeff_congr_ae he',coeff_covGrad]
  rfl

private lemma pot_conj (v : Cell → ℝ) (f : Cell → ℂ) (n : Modes) :
    conj (coeff (fun x => (v x : ℂ) * ((‖f x‖^2 : ℝ) : ℂ)) (-n)) =
    coeff (fun x => (v x : ℂ) * ((‖f x‖^2 : ℝ) : ℂ)) n := by
  rw [←coeff_conj]
  apply coeff_congr_ae
  filter_upwards with x
  simp

private lemma ip_sq (L : Lattice) (n : Modes) (i : Fin 3) :
    momentumFactor L n i * momentumFactor L n i = -(L.momentum 0 n i : ℂ)^2 := by
  rw [←sq,momentumFactor,mul_pow,Complex.I_sq,neg_one_mul]

/-- The Fourier coefficients of `v |φ|² = ε |φ|² - ½ |(∇ + ik) φ|² + ¼ Δ|φ|²`. -/
theorem orbital_potential_density_coeff (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {φ : Cell → ℂ} {ε : ℝ} (he : IsWeakEigen L v κ φ ε) (hB : MemLp φ ∞ μcell) (n : Modes) :
    coeff (fun x => (v x : ℂ) * ((‖φ x‖^2 : ℝ) : ℂ)) n =
      (ε:ℂ) * coeff (fun x => ((‖φ x‖^2 : ℝ) : ℂ)) n
      - (1/2:ℂ) * ∑ i, coeff (fun x => ((‖covGrad L κ he.1.1 i x‖^2 : ℝ) : ℂ)) n
      + (1/4:ℂ) * (L.lapSymbol n : ℂ) * coeff (fun x => ((‖φ x‖^2 : ℝ) : ℂ)) n := by
  let d := covGrad L κ he.1.1
  have hp := test_equation L he hB n
  have hn := congrArg (starRingEnd ℂ) (test_equation L he hB (-n))
  simp only [neg_neg, map_add,map_mul,map_sum,map_div₀,map_one,map_ofNat,Complex.conj_ofReal,
    cross_conj,pot_conj,ip_conj] at hn
  simp only [ip_neg] at hp
  have hcomb :
      (∑ i, (cross (d i) (d i) n + (-momentumFactor L n i) * cross (d i) φ n)) +
      (∑ i, (cross (d i) (d i) n + (-momentumFactor L n i) * cross φ (d i) n)) =
      2 * (∑ i, cross (d i) (d i) n) - (L.lapSymbol n : ℂ) * cross φ φ n := by
    rw [← Finset.sum_add_distrib]
    have hi (i) : (cross (d i) (d i) n + (-momentumFactor L n i) * cross (d i) φ n) +
        (cross (d i) (d i) n + (-momentumFactor L n i) * cross φ (d i) n) =
        2 * cross (d i) (d i) n + (L.momentum 0 n i : ℂ)^2 * cross φ φ n := by
      have hc := cross_derivative L κ he.1.1 hB i n
      change cross (d i) φ n + cross φ (d i) n = _ at hc
      calc
        _ = 2 * cross (d i) (d i) n - momentumFactor L n i * (cross (d i) φ n + cross φ (d i) n) := by ring
        _ = _ := by rw [hc, ←mul_assoc,ip_sq]; ring
    simp_rw [hi]
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.sum_mul]
    simp only [Lattice.lapSymbol,Lattice.kin,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_sum,
      Complex.ofReal_pow]
    ring
  simp only [←cross_self]
  change _ = _ - (1/2:ℂ) * (∑ i, cross (d i) (d i) n) + _
  linear_combination (1/2:ℂ) * hp + (1/2:ℂ) * hn - (1/4:ℂ) * hcomb

/-- The Laplacian of `|φ|²` is the integrable function `4 (v - ε) |φ|² + 2 |(∇ + ik) φ|²`. -/
theorem orbital_density_isLaplacian (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {φ : Cell → ℂ} {ε : ℝ} (hv : AEStronglyMeasurable v μcell)
    (he : IsWeakEigen L v κ φ ε) (hB : MemLp φ ∞ μcell) :
    IsLaplacian L (fun x => ‖φ x‖^2) (fun x =>
      4 * (v x * ‖φ x‖^2 - ε * ‖φ x‖^2) + 2 * ∑ i, ‖covGrad L κ he.1.1 i x‖^2) := by
  let r (x : Cell) := ‖φ x‖^2
  let p (x : Cell) := v x * r x
  let t (i : Fin 3) (x : Cell) := ‖covGrad L κ he.1.1 i x‖^2
  have hr : Integrable r μcell := he.1.1.1.integrable_norm_pow (p := 2) (by decide)
  have hp : Integrable p μcell := he.1.2.mono' (hv.mul hr.1) (by
    filter_upwards with x
    simp [p,r,Real.norm_eq_abs])
  have ht (i) : Integrable (t i) μcell := (Lp.memLp _).integrable_norm_pow (p := 2) (by decide)
  have hT : Integrable (fun x => ∑ i, t i x) μcell :=
    integrable_finsetSum Finset.univ (fun i _ => ht i)
  refine ⟨hr, ((hp.sub (hr.const_mul ε)).const_mul 4).add (hT.const_mul 2), ?_⟩
  intro n
  let W (a : Cell → ℝ) (x : Cell) := wave (-n) x * (a x : ℂ)
  have hW (a : Cell → ℝ) (ha : Integrable a μcell) : Integrable (W a) μcell :=
    ha.ofReal.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (.of_forall fun x => (norm_mFourier_apply (-n) x).le)
  have hWT := integrable_finsetSum Finset.univ (fun i _ => hW _ (ht i))
  have hcast : (fun x => wave (-n) x * ((4 * (p x - ε*r x) + 2 * ∑ i, t i x : ℝ) : ℂ)) =
      fun x => 4 * (W p x - (ε:ℂ) * W r x) + 2 * ∑ i, W (t i) x := by
    funext x
    dsimp only [W]
    push_cast
    rw [←Finset.mul_sum]
    ring
  have K : (∫ x, W p x ∂μcell) = (ε:ℂ) * (∫ x, W r x ∂μcell) -
    (1/2:ℂ) * ∑ i, (∫ x, W (t i) x ∂μcell) + (1/4:ℂ)*(L.lapSymbol n : ℂ)*(∫ x, W r x ∂μcell) := by
    simpa only [W,wave,p,r,t,coeff,Complex.ofReal_mul] using orbital_potential_density_coeff L he hB n
  change (∫ x, wave (-n) x * ((4 * (p x - ε*r x) + 2 * ∑ i, t i x : ℝ) : ℂ) ∂μcell) = _
  have h₁ : Integrable (fun x => 4 * (W p x - (ε:ℂ) * W r x)) μcell :=
    ((hW _ hp).sub ((hW _ hr).const_mul (ε:ℂ))).const_mul 4
  have h₂ : Integrable (fun x => 2 * ∑ i, W (t i) x) μcell := hWT.const_mul 2
  rw [hcast,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_sub (hW _ hp) ((hW _ hr).const_mul (ε:ℂ)),
    integral_const_mul,integral_finsetSum _ (fun i _ => hW _ (ht i))]
  change _ = (L.lapSymbol n : ℂ) * (∫ x, W r x ∂μcell)
  linear_combination (4:ℂ) * K

end ThermalCrystals.Quotient
