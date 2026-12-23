module

public import ThermalCrystals.GammaDiamagnetic
public import ThermalCrystals.GammaVariational
public import ThermalCrystals.Uniqueness.GibbsL2Forms
public import ThermalCrystals.FreeElectrons
public import ThermalCrystals.MeasurableEigen

/-! Comparison of the lowest eigenvalues of the fibres by the diamagnetic inequality. -/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

theorem modulus_formDom {v : Cell → ℝ} {f : Cell → ℂ} (hf : FormDom v f) :
    FormDom v (fun x => (‖f x‖ : ℂ)) := by
  exact ⟨modulus_memH1 hf.1, by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using hf.2⟩

theorem modulus_form_le (L : Lattice) (κ : Fin 3 → ℝ) {v : Cell → ℝ}
    (hv : AEStronglyMeasurable v μcell) {f : Cell → ℂ} (hf : FormDom v f) :
    (form L v 0 (fun x => (‖f x‖ : ℂ)) (fun x => (‖f x‖ : ℂ))).re ≤
      (form L v κ f f).re := by
  rw [(form_self_re L v 0 hv (modulus_formDom hf)).2, (form_self_re L v κ hv hf).2]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm]
  apply add_le_add_left
  rw [kinForm_eq_covGrad L 0 (modulus_memH1 hf.1) (modulus_memH1 hf.1), kinForm_eq_covGrad L κ hf.1 hf.1]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im, zero_div, zero_mul, sub_zero, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  rw [inner2_self_re (Lp.memLp _), inner2_self_re (Lp.memLp _)]
  exact modulus_partial_energy_le L κ hf.1 i

private theorem eigen_form_re {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (n : ℕ) : (form L v κ (E.φ n) (E.φ n)).re = E.ε n := by
  rw [(E.eigen n).2 _ (E.eigen n).1,E.orthonormal n n,ite_eq_left rfl,mul_one,Complex.ofReal_re]

private theorem eigen_modulus_normalized {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (n : ℕ) :
    (inner2 (fun x => (‖E.φ n x‖ : ℂ)) (fun x => (‖E.φ n x‖ : ℂ))).re = 1 := by
  rw [inner2_self_re (modulus_memH1 (E.eigen n).1.1).1]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using MeasurableEigen.integral_orbital_norm_sq E n

/-- Let `i₀` be a lowest level at zero momentum. No level at the momentum `κ` lies below it, and
some level at `κ` exceeds it by at most the kinetic energy of that momentum. -/
theorem zero_momentum_comparison {L : Lattice} {β μ : ℝ} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E₀ : Eigenbasis L v 0) (E : Eigenbasis L v κ) (hκ : κ ∈ BZ) (hβ : 0 < β)
    (hfd : Summable fun i => fd β μ (E.ε i)) (hv : AEStronglyMeasurable v μcell) {C : ℝ}
    (hC : ∀ κ ∈ BZ, ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    {i₀ : ℕ} (hmin : ∀ n, E₀.ε i₀ ≤ E₀.ε n) :
    (∀ n, E₀.ε i₀ ≤ E.ε n) ∧ ∃ j, E.ε j ≤ E₀.ε i₀ + L.kin κ 0 := by
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  have hl : ∀ u, FormDom v u → E₀.ε i₀ * (inner2 u u).re ≤ (form L v 0 u u).re :=
    fun u hu => spectral_rayleigh hv _ hmin (hC 0 h0) hu
  constructor
  · intro n
    have hd := modulus_form_le L κ hv (E.eigen n).1
    have hb := hl _ (modulus_formDom (E.eigen n).1)
    rw [eigen_modulus_normalized, mul_one] at hb
    exact hb.trans (hd.trans_eq (eigen_form_re E n))
  · obtain ⟨j,hminj⟩ := eigenbasis_has_bottom E hβ hfd
    let g := fun x => ‖E₀.φ i₀ x‖
    let f := fun x => (g x : ℂ)
    have hf : FormDom v f := modulus_formDom (E₀.eigen i₀).1
    have hnorm : (inner2 f f).re = 1 := eigen_modulus_normalized E₀ i₀
    have he : (form L v 0 f f).re ≤ E₀.ε i₀ :=
      (modulus_form_le L 0 hv (E₀.eigen i₀).1).trans_eq (eigen_form_re _ _)
    have hb := spectral_rayleigh hv E hminj (hC κ hκ) hf
    rw [hnorm,mul_one] at hb
    have ht := congrArg Complex.re (real_trial_form L v κ hf.1)
    change (form L v κ f f).re = _ at ht
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at ht
    change (form L v κ f f).re = (form L v 0 f f).re + L.kin κ 0 * (inner2 f f).re at ht
    rw [hnorm,mul_one] at ht
    exact ⟨j, hb.trans (ht.trans_le (add_le_add_left he _))⟩

end ThermalCrystals.GammaGround
