import ThermalCrystals.GammaDiamagnetic
import ThermalCrystals.GammaVariational
import ThermalCrystals.Uniqueness.GibbsL2Forms
import ThermalCrystals.ProbeFree

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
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
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using eigenbasis_integral_norm_sq E n

/-- Common Γ ground and both spectral comparisons at arbitrary designated
zone points, without imposing any state or mass constraint at other fibres. -/
theorem ground_comparisons {I : Type*} {L : Lattice} {β μ : ℝ} {v : Cell → ℝ}
    (E : ∀ κ, Eigenbasis L v κ) (k : I → Fin 3 → ℝ) (hk : ∀ j, k j ∈ BZ)
    (hβ : 0 < β) (hfd₀ : Summable fun i => fd β μ ((E 0).ε i))
    (hfd : ∀ j, Summable fun i => fd β μ ((E (k j)).ε i))
    (hv : AEStronglyMeasurable v μcell) {C : ℝ}
    (hC : ∀ κ ∈ BZ, ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re) :
    ∃ (i₀ : ℕ) (ij : I → ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(E 0).φ i₀ x‖) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, (g x)^2 ∂μcell) = 1 ∧ IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((E 0).ε i₀) ∧
      (∀ n, (E 0).ε i₀ ≤ (E 0).ε n) ∧
      (∀ j n, (E (k j)).ε (ij j) ≤ (E (k j)).ε n) ∧
      (∀ j n, (E 0).ε i₀ ≤ (E (k j)).ε n) ∧
      ∀ j, (E (k j)).ε (ij j) ≤ (E 0).ε i₀ + L.kin (k j) 0 := by
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  obtain ⟨i₀,hmin⟩ := eigenbasis_has_bottom (E 0) hβ hfd₀
  choose ij hminj using fun j => eigenbasis_has_bottom (E (k j)) hβ (hfd j)
  let g := fun x => ‖(E 0).φ i₀ x‖
  let f := fun x => (g x : ℂ)
  have hf : FormDom v f := modulus_formDom ((E 0).eigen i₀).1
  have hnorm : (inner2 f f).re = 1 := eigen_modulus_normalized (E 0) i₀
  have hl : ∀ u, FormDom v u → (E 0).ε i₀ * (inner2 u u).re ≤ (form L v 0 u u).re :=
    fun u hu => spectral_rayleigh hv _ hmin (hC 0 h0) hu
  have he : (form L v 0 f f).re = (E 0).ε i₀ := by
    have hu := modulus_form_le L 0 hv ((E 0).eigen i₀).1
    have hh := hl f hf
    rw [hnorm,mul_one] at hh
    exact le_antisymm (hu.trans_eq (eigen_form_re _ _)) hh
  refine ⟨i₀,ij,g,fun _ => rfl,fun x => norm_nonneg _,eigenbasis_integral_norm_sq _ _,
    weakEigen_of_rayleigh_eq hv hl hf (by rw [hnorm,mul_one,he]),hmin,hminj,?_,?_⟩
  · intro j n
    let F := E (k j)
    have hd := modulus_form_le L (k j) hv (F.eigen n).1
    have hb := hl _ (modulus_formDom (F.eigen n).1)
    rw [eigen_modulus_normalized, mul_one] at hb
    exact hb.trans (hd.trans_eq (eigen_form_re F n))
  · intro j
    let κ := k j
    have hb := spectral_rayleigh hv (E κ) (hminj j) (hC κ (hk j)) hf
    rw [hnorm,mul_one] at hb
    have ht := congrArg Complex.re (real_trial_form L v κ hf.1)
    change (form L v κ f f).re = _ at ht
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at ht
    change (form L v κ f f).re = (form L v 0 f f).re + L.kin κ 0 * (inner2 f f).re at ht
    rwa [ht,he,hnorm,mul_one] at hb

theorem gamma_bottom_le_average {L : Lattice} {v : Cell → ℝ} (hv : Integrable v μcell)
    (E : Eigenbasis L v 0) {C e : ℝ} (hmin : ∀ n, e ≤ E.ε n)
    (hC : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v 0 f f).re) :
    e ≤ ∫ x, v x ∂μcell := by
  let u : Cell → ℂ := fun x => UnitAddTorus.mFourier 0 x
  have hu : FormDom v u := ⟨memH1_mFourier _, by
    simpa only [u,norm_mFourier_apply,one_pow,mul_one] using hv.abs⟩
  have h := spectral_rayleigh hv.aestronglyMeasurable E hmin hC hu
  have hnorm : inner2 u u = 1 := (inner2_mFourier 0 0).trans (ite_eq_left rfl)
  have hk := (isWeakEigen_zero_mFourier L 0 0).2 u (formDom_zero_mFourier _)
  change kinForm L 0 u u + _ = (L.kin 0 0 : ℂ) * inner2 u u at hk
  have hk0 : kinForm L 0 u u = 0 := by
    simpa only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero,
      show L.kin 0 0 = 0 by simp [Lattice.kin,Lattice.momentum,Matrix.mulVec,dotProduct]] using hk
  rw [hnorm,Complex.one_re,mul_one,(form_self_re L v 0 hv.aestronglyMeasurable hu).2,hk0] at h
  simpa only [Complex.zero_re,zero_add,u,norm_mFourier_apply,one_pow,mul_one] using h

end ThermalCrystals.GammaGround
