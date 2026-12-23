module

public import ThermalCrystals.QuotientCovProducts
public import ThermalCrystals.Uniqueness.Fourier
public import ThermalCrystals.FreeElectrons
public import ThermalCrystals.FourierCoefficients

/-!
# Integrable weak derivatives on the cell

`WeakDeriv L κ i f d` says that `d` is the weak covariant derivative of `f` in direction `i` of
the fibre `κ`. Both functions are only assumed integrable, so the product of two `H¹` functions
has a weak derivative without any bound on the factors.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

/-- `d` is the weak derivative of `f` in direction `i`, in the fibre `κ`. -/
structure WeakDeriv (L : Lattice) (κ : Fin 3 → ℝ) (i : Fin 3) (f d : Cell → ℂ) : Prop where
  integrable : Integrable f μcell
  integrable_deriv : Integrable d μcell
  coeff_deriv : ∀ n, coeff d n = Complex.I * (L.momentum κ n i : ℂ) * coeff f n

namespace WeakDeriv
variable {L : Lattice} {κ θ : Fin 3 → ℝ} {i : Fin 3} {f g d e : Cell → ℂ}

theorem of_covGrad (hf : MemH1 f) (i : Fin 3) : WeakDeriv L κ i f (covGrad L κ hf i) :=
  ⟨hf.1.integrable one_le_two, (Lp.memLp _).integrable one_le_two, coeff_covGrad L κ hf i⟩

theorem congr (h : WeakDeriv L κ i f d) (hf : f =ᵐ[μcell] g) (hd : d =ᵐ[μcell] e) :
    WeakDeriv L κ i g e :=
  ⟨h.integrable.congr hf, h.integrable_deriv.congr hd, fun n => by
    rw [← coeff_congr_ae hd, ← coeff_congr_ae hf, h.coeff_deriv]⟩

/-- An integrable weak derivative is unique. -/
theorem unique (h : WeakDeriv L κ i f d) (h' : WeakDeriv L κ i f e) : d =ᵐ[μcell] e := by
  have hn : Integrable (fun x => -1 * e x) μcell := h'.integrable_deriv.const_mul _
  have hc (n) : coeff (fun x => -1 * e x) n = -coeff e n := by
    simp only [coeff, neg_mul, one_mul, mul_neg, integral_neg]
  have := Uniqueness.ae_zero_of_coeff_zero (h.integrable_deriv.add hn) fun n => by
    rw [show coeff (d + fun x => -1 * e x) n = _ from coeff_add_of_integrable h.integrable_deriv hn n,
      hc, h.coeff_deriv, h'.coeff_deriv, add_neg_cancel]
  filter_upwards [this] with x hx
  simp only [Pi.add_apply, Pi.zero_apply] at hx
  linear_combination hx

theorem add (hf : WeakDeriv L κ i f d) (hg : WeakDeriv L κ i g e) :
    WeakDeriv L κ i (fun x => f x + g x) (fun x => d x + e x) :=
  ⟨hf.integrable.add hg.integrable, hf.integrable_deriv.add hg.integrable_deriv, fun n => by
    rw [coeff_add_of_integrable hf.integrable_deriv hg.integrable_deriv,
      coeff_add_of_integrable hf.integrable hg.integrable, hf.coeff_deriv, hg.coeff_deriv, mul_add]⟩

theorem const_mul (c : ℂ) (hf : WeakDeriv L κ i f d) :
    WeakDeriv L κ i (fun x => c * f x) (fun x => c * d x) := by
  exact ⟨hf.integrable.const_mul c, hf.integrable_deriv.const_mul c, fun n => by
    rw [coeff_const_mul, coeff_const_mul, hf.coeff_deriv]; ring⟩

theorem sum {ι : Type*} (s : Finset ι) {f d : ι → Cell → ℂ}
    (h : ∀ c ∈ s, WeakDeriv L κ i (f c) (d c)) :
    WeakDeriv L κ i (fun x => ∑ c ∈ s, f c x) (fun x => ∑ c ∈ s, d c x) :=
  ⟨integrable_finsetSum _ fun c hc => (h c hc).integrable,
    integrable_finsetSum _ fun c hc => (h c hc).integrable_deriv, fun n => by
    rw [coeff_finsetSum _ fun c hc => (h c hc).integrable_deriv,
      coeff_finsetSum _ fun c hc => (h c hc).integrable, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc => (h c hc).coeff_deriv n⟩

/-- Constants have derivative zero in the fibre zero. -/
theorem const (c : ℂ) : WeakDeriv L 0 i (fun _ => c) (fun _ => 0) := by
  refine ⟨integrable_const _, integrable_zero _ _ _, fun n => ?_⟩
  have he : (fun _ : Cell => c) = c • (fun x => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) x) := by
    funext x
    simp [UnitAddTorus.mFourier_zero]
  rw [he, coeff_smul, coeff_mFourier]
  split_ifs with hn
  · subst hn
    simp [coeff, Lattice.momentum, Matrix.mulVec, dotProduct]
  · simp [coeff]

/-- The Leibniz rule. The momenta of the two fibres add. -/
theorem mul (hf : WeakDeriv L κ i f d) (hg : WeakDeriv L θ i g e) (hf2 : MemLp f 2 μcell)
    (hg2 : MemLp g 2 μcell) (hd2 : MemLp d 2 μcell) (he2 : MemLp e 2 μcell) :
    WeakDeriv L (κ + θ) i (fun x => f x * g x) (fun x => d x * g x + f x * e x) := by
  refine ⟨hf2.integrable_mul hg2, (hd2.integrable_mul hg2).add (hf2.integrable_mul he2),
    coeff_mul_rule_L1 hf2 hg2 hd2 he2 hf.coeff_deriv hg.coeff_deriv fun n k => ?_⟩
  have h : (fun j => (n j : ℝ) + (κ + θ) j) =
      (fun j => (k j : ℝ) + κ j) + fun j => ((n - k) j : ℝ) + θ j := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  unfold Lattice.momentum
  rw [h, Matrix.mulVec_add, smul_add]
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add]

/-- Conjugation reverses the fibre. -/
theorem star (hf : WeakDeriv L κ i f d) :
    WeakDeriv L (-κ) i (fun x => conj (f x)) (fun x => conj (d x)) := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.integrable,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.integrable_deriv, fun n => ?_⟩
  have h : (fun j => ((-n) j : ℝ) + κ j) = -(fun j => (n j : ℝ) + (-κ) j) := by
    funext j
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have hm : L.momentum κ (-n) i = -L.momentum (-κ) n i := by
    unfold Lattice.momentum
    rw [h, Matrix.mulVec_neg, smul_neg, Pi.neg_apply]
  rw [coeff_conj, coeff_conj, hf.coeff_deriv, hm, Complex.ofReal_neg]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Passage from the fibre `κ` to the fibre zero. -/
theorem shift (hf : WeakDeriv L κ i f d) :
    WeakDeriv L 0 i f fun x => d x - Complex.I * (L.momentum κ 0 i : ℂ) * f x := by
  have hc : Integrable (fun x => -(Complex.I * (L.momentum κ 0 i : ℂ)) * f x) μcell :=
    hf.integrable.const_mul _
  refine ⟨hf.integrable, hf.integrable_deriv.sub (hf.integrable.const_mul _), fun n => ?_⟩
  have h : (fun j => (n j : ℝ) + κ j) = (fun j => (n j : ℝ)) + κ := rfl
  have hm : L.momentum κ n i = L.momentum 0 n i + L.momentum κ 0 i := by
    simp [Lattice.momentum, h, Matrix.mulVec_add, mul_add]
  rw [show (fun x => d x - Complex.I * (L.momentum κ 0 i : ℂ) * f x) =
    fun x => d x + -(Complex.I * (L.momentum κ 0 i : ℂ)) * f x by funext x; ring,
    coeff_add_of_integrable hf.integrable_deriv hc, coeff_const_mul, hf.coeff_deriv, hm]
  push_cast
  ring

theorem re (hf : WeakDeriv L 0 i f d) :
    WeakDeriv L 0 i (fun x => ((f x).re : ℂ)) (fun x => ((d x).re : ℂ)) := by
  have h := (hf.add (by simpa only [neg_zero] using hf.star)).const_mul (1 / 2)
  refine h.congr (.of_forall fun x => ?_) (.of_forall fun x => ?_) <;>
  · simp only [Complex.add_conj]
    push_cast
    ring

/-- The derivative of the real inner product of two functions in the same fibre. -/
theorem re_inner (hf : WeakDeriv L κ i f d) (hg : WeakDeriv L κ i g e) (hf2 : MemLp f 2 μcell)
    (hg2 : MemLp g 2 μcell) (hd2 : MemLp d 2 μcell) (he2 : MemLp e 2 μcell) :
    WeakDeriv L 0 i (fun x => ((conj (f x) * g x).re : ℂ))
      (fun x => ((conj (d x) * g x).re + (conj (f x) * e x).re : ℝ)) := by
  have h := hf.star.mul hg hf2.star hg2 hd2.star he2
  rw [neg_add_cancel] at h
  exact h.re.congr .rfl (.of_forall fun x => by simp only [Complex.add_re])

/-- Square integrable weak derivatives in all directions give membership in `H¹`. -/
theorem memH1 {d : Fin 3 → Cell → ℂ} (h : ∀ i, WeakDeriv L κ i f (d i)) (hf : MemLp f 2 μcell)
    (hd : ∀ i, MemLp (d i) 2 μcell) :
    ∃ hm : MemH1 f, ∀ i, (covGrad L κ hm i : Cell → ℂ) =ᵐ[μcell] d i := by
  have hz (i) : WeakDeriv L 0 i f fun x => d i x - Complex.I * (L.momentum κ 0 i : ℂ) * f x := by
    exact (h i).shift
  have hm : MemH1 f := by
    have hL (i) : MemLp (fun x => d i x - Complex.I * (L.momentum κ 0 i : ℂ) * f x) 2 μcell :=
      (hd i).sub (hf.const_mul _)
    refine memH1_of_gradient_coeff L hf (fun i => (hL i).toLp _) fun i n => ?_
    rw [coeff_congr_ae (hL i).coeFn_toLp]
    exact (hz i).coeff_deriv n
  exact ⟨hm, fun i => (of_covGrad hm i).unique (h i)⟩

end WeakDeriv
end ThermalCrystals.Quotient
