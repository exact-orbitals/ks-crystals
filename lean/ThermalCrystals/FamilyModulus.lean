module

public import ThermalCrystals.WeakDerivative
public import ThermalCrystals.GammaDiamagnetic
public import ThermalCrystals.H1Basics

/-!
# The modulus of a finite family of `H¹` functions

For a finite family `ψ` of `H¹` functions, possibly in different Bloch fibres, the function
`a = √(δ² + ∑ |ψ|²)` is in `H¹`, and `a ∇a = ∑ Re (ψ̄ Dψ)`.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

/-- The regularized modulus of a finite family. -/
def familyModulus {ι : Type*} [Fintype ι] (δ : ℝ) (ψ : ι → Cell → ℂ) (x : Cell) : ℝ :=
  √(δ ^ 2 + ∑ c, ‖ψ c x‖ ^ 2)

variable {ι : Type*} [Fintype ι] {ψ : ι → Cell → ℂ} {δ : ℝ}

theorem familyModulus_sq (x : Cell) :
    familyModulus δ ψ x ^ 2 = δ ^ 2 + ∑ c, ‖ψ c x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem familyModulus_pos (hδ : 0 < δ) (x : Cell) : 0 < familyModulus δ ψ x :=
  Real.sqrt_pos.mpr (by positivity)

theorem familyModulus_memH1 (hψ : ∀ c, MemH1 (ψ c)) :
    MemH1 fun x => (familyModulus δ ψ x : ℂ) := by
  classical
  suffices h : ∀ s : Finset ι, MemH1 fun x => ((√(δ ^ 2 + ∑ c ∈ s, ‖ψ c x‖ ^ 2) : ℝ) : ℂ) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h := memH1_smul (memH1_mFourier 0) ((√(δ ^ 2) : ℝ) : ℂ)
    convert h using 1
    funext x
    simp [UnitAddTorus.mFourier_zero]
  | insert a s ha ih =>
    have h := GammaGround.modulus_memH1
      (memH1_add ih (memH1_smul (GammaGround.modulus_memH1 (hψ a)) Complex.I))
    convert h using 1
    funext x
    have hr : 0 ≤ δ ^ 2 + ∑ c ∈ s, ‖ψ c x‖ ^ 2 := by positivity
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I,
      Complex.norm_add_mul_I, Real.sq_sqrt hr, Finset.sum_insert ha]
    congr 2
    ring

/-- The gradient of the modulus: `a ∇a = ∑ Re (ψ̄ Dψ)`. -/
theorem familyModulus_grad (L : Lattice) (κ : ι → Fin 3 → ℝ) (hψ : ∀ c, MemH1 (ψ c)) (i : Fin 3) :
    ∀ᵐ x ∂μcell, (familyModulus δ ψ x : ℂ) *
        covGrad L 0 (familyModulus_memH1 (δ := δ) hψ) i x =
      ((∑ c, (conj (ψ c x) * covGrad L (κ c) (hψ c) i x).re : ℝ) : ℂ) := by
  have hA := familyModulus_memH1 (δ := δ) hψ
  have h1 := (WeakDeriv.of_covGrad (L := L) (κ := 0) hA i).mul
    (WeakDeriv.of_covGrad (L := L) (κ := 0) hA i) hA.1 hA.1 (Lp.memLp _) (Lp.memLp _)
  rw [add_zero] at h1
  have h2 := (WeakDeriv.const (L := L) (i := i) ((δ ^ 2 : ℝ) : ℂ)).add
    (WeakDeriv.sum Finset.univ fun c _ => (WeakDeriv.of_covGrad (L := L) (κ := κ c) (hψ c) i).re_inner
      (WeakDeriv.of_covGrad (hψ c) i) (hψ c).1 (hψ c).1 (Lp.memLp _) (Lp.memLp _))
  have h3 := h1.unique (h2.congr (.of_forall fun x => ?_) .rfl)
  · filter_upwards [h3] with x hx
    have hs (c) : (conj (covGrad L (κ c) (hψ c) i x) * ψ c x).re =
        (conj (ψ c x) * covGrad L (κ c) (hψ c) i x).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [hs, zero_add, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← Finset.mul_sum] at hx
    push_cast
    linear_combination hx / 2
  · have h := congrArg (fun t : ℝ => (t : ℂ)) (familyModulus_sq (δ := δ) (ψ := ψ) x)
    have hs (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sum] at h
    simp only [hs, Complex.ofReal_pow]
    linear_combination -h

end ThermalCrystals.Quotient
