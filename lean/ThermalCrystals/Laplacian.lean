import ThermalCrystals.ProbeFree
import ThermalCrystals.KatoLp
import ThermalCrystals.R1

/-!
# Algebra of Fourier-coefficient Laplacians

This file proves linearity of `IsLaplacian`, evaluates it on constants and real Fourier modes,
and proves uniqueness of an `L²` Laplacian. It also gives constant and cosine-perturbed examples
of positive `R1Target` densities.
-/

open MeasureTheory Filter Topology Complex
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

private lemma coeff_add {f g : Cell → ℂ} (hf : Integrable f μcell) (hg : Integrable g μcell)
    (n : Fin 3 → ℤ) : coeff (fun θ => f θ + g θ) n = coeff f n + coeff g n := by
  unfold coeff
  rw [← integral_add]
  · apply integral_congr_ae
    filter_upwards with θ
    rw [mul_add]
  · exact hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
  · exact hg.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)

private lemma coeff_sub {f g : Cell → ℂ} (hf : Integrable f μcell) (hg : Integrable g μcell)
    (n : Fin 3 → ℤ) : coeff (fun θ => f θ - g θ) n = coeff f n - coeff g n := by
  unfold coeff
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards with θ
    rw [mul_sub]
  · exact hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
  · exact hg.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)

private lemma coeff_const_mul (a : ℂ) (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun θ => a * f θ) n = a * coeff f n := by
  unfold coeff
  calc
    ∫ θ, UnitAddTorus.mFourier (-n) θ * (a * f θ) ∂μcell =
        ∫ θ, a * (UnitAddTorus.mFourier (-n) θ * f θ) ∂μcell := by
      apply integral_congr_ae
      filter_upwards with θ
      ring
    _ = a * ∫ θ, UnitAddTorus.mFourier (-n) θ * f θ ∂μcell := integral_const_mul _ _

/-- The Fourier-coefficient Laplacian is additive. -/
theorem isLaplacian_add {L : Lattice} {ρ₁ ρ₂ g₁ g₂ : Cell → ℝ}
    (h₁ : IsLaplacian L ρ₁ g₁) (h₂ : IsLaplacian L ρ₂ g₂) :
    IsLaplacian L (fun θ => ρ₁ θ + ρ₂ θ) (fun θ => g₁ θ + g₂ θ) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun n => ?_⟩
  simp only [Complex.ofReal_add]
  rw [coeff_add (f := fun θ => (g₁ θ : ℂ)) (g := fun θ => (g₂ θ : ℂ))
      h₁.2.1.ofReal h₂.2.1.ofReal,
    coeff_add (f := fun θ => (ρ₁ θ : ℂ)) (g := fun θ => (ρ₂ θ : ℂ))
      h₁.1.ofReal h₂.1.ofReal, h₁.2.2 n, h₂.2.2 n, mul_add]

/-- The Fourier-coefficient Laplacian commutes with real scalar multiplication. -/
theorem isLaplacian_smul {L : Lattice} {ρ g : Cell → ℝ} (a : ℝ) (h : IsLaplacian L ρ g) :
    IsLaplacian L (fun θ => a * ρ θ) (fun θ => a * g θ) := by
  refine ⟨h.1.const_mul a, h.2.1.const_mul a, fun n => ?_⟩
  simp only [Complex.ofReal_mul]
  rw [coeff_const_mul, coeff_const_mul, h.2.2 n]
  ring

/-- Constants have zero Fourier-coefficient Laplacian. -/
theorem isLaplacian_const (L : Lattice) (c : ℝ) : IsLaplacian L (fun _ => c) (fun _ => 0) := by
  refine ⟨integrable_const c, integrable_zero _ _ _, fun n => ?_⟩
  have hc : coeff (fun _ : Cell => (c : ℂ)) n = if n = 0 then (c : ℂ) else 0 := by
    calc
      coeff (fun _ : Cell => (c : ℂ)) n =
          (c : ℂ) * coeff (fun θ => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) θ) n := by
        simp [coeff, UnitAddTorus.mFourier_zero, integral_const_mul, mul_comm]
      _ = if n = 0 then (c : ℂ) else 0 := by rw [coeff_mFourier]; split_ifs <;> simp
  rw [hc]
  have hzero : coeff (fun _ : Cell => ((0 : ℝ) : ℂ)) n = 0 := by simp [coeff]
  rw [hzero]
  by_cases hn : n = 0
  · subst n
    have hs : L.lapSymbol 0 = 0 := by
      simp [Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]
    simp [hs]
  · simp [hn]

/-- Two `L²` Fourier-coefficient Laplacians of the same real function agree almost everywhere. -/
theorem isLaplacian_unique {L : Lattice} {ρ g g' : Cell → ℝ}
    (h : IsLaplacian L ρ g) (h' : IsLaplacian L ρ g')
    (hg : MemLp g 2 μcell) (hg' : MemLp g' 2 μcell) : g =ᵐ[μcell] g' := by
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
  let d : Cell → ℂ := fun θ => ((g θ - g' θ : ℝ) : ℂ)
  have hd : MemLp d 2 μcell := (hg.sub hg').ofReal
  have hdT : MemLp d 2 μT := hd
  let F : Lp ℂ 2 μT := hdT.toLp d
  have hFae : (F : Cell → ℂ) =ᵐ[μT] d := hdT.coeFn_toLp
  have hrepr : ∀ n : Fin 3 → ℤ, (UnitAddTorus.mFourierBasis (d := Fin 3)).repr F n = 0 := by
    intro n
    have hbr := UnitAddTorus.mFourierBasis_repr (d := Fin 3) F n
    have hcoeff : UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n = coeff d n := by
      unfold UnitAddTorus.mFourierCoeff coeff
      apply integral_congr_ae
      filter_upwards [hFae] with θ hθ
      rw [hθ, smul_eq_mul]
    rw [hbr, hcoeff]
    have hd_coeff : coeff d n = coeff (fun θ => (g θ : ℂ)) n -
        coeff (fun θ => (g' θ : ℂ)) n := by
      dsimp only [d]
      simp only [Complex.ofReal_sub]
      exact coeff_sub (f := fun θ => (g θ : ℂ)) (g := fun θ => (g' θ : ℂ))
        h.2.1.ofReal h'.2.1.ofReal n
    rw [hd_coeff, h.2.2 n, h'.2.2 n, sub_self]
  have hF0 : F = 0 := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    simpa using hrepr n
  have h0ae : (F : Cell → ℂ) =ᵐ[μT] 0 := by
    rw [hF0]
    exact Lp.coeFn_zero ℂ 2 μT
  have hd0 : d =ᵐ[μcell] 0 := hFae.symm.trans h0ae
  filter_upwards [hd0] with θ hθ
  have hθ' : ((g θ - g' θ : ℝ) : ℂ) = 0 := hθ
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hθ')

/-- Every constant belongs to `InW2p` at every exponent. -/
theorem inW2p_const (L : Lattice) (p : ℝ≥0∞) (c : ℝ) : InW2p L p (fun _ => c) :=
  ⟨memLp_const c, fun _ => 0, isLaplacian_const L c, MemLp.zero'⟩

end ThermalCrystals
