module

public import ThermalCrystals.Uniqueness.Gibbs

/-! A Hermitian form that is bounded below dominates the sum of its eigenvalues weighted by the
squared coefficients. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- For a nonnegative form, a finite sum of the eigenvalues times the squared coefficients of `x`
is at most the form at `x`. -/
theorem finite_positive_form_spectral_le {D ι : Type*} [AddCommGroup D] [Module ℂ D] [DecidableEq ι]
    (q h : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hq : q.IsSymm)
    (hnon : ∀ x, 0 ≤ (q x x).re) (b : ι → D) (ε : ι → ℝ)
    (horth : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (heig : ∀ i x, q (b i) x = (ε i : ℂ) * h (b i) x)
    (s : Finset ι) (x : D) :
    (∑ i ∈ s, ε i * ‖h (b i) x‖ ^ 2) ≤ (q x x).re := by
  classical
  let z : ι → ℂ := fun i => h (b i) x
  let p : D := ∑ i ∈ s, z i • b i
  let a : ℝ := ∑ i ∈ s, ε i * ‖z i‖ ^ 2
  have hbp (i : ι) (hi : i ∈ s) : h (b i) p = z i := by
    dsimp [p]
    simp only [map_sum, map_smul, horth, smul_eq_mul]
    simp [hi]
  have hpx : q p x = (a : ℂ) := by
    dsimp [p]
    rw [LinearMap.map_sum₂]
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, heig]
    dsimp [a, z]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (ε i : ℂ) * (conj (h (b i) x) * h (b i) x) := by ring
      _ = _ := by rw [Complex.conj_mul']
  have hpp : q p p = (a : ℂ) := by
    dsimp [p]
    rw [LinearMap.map_sum₂]
    change (∑ i ∈ s, q (z i • b i) p) = _
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, heig]
    apply Eq.trans (Finset.sum_congr rfl (fun i hi => by rw [hbp i hi]))
    dsimp [a]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (ε i : ℂ) * (conj (z i) * z i) := by ring
      _ = _ := by rw [Complex.conj_mul']
  have hxp : q x p = (a : ℂ) := by rw [← hq.eq p x, hpx]; simp
  have hr := hnon (x - p)
  have he : q (x-p) (x-p) = q x x - (a : ℂ) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hpx, hpp, hxp]
    ring
  rw [he, Complex.sub_re, Complex.ofReal_re] at hr
  change a ≤ _
  linarith

/-- For a nonnegative form, the sum over all eigenvalues converges and is at most the form at `x`,
whatever `x` is. -/
theorem positive_form_spectral_le {D ι : Type*} [AddCommGroup D] [Module ℂ D]
    [DecidableEq ι] (q h : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (hq : q.IsSymm)
    (hnon : ∀ x, 0 ≤ (q x x).re) (b : ι → D) (ε : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (horth : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (heig : ∀ i x, q (b i) x = (ε i : ℂ) * h (b i) x) (x : D) :
    (Summable fun i => ε i * ‖h (b i) x‖ ^ 2) ∧
      (∑' i, ε i * ‖h (b i) x‖ ^ 2) ≤ (q x x).re := by
  have hpos : 0 ≤ (fun i => ε i * ‖h (b i) x‖ ^ 2) :=
    fun i => mul_nonneg (hε i) (sq_nonneg _)
  have hfin := fun s => finite_positive_form_spectral_le q h hq hnon b ε horth heig s x
  exact ⟨summable_of_sum_le hpos hfin, Real.tsum_le_of_sum_le hpos hfin⟩
end ThermalCrystals.Uniqueness
