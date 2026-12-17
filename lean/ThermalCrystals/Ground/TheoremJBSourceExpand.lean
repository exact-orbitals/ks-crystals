import ThermalCrystals.Ground.TheoremJBSourceSplit
import ThermalCrystals.Ground.TheoremJTaylorProjection

/-!
# Theorem J (R-inst-B): mode expansion of a tested multiplier source on one sphere

`tested_angCoeff_expand`: with the Taylor projection leaf (KJT, proved in
`TheoremJTaylorProjection`), the split
`tested_angCoeff_split` becomes, on the sphere of radius `r > 0`,

`⟨Θ, r^{−d}[M[f] F]_d^{a'}(r)⟩ = Σ_{j ≤ N} Σ_ι Σ_{e ≤ j + d} Σ_i (κ_{ι,e,i}/j!) r^{j+e−d}
    ⟨M[a_{j,ι}] Θ, r^{−e}[F]_e^i(r)⟩ + r^{−d} ∫ Y_d ⟨Θ, M[1_G rem(rω)] F(rω)⟩ dσ`

with the sphere couplings `κ_{ι,e,i} = ∫ Y_{d,a'} x^ι Y_{e,i}` (`theoremJ_coupling`). By the
selection rule every term with `κ ≠ 0` has `j + e ≥ d` and `j + e − d` even, so the exponent
`(j + e) − d` (natural subtraction) is exact.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground

/-- The sphere coupling `∫ Y_{d,a'} x^ι Y_{e,i}` of a monomial. -/
def theoremJ_coupling (d : ℕ) (a' : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) (e : ℕ)
    (i : Fin (2 * e + 1)) : ℝ :=
  ∫ ω, Yk ⟨d, a'⟩ ω * peval (monoPoly ι) ω * Yk ⟨e, i⟩ ω ∂sphMeasure

/-- The selection rule for monomial couplings. -/
theorem theoremJ_coupling_eq_zero {d : ℕ}
    (a' : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) {e : ℕ} (i : Fin (2 * e + 1))
    (h : j + e < d ∨ j + d < e ∨ Odd (j + d + e)) : theoremJ_coupling d a' ι e i = 0 :=
  taylorProjection.2 j (monoPoly ι) (monoPoly_isHomogeneous ι) d a' e i h

/-- The power bookkeeping of one expansion term. -/
theorem theoremJ_power_eq {r : ℝ} (hr : 0 < r) {d j e : ℕ} (h : d ≤ j + e) :
    r⁻¹ ^ d * r ^ j = r ^ (j + e - d) * r⁻¹ ^ e := by
  have hr0 : r ≠ 0 := hr.ne'
  have e1 : j + e = (j + e - d) + d := by omega
  have h2 : r ^ (j + e - d) * r⁻¹ ^ e * r ^ e * r ^ d = r ^ j * r ^ e := by
    rw [mul_assoc (r ^ (j + e - d)), ← mul_pow, inv_mul_cancel₀ hr0, one_pow, mul_one, ← pow_add,
      ← e1, pow_add]
  have h3 : r⁻¹ ^ d * r ^ j * r ^ e * r ^ d = r ^ j * r ^ e := by
    have : r⁻¹ ^ d * r ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
    calc r⁻¹ ^ d * r ^ j * r ^ e * r ^ d = (r⁻¹ ^ d * r ^ d) * (r ^ j * r ^ e) := by ring
      _ = r ^ j * r ^ e := by rw [this, one_mul]
  have hne : r ^ e * r ^ d ≠ 0 := by positivity
  have := h3.trans h2.symm
  rw [mul_assoc, mul_assoc (r ^ (j + e - d) * r⁻¹ ^ e)] at this
  exact mul_right_cancel₀ hne this

section
variable {S : Lattice} {n : ℕ}

theorem inner_column_real_smul (w v : ColumnSpace' S n) (t : ℝ) :
    inner ℂ w (t • v) = (t : ℂ) * inner ℂ w v := by
  exact inner_real_smul_right w v t

/-- **Mode expansion of the tested multiplier source on one sphere.** -/
theorem tested_angCoeff_expand (d : ℕ) (a' : Fin (2 * d + 1))
    {r : ℝ} (hr : 0 < r) (F : Phys → ColumnSpace' S n)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure)
    (f : Phys → ColumnIndex' n → ℝ) (hf : ∀ ω : sphere (0 : Phys) 1, BddSymbol (f (r • (ω : Phys))))
    (hfc : Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (f (r • (ω : Phys))))
    {G : Set (ColumnIndex' n)} (hG : MeasurableSet G) {Θ : ColumnSpace' S n}
    (hΘ : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ G)
    (N : ℕ) (a : (j : ℕ) → (Fin j → Fin 3) → ColumnIndex' n → ℝ)
    (ha : ∀ j ι, BddSymbol (a j ι)) :
    let rem : Phys → ColumnIndex' n → ℝ := fun x p => f x p -
      ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * a j ι p
    inner ℂ Θ ((r⁻¹ ^ d) • angCoeff ⟨d, a'⟩ (fun x => spectatorMul' S n (f x) (F x)) r) =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j + d + 1),
        ∑ i : Fin (2 * e + 1),
          (((j ! : ℝ)⁻¹ * theoremJ_coupling d a' ι e i * r ^ (j + e - d) : ℝ) : ℂ) *
            inner ℂ (spectatorMul' S n (a j ι) Θ) ((r⁻¹ ^ e) • angCoeff ⟨e, i⟩ F r)) +
      ((r⁻¹ ^ d : ℝ) : ℂ) * ∫ ω, (Yk ⟨d, a'⟩ ω : ℂ) * inner ℂ Θ
        (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (F (r • (ω : Phys)))) ∂sphMeasure := by
  intro rem
  have hsplit := tested_angCoeff_split ⟨d, a'⟩ F hF f hf hfc hG hΘ N a ha
  rw [inner_column_real_smul, hsplit, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have hP := taylorProjection.1 (ColumnSpace' S n) j (monoPoly ι) (monoPoly_isHomogeneous ι) F ⟨d, a'⟩ r hr hF
  have hP' : angCoeff ⟨d, a'⟩ (fun x => peval (monoPoly ι) x • F x) r =
      r ^ j • ∑ e ∈ Finset.range (j + d + 1), ∑ i : Fin (2 * e + 1),
        theoremJ_coupling d a' ι e i • angCoeff ⟨e, i⟩ F r := hP
  rw [hP', inner_column_real_smul, inner_sum (𝕜 := ℂ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_sum (𝕜 := ℂ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_column_real_smul, inner_column_real_smul]
  by_cases hk : theoremJ_coupling d a' ι e i = 0
  · rw [hk]; simp
  have hde : d ≤ j + e := by
    by_contra h
    exact hk (theoremJ_coupling_eq_zero a' ι i (Or.inl (by omega)))
  have hpow := theoremJ_power_eq hr hde
  have hpow' : ((r⁻¹ ^ d : ℝ) : ℂ) * ((r ^ j : ℝ) : ℂ) =
      ((r ^ (j + e - d) : ℝ) : ℂ) * ((r⁻¹ ^ e : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow]
  push_cast at hpow' ⊢
  linear_combination ((j ! : ℂ)⁻¹ * (theoremJ_coupling d a' ι e i : ℂ) *
    inner ℂ (spectatorMul' S n (a j ι) Θ) (angCoeff ⟨e, i⟩ F r)) * hpow'

end

end ThermalCrystals.Ground
