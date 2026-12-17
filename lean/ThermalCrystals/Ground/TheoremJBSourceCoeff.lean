import ThermalCrystals.Ground.TheoremJBSourceExpand
import ThermalCrystals.Ground.TheoremJBSourceTaylor

/-!
# Theorem J (R-inst-B): the expansion with the coefficient symbols split

With the coefficient symbols `a_{jι} = symbolCoeff C_m γ P j ι` (`C_m γ_{jι}` plus the pair Taylor
coefficient `c_{jι} = D^j P(0)[e_ι]`), the tested Taylor terms split as

`⟨M[a_{jι}] Θ, v⟩ = C_m ⟨M[γ_{jι}] Θ, v⟩ + c_{jι} ⟨Θ, v⟩` (`j ≥ 1`; zero for `j = 0`).

* `inner_symbolCoeff`: this split.
* `tested_angCoeff_expand_coeff`: the mode expansion `tested_angCoeff_expand` with it.
* `tested_angCoeff_expand_split`: the expansion as power-zero terms (`j + e = d`) plus the terms of
  positive power plus the Taylor remainder.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground

section
variable {S : Lattice} {n : ℕ}

/-- **Split of a tested coefficient symbol.** -/
theorem inner_symbolCoeff (Cm : ℝ) (γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ)
    (P : Phys → ℝ) (j : ℕ) (ι : Fin j → Fin 3)
    (hγ : BddSymbol (fun p : ColumnIndex' n => γ j ι p.2.2.2)) (Θ v : ColumnSpace' S n) :
    inner ℂ (spectatorMul' S n (symbolCoeff Cm γ P j ι) Θ) v =
      if j = 0 then 0 else
        (Cm : ℂ) * inner ℂ (spectatorMul' S n (fun p => γ j ι p.2.2.2) Θ) v +
          (iteratedFDeriv ℝ j P 0 (unitVecs ι) : ℂ) * inner ℂ Θ v := by
  by_cases h0 : j = 0
  · have e : symbolCoeff Cm γ P j ι = fun _ => (0 : ℝ) := by
      funext p; simp [symbolCoeff, h0]
    rw [e, spectatorMul'_zero, if_pos h0]
    simp
  · have e : symbolCoeff Cm γ P j ι = (fun p : ColumnIndex' n => Cm * γ j ι p.2.2.2) +
        (fun _ => iteratedFDeriv ℝ j P 0 (unitVecs ι)) := by
      funext p; simp [symbolCoeff, h0]
    rw [e, spectatorMul'_add (hγ.const_mul Cm) (BddSymbol.const _), spectatorMul'_smul hγ Cm,
      spectatorMul'_const, if_neg h0]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal]

theorem bddSymbol_symbolCoeff (Cm : ℝ) (γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ)
    (P : Phys → ℝ) (j : ℕ) (ι : Fin j → Fin 3)
    (hγ : BddSymbol (fun p : ColumnIndex' n => γ j ι p.2.2.2)) :
    BddSymbol (symbolCoeff Cm γ P j ι) := by
  by_cases h0 : j = 0
  · have e : symbolCoeff Cm γ P j ι = fun _ => (0 : ℝ) := by
      funext p; simp [symbolCoeff, h0]
    rw [e]; exact BddSymbol.const 0
  · have e : symbolCoeff Cm γ P j ι = (fun p : ColumnIndex' n => Cm * γ j ι p.2.2.2) +
        (fun _ => iteratedFDeriv ℝ j P 0 (unitVecs ι)) := by
      funext p; simp [symbolCoeff, h0]
    rw [e]; exact (hγ.const_mul Cm).add (BddSymbol.const _)

/-- The tested coefficient of one expansion term. -/
def coeffTerm (Θ : ColumnSpace' S n) (Cm : ℝ)
    (γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ) (c : (j : ℕ) → (Fin j → Fin 3) → ℝ)
    (j : ℕ) (ι : Fin j → Fin 3) (v : ColumnSpace' S n) : ℂ :=
  if j = 0 then 0 else
    (Cm : ℂ) * inner ℂ (spectatorMul' S n (fun p => γ j ι p.2.2.2) Θ) v + (c j ι : ℂ) * inner ℂ Θ v

/-- The remainder term of the expansion. -/
def remTerm (d : ℕ) (a' : Fin (2 * d + 1)) (r : ℝ) (Θ : ColumnSpace' S n)
    (F : Phys → ColumnSpace' S n) (G : Set (ColumnIndex' n))
    (rem : Phys → ColumnIndex' n → ℝ) : ℂ :=
  ((r⁻¹ ^ d : ℝ) : ℂ) * ∫ ω, (Yk ⟨d, a'⟩ ω : ℂ) * inner ℂ Θ
    (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (F (r • (ω : Phys)))) ∂sphMeasure

/-- **Mode expansion with split coefficients.** -/
theorem tested_angCoeff_expand_coeff (d : ℕ) (a' : Fin (2 * d + 1))
    {r : ℝ} (hr : 0 < r) (F : Phys → ColumnSpace' S n)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure)
    (f : Phys → ColumnIndex' n → ℝ) (hf : ∀ ω : sphere (0 : Phys) 1, BddSymbol (f (r • (ω : Phys))))
    (hfc : Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (f (r • (ω : Phys))))
    {G : Set (ColumnIndex' n)} (hG : MeasurableSet G) {Θ : ColumnSpace' S n}
    (hΘ : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ G)
    (N : ℕ) (Cm : ℝ) (γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ) (P : Phys → ℝ)
    (hγ : ∀ j ι, BddSymbol (fun p : ColumnIndex' n => γ j ι p.2.2.2)) :
    inner ℂ Θ ((r⁻¹ ^ d) • angCoeff ⟨d, a'⟩ (fun x => spectatorMul' S n (f x) (F x)) r) =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j + d + 1),
        ∑ i : Fin (2 * e + 1),
          (((j ! : ℝ)⁻¹ * theoremJ_coupling d a' ι e i * r ^ (j + e - d) : ℝ) : ℂ) *
            coeffTerm Θ Cm γ (fun j ι => iteratedFDeriv ℝ j P 0 (unitVecs ι)) j ι
              ((r⁻¹ ^ e) • angCoeff ⟨e, i⟩ F r)) +
      remTerm d a' r Θ F G (fun x p => f x p -
        ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
          ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * symbolCoeff Cm γ P j ι p) := by
  rw [tested_angCoeff_expand d a' hr F hF f hf hfc hG hΘ N (symbolCoeff Cm γ P)
    (fun j ι => bddSymbol_symbolCoeff Cm γ P j ι (hγ j ι))]
  unfold remTerm coeffTerm
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  rw [inner_symbolCoeff Cm γ P j ι (hγ j ι)]

/-- **The expansion as power-zero terms, positive-power terms and the remainder.** -/
theorem tested_angCoeff_expand_split (d : ℕ) (a' : Fin (2 * d + 1)) (r : ℝ)
    (N : ℕ) (Φ : (j : ℕ) → (Fin j → Fin 3) → (e : ℕ) → Fin (2 * e + 1) → ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j + d + 1),
        ∑ i : Fin (2 * e + 1),
          (((j ! : ℝ)⁻¹ * theoremJ_coupling d a' ι e i * r ^ (j + e - d) : ℝ) : ℂ) * Φ j ι e i) =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j + d + 1),
        ∑ i : Fin (2 * e + 1),
          if j + e = d then (((j ! : ℝ)⁻¹ * theoremJ_coupling d a' ι e i : ℝ) : ℂ) * Φ j ι e i
          else 0) +
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j + d + 1),
        ∑ i : Fin (2 * e + 1),
          if j + e = d then 0
          else (((j ! : ℝ)⁻¹ * theoremJ_coupling d a' ι e i * r ^ (j + e - d) : ℝ) : ℂ) *
            Φ j ι e i) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j + e = d
  · rw [if_pos h, if_pos h, add_zero, show j + e - d = 0 by omega, pow_zero, mul_one]
  · rw [if_neg h, if_neg h, zero_add]

end

end ThermalCrystals.Ground
