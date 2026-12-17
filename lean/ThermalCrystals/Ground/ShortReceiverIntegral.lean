import ThermalCrystals.Ground.ShortMeasured

/-! Support bounds and the quadratic expansion of the tested receiver integral. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary

variable {S : Lattice} {n : ℕ} {ξ : ColumnSpace' S n}

/-- Restrict the symbol to the set where its bound holds. This does not
change the product with the test, including where the test vanishes. -/
private theorem testedSymbol_column {u : ColumnIndex' n → ℝ} {A : ℝ}
    (hu : Measurable u) (hA : 0 ≤ A)
    (bound : ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 → |u p| ≤ A) :
    ∃ w : ColumnSpace' S n, ‖w‖ ≤ A * ‖ξ‖ ∧
      ⇑w =ᵐ[columnMeasure' S n] fun p => (u p : ℂ) * ξ p := by
  let G := {p | |u p| ≤ A}
  let g := G.indicator u
  have mg : Measurable g := hu.indicator (measurableSet_le hu.abs measurable_const)
  have bg (p : ColumnIndex' n) : |g p| ≤ A := by
    by_cases hp : p ∈ G
    · rw [show g p = u p from indicator_of_mem hp u]
      exact hp
    · rw [show g p = 0 from indicator_of_notMem hp u,abs_zero]
      exact hA
  refine ⟨spectatorMul' S n g ξ,
    (spectatorMul' S n g).le_of_opNorm_le (norm_spectatorMul'_le mg hA bg) ξ,?_⟩
  filter_upwards [spectatorMul'_coe mg bg ξ,bound] with p hp h
  rw [hp]
  by_cases nz : ξ p = 0
  · rw [nz,mul_zero,mul_zero]
  · rw [show g p = u p from indicator_of_mem (show p ∈ G from h nz) u]

private theorem testedSymbol_inner {w : ColumnSpace' S n} (v : ColumnSpace' S n)
    {u : ColumnIndex' n → ℝ} (hw : ⇑w =ᵐ[columnMeasure' S n] fun p => (u p : ℂ) * ξ p) :
    (fun p => inner ℂ (w p) (v p)) =ᵐ[columnMeasure' S n]
      fun p => (u p : ℂ) * (star (ξ p) * v p) := by
  filter_upwards [hw] with p hp
  rw [hp,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  change v p * ((u p : ℂ) * star (ξ p)) = _
  ring

theorem testedSymbol_integrable (v : ColumnSpace' S n) {u : ColumnIndex' n → ℝ} {A : ℝ}
    (hu : Measurable u) (hA : 0 ≤ A)
    (bound : ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 → |u p| ≤ A) :
    Integrable (fun p => (u p : ℂ) * (star (ξ p) * v p)) (columnMeasure' S n) := by
  obtain ⟨w,_,hw⟩ := testedSymbol_column hu hA bound
  exact (L2.integrable_inner (𝕜 := ℂ) w v).congr (testedSymbol_inner v hw)

theorem norm_testedSymbol_le (v : ColumnSpace' S n) {u : ColumnIndex' n → ℝ} {A : ℝ}
    (hu : Measurable u) (hA : 0 ≤ A)
    (bound : ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 → |u p| ≤ A) :
    ‖testedSymbol ξ v u‖ ≤ A * ‖ξ‖ * ‖v‖ := by
  obtain ⟨w,cap,hw⟩ := testedSymbol_column hu hA bound
  have eq : inner ℂ w v = testedSymbol ξ v u := by
    rw [L2.inner_def]
    exact integral_congr_ae (testedSymbol_inner v hw)
  rw [← eq]
  exact (norm_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))

/-- The quadratic coefficient includes the Taylor factor. The last term
is the exact scalar remainder tested on the same column. -/
theorem testedSymbol_quadratic {v : ColumnSpace' S n} {u : ColumnIndex' n → ℝ}
    {g : Fin 3 → ColumnIndex' n → ℝ} {H : Fin 3 → Fin 3 → ColumnIndex' n → ℝ}
    (y : Phys)
    (hu : Integrable (fun p => (u p : ℂ) * (star (ξ p) * v p)) (columnMeasure' S n))
    (hg : ∀ i, Integrable (fun p => (g i p : ℂ) * (star (ξ p) * v p)) (columnMeasure' S n))
    (hH : ∀ i k, Integrable (fun p => (H i k p : ℂ) * (star (ξ p) * v p)) (columnMeasure' S n)) :
    testedSymbol ξ v u =
      (∑ i, (y i : ℂ) * testedSymbol ξ v (g i)) +
      (∑ i, ∑ k, (y i : ℂ) * (y k : ℂ) * testedSymbol ξ v (H i k)) +
      testedSymbol ξ v (fun p => u p -
        ((∑ i, y i * g i p) + ∑ i, ∑ k, y i * y k * H i k p)) := by
  let μ := columnMeasure' S n
  let F := fun (a : ColumnIndex' n → ℝ) p => (a p : ℂ) * (star (ξ p) * v p)
  let P := fun i p => (y i : ℂ) * F (g i) p
  let Q := fun i k p => (y i : ℂ) * (y k : ℂ) * F (H i k) p
  have ip (i) : Integrable (P i) μ := (hg i).const_mul (y i : ℂ)
  have iq (i k) : Integrable (Q i k) μ := (hH i k).const_mul ((y i : ℂ) * (y k : ℂ))
  have row (i) : Integrable (fun p => ∑ k, Q i k p) μ :=
    integrable_finsetSum _ fun k _ => iq i k
  have lin : Integrable (fun p => ∑ i, P i p) μ := integrable_finsetSum _ fun i _ => ip i
  have quad : Integrable (fun p => ∑ i, ∑ k, Q i k p) μ :=
    integrable_finsetSum _ fun i _ => row i
  have first : (∫ p, ∑ i, P i p ∂μ) = ∑ i, (y i : ℂ) * testedSymbol ξ v (g i) := by
    rw [integral_finsetSum _ fun i _ => ip i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul (y i : ℂ) (F (g i))
  have second : (∫ p, ∑ i, ∑ k, Q i k p ∂μ) =
      ∑ i, ∑ k, (y i : ℂ) * (y k : ℂ) * testedSymbol ξ v (H i k) := by
    rw [integral_finsetSum _ fun i _ => row i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => iq i k]
    exact Finset.sum_congr rfl fun k _ =>
      integral_const_mul ((y i : ℂ) * (y k : ℂ)) (F (H i k))
  have rem : testedSymbol ξ v (fun p => u p -
      ((∑ i, y i * g i p) + ∑ i, ∑ k, y i * y k * H i k p)) =
      ∫ p, F u p - ((∑ i, P i p) + ∑ i, ∑ k, Q i k p) ∂μ := by
    apply integral_congr_ae
    filter_upwards with p
    simp only [F,P,Q,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
      sub_mul,add_mul,Finset.sum_mul,mul_assoc]
  have iu : Integrable (F u) μ := hu
  change (∫ p, F u p ∂μ) = _
  have both : Integrable (fun p => (∑ i, P i p) + ∑ i, ∑ k, Q i k p) μ := lin.add quad
  rw [rem,integral_sub iu both,integral_add lin quad,first,second]
  abel

end ThermalCrystals.Ground
