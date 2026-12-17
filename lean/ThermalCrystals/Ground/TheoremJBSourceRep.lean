import ThermalCrystals.Ground.TheoremJBSourceGreen

/-!
# Theorem J (R-inst-B): tested sources only see the symbol on the support of the test

* `tested_angCoeff_congr`: if two bounded, operator-norm continuous symbols agree on a measurable
  set `G` at every point of the sphere of radius `r`, and `Θ` vanishes off `G`, the tested angular
  coefficients `⟨Θ, [M[f] F]_k(r)⟩` agree.
* `cellPoint_ne_zero_of_toCoord`: a nonzero physical vector with reduced coordinates in `(−1, 1)`
  projects to a nonzero cell point.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

section
variable {S : Lattice} {n : ℕ}

/-- **Tested angular coefficients only see the symbol on the support of the test.** -/
theorem tested_angCoeff_congr (k : SphIdx) {r : ℝ} (F : Phys → ColumnSpace' S n)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure)
    {f₁ f₂ : Phys → ColumnIndex' n → ℝ}
    (hf₁ : ∀ ω : sphere (0 : Phys) 1, BddSymbol (f₁ (r • (ω : Phys))))
    (hf₂ : ∀ ω : sphere (0 : Phys) 1, BddSymbol (f₂ (r • (ω : Phys))))
    (hc₁ : Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (f₁ (r • (ω : Phys))))
    (hc₂ : Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (f₂ (r • (ω : Phys))))
    {G : Set (ColumnIndex' n)} (hG : MeasurableSet G) {Θ : ColumnSpace' S n}
    (hΘ : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ G)
    (heq : ∀ ω : sphere (0 : Phys) 1, ∀ p ∈ G, f₁ (r • (ω : Phys)) p = f₂ (r • (ω : Phys)) p) :
    inner ℂ Θ (angCoeff k (fun x => spectatorMul' S n (f₁ x) (F x)) r) =
      inner ℂ Θ (angCoeff k (fun x => spectatorMul' S n (f₂ x) (F x)) r) := by
  have h1 := tested_angCoeff_split k F hF f₁ hf₁ hc₁ hG hΘ 0 (fun _ _ _ => 0)
    (fun _ _ => BddSymbol.const 0)
  have h2 := tested_angCoeff_split k F hF f₂ hf₂ hc₂ hG hΘ 0 (fun _ _ _ => 0)
    (fun _ _ => BddSymbol.const 0)
  simp only at h1 h2
  rw [h1, h2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e : G.indicator (fun p => f₁ (r • (ω : Phys)) p - ∑ j ∈ Finset.range 1,
      ∑ ι : Fin j → Fin 3, ((j ! : ℝ)⁻¹ * ∏ t, (r • (ω : Phys)) (ι t)) * 0) =
      G.indicator (fun p => f₂ (r • (ω : Phys)) p - ∑ j ∈ Finset.range 1,
      ∑ ι : Fin j → Fin 3, ((j ! : ℝ)⁻¹ * ∏ t, (r • (ω : Phys)) (ι t)) * 0) := by
    funext p
    by_cases hp : p ∈ G
    · rw [indicator_of_mem hp, indicator_of_mem hp, heq ω p hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  simp only [e]

end

/-- A nonzero vector with reduced coordinates in `(−1, 1)` is not a lattice vector. -/
theorem cellPoint_ne_zero_of_toCoord (S : Lattice) {w : Phys} (hw : w ≠ 0)
    (hc : ∀ j, |toCoord S w j| < 1) : cellPoint S w ≠ 0 := by
  intro h0
  apply hw
  have hz : toCoord S w = 0 := by
    funext j
    have hj := congrFun h0 j
    change ((toCoord S w j : ℝ) : UnitAddCircle) = 0 at hj
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    have hb := hc j
    rw [← hk] at hb ⊢
    simp only [zsmul_eq_mul, mul_one] at hb ⊢
    have hk0 : k = 0 := by
      rw [abs_lt] at hb
      have h1 : (k : ℝ) < 1 := hb.2
      have h2 : (-1 : ℝ) < k := hb.1
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simp [hk0]
  have := fromCoord_toCoord S w
  rw [hz] at this
  rw [← this]
  unfold fromCoord
  simp

end ThermalCrystals.Ground
