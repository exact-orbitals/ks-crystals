module

public import ThermalCrystals.Ground.GaussianPolynomialDensity
public import ThermalCrystals.Ground.GaussianPolynomialDegree
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# Polynomials of bounded degree in Gaussian L²
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The monomial indices of total degree at most m. -/
private def boundedMonomials (m : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {s | (s.sum fun _ n => n) ≤ m}

private theorem boundedMonomials_finite (m : ℕ) : (boundedMonomials m).Finite := by
  let e (s : boundedMonomials m) (i : Fin 3) : Fin (m + 1) :=
    ⟨s.val i, Nat.lt_succ_of_le
      ((Finsupp.single_eval_le_sum (g := id) s.val rfl (fun _ => Nat.zero_le _) i).trans
        s.property)⟩
  have hi : Function.Injective e := by
    intro s t h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let : Finite (boundedMonomials m) := Finite.of_injective e hi
  exact Set.toFinite _

/-- The finite-dimensional space of polynomials of total degree at most `m` in real Gaussian `L²`.
-/
def gaussianDegreeSpace (m : ℕ) : Submodule ℝ (Lp ℝ 2 degreeGaussianMeasure) :=
  (restrictTotalDegree (Fin 3) ℝ m).map gaussianPolynomialLinear

instance gaussianDegreeSpace_finiteDimensional (m : ℕ) :
    FiniteDimensional ℝ (gaussianDegreeSpace m) := by
  have hmon : Set.Finite ((fun s : Fin 3 →₀ ℕ => MvPolynomial.monomial s (1 : ℝ)) ''
      boundedMonomials m) := (boundedMonomials_finite m).image _
  have hfin : FiniteDimensional ℝ (restrictTotalDegree (Fin 3) ℝ m) := by
    change FiniteDimensional ℝ (restrictSupport ℝ (boundedMonomials m))
    rw [restrictSupport_eq_span]
    exact FiniteDimensional.span_of_finite ℝ hmon
  let : FiniteDimensional ℝ (restrictTotalDegree (Fin 3) ℝ m) := hfin
  unfold gaussianDegreeSpace
  infer_instance

theorem gaussianDegreeSpace_mono : Monotone gaussianDegreeSpace := by
  intro m n hmn
  apply Submodule.map_mono
  intro q hq
  exact (mem_restrictTotalDegree _ _ q).2 ((mem_restrictTotalDegree _ _ q).1 hq |>.trans hmn)

/-- The spaces of bounded degree exhaust the polynomials. -/
theorem gaussianDegreeSpace_iUnion :
    (⋃ m, (gaussianDegreeSpace m : Set (Lp ℝ 2 degreeGaussianMeasure))) =
      (LinearMap.range gaussianPolynomialLinear : Set (Lp ℝ 2 degreeGaussianMeasure)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hv
    obtain ⟨q, _, hq⟩ := Submodule.mem_map.mp hm
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    refine Set.mem_iUnion.mpr ⟨q.totalDegree, Submodule.mem_map.mpr ?_⟩
    exact ⟨q, (mem_restrictTotalDegree _ _ q).2 le_rfl, rfl⟩

/-- The increasing union of the bounded-degree spaces is dense in Gaussian L². -/
theorem gaussianDegreeSpace_dense_iUnion :
    Dense (⋃ m, (gaussianDegreeSpace m : Set (Lp ℝ 2 degreeGaussianMeasure))) := by
  rw [gaussianDegreeSpace_iUnion]
  exact gaussianPolynomialLinear_dense

theorem gaussianDegreeSpace_generator_mem {q : Poly3} {m : ℕ}
    (hq : q ∈ restrictTotalDegree (Fin 3) ℝ m) :
    gaussianPolynomialLinear (gaussianPolynomialGenerator q) ∈ gaussianDegreeSpace m :=
  Submodule.mem_map.mpr ⟨_, gaussianPolynomialGenerator_mem hq, rfl⟩

/-- The Gaussian generator differs from multiplication by m+1 on degree m+1 only by terms in the
lower degree space. -/
theorem gaussianDegreeSpace_generator_defect {q : Poly3} {m : ℕ}
    (hq : q ∈ restrictTotalDegree (Fin 3) ℝ (m + 1)) :
    gaussianPolynomialLinear (gaussianPolynomialGenerator q) -
        ((m + 1 : ℕ) : ℝ) • gaussianPolynomialLinear q ∈ gaussianDegreeSpace m := by
  rw [← gaussianPolynomialLinear.map_smul, ← gaussianPolynomialLinear.map_sub]
  exact Submodule.mem_map.mpr ⟨_, gaussianPolynomialGenerator_top_defect hq, rfl⟩

end ThermalCrystals.Ground
