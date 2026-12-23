module

public import ThermalCrystals.Ground.GaussianDegreeSpaces
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Abel
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# The band between two degree projections

The difference of two degree projections is a polynomial in the larger space, orthogonal to the
smaller one. Its pairing with every vector of that band is the pairing of the function.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

local notation "U" => gaussianDegreeSpace

/-- The Gaussian projection onto degrees between `p+1` and `n`. -/
def gaussianProjectionWindow (f : GaussianL2) (p n : ℕ) : GaussianL2 :=
  (U n).starProjection f - (U p).starProjection f

theorem gaussianProjectionWindow_lower_orthogonal (f : GaussianL2) {p n : ℕ} (hpn : p ≤ n) :
    gaussianProjectionWindow f p n ∈ (U p)ᗮ := by
  have hlow : f - (U p).starProjection f ∈ (U p)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have hhigh : f - (U n).starProjection f ∈ (U p)ᗮ :=
    Submodule.orthogonal_le (gaussianDegreeSpace_mono hpn)
      (Submodule.sub_starProjection_mem_orthogonal f)
  rw [gaussianProjectionWindow, show (U n).starProjection f - (U p).starProjection f =
      (f - (U p).starProjection f) - (f - (U n).starProjection f) by abel]
  exact (U p)ᗮ.sub_mem hlow hhigh

theorem gaussianProjectionWindow_represented (f : GaussianL2) {p n : ℕ} (hpn : p ≤ n) :
    ∃ q : Poly3, q ∈ restrictTotalDegree (Fin 3) ℝ n ∧
      gaussianPolynomialLinear q = gaussianProjectionWindow f p n := by
  have hn : (U n).starProjection f ∈ U n := (U n).starProjection_apply_mem f
  have hp : (U p).starProjection f ∈ U n :=
    gaussianDegreeSpace_mono hpn ((U p).starProjection_apply_mem f)
  exact Submodule.mem_map.mp ((U n).sub_mem hn hp)

theorem gaussianProjectionWindow_pair (f : GaussianL2) {p n : ℕ} {v : GaussianL2}
    (hvN : v ∈ U n) (hvP : v ∈ (U p)ᗮ) :
    ⟪f, v⟫_ℝ = ⟪gaussianProjectionWindow f p n, v⟫_ℝ := by
  have hn : ⟪f - (U n).starProjection f, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' (U n) (f - (U n).starProjection f)).1
      (Submodule.sub_starProjection_mem_orthogonal f) v hvN
  have hp : ⟪(U p).starProjection f, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (U p) v).1 hvP _ ((U p).starProjection_apply_mem f)
  have h : ⟪f - gaussianProjectionWindow f p n, v⟫_ℝ = 0 := by
    rw [show f - gaussianProjectionWindow f p n =
      (f - (U n).starProjection f) + (U p).starProjection f by
        unfold gaussianProjectionWindow; abel,
      inner_add_left, hn, hp, add_zero]
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h

/-- The spaces of polynomials of bounded degree have dense supremum in Gaussian L². -/
theorem gaussianDegreeSpace_iSup_dense :
    ⊤ ≤ (⨆ n, U n).topologicalClosure := by
  have hsub : (⋃ n, (U n : Set GaussianL2)) ⊆ ((⨆ n, U n : Submodule ℝ GaussianL2) : Set GaussianL2) := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup U n) hn
  have h := Submodule.dense_iff_topologicalClosure_eq_top.mp
    (gaussianDegreeSpace_dense_iUnion.mono hsub)
  rw [h]

end ThermalCrystals.Ground
