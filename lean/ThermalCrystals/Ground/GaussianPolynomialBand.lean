module

public import ThermalCrystals.Ground.GaussianDegreeSpaces
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Abel
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# The Gaussian form on a band of degrees

The top orthogonal layer is an eigenspace of the generator; the rest of the band follows by
induction on the degree.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

local notation "P" => gaussianPolynomialLinear
local notation "G" => gaussianPolynomialGenerator
local notation "U" => gaussianDegreeSpace

private theorem degree_mem_le {q : Poly3} {m n : ℕ} (h : m ≤ n)
    (hq : q ∈ restrictTotalDegree (Fin 3) ℝ m) :
    q ∈ restrictTotalDegree (Fin 3) ℝ n :=
  (mem_restrictTotalDegree _ _ q).2 (((mem_restrictTotalDegree _ _ q).1 hq).trans h)

private theorem gaussianPolynomialQuadratic_zero_of_low {q : Poly3} {p n : ℕ}
    (hn : n ≤ p) (hq : q ∈ restrictTotalDegree (Fin 3) ℝ n)
    (ho : P q ∈ (U p)ᗮ) :
    ((p : ℝ) + 1) * ‖P q‖ ^ 2 ≤ ⟪P q, P (G q)⟫_ℝ := by
  have hmem : P q ∈ U p := Submodule.mem_map.mpr ⟨q, degree_mem_le hn hq, rfl⟩
  have hz : P q = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal (U p) (P q)).1 ho _ hmem)
  simp [hz]

/-- A polynomial orthogonal to all degrees at most `p` has Gaussian Dirichlet form at least `p + 1`
times its squared norm. -/
theorem gaussianPolynomial_degreeBand_quadratic
    (hEig : ∀ (m : ℕ) (q : Poly3), q ∈ restrictTotalDegree (Fin 3) ℝ (m + 1) →
      P q ∈ (U m)ᗮ → P (G q) = ((m + 1 : ℕ) : ℝ) • P q)
    (p n : ℕ) (q : Poly3) (hq : q ∈ restrictTotalDegree (Fin 3) ℝ n)
    (ho : P q ∈ (U p)ᗮ) :
    ((p : ℝ) + 1) * ‖P q‖ ^ 2 ≤ ⟪P q, P (G q)⟫_ℝ := by
  induction n generalizing q with
  | zero => exact gaussianPolynomialQuadratic_zero_of_low (Nat.zero_le p) hq ho
  | succ n ih =>
    by_cases hpn : p ≤ n
    · have hproj : (U n).starProjection (P q) ∈ U n :=
        (U n).starProjection_apply_mem (P q)
      obtain ⟨a, ha, hPa⟩ := Submodule.mem_map.mp hproj
      let b : Poly3 := q - a
      have hb : b ∈ restrictTotalDegree (Fin 3) ℝ (n + 1) :=
        (restrictTotalDegree (Fin 3) ℝ (n + 1)).sub_mem hq
          (degree_mem_le (Nat.le_succ n) ha)
      have horthB : P b ∈ (U n)ᗮ := by
        rw [show P b = P q - (U n).starProjection (P q) by
          dsimp only [b]; rw [map_sub, hPa]]
        exact Submodule.sub_starProjection_mem_orthogonal _
      have hdecomp : q = a + b := by dsimp only [b]; abel
      have hmass_decomp : P q = P a + P b := congrArg P hdecomp |>.trans (map_add P a b)
      have hgen_decomp : P (G q) = P (G a) + P (G b) := by
        calc
          _ = P (G (a + b)) := congrArg (fun k => P (G k)) hdecomp
          _ = _ := by rw [map_add, map_add]
      have horthA : P a ∈ (U p)ᗮ := by
        apply (Submodule.mem_orthogonal (U p) (P a)).2
        intro w hw
        have hlo := (Submodule.mem_orthogonal (U p) (P q)).1 ho w hw
        have hhi := (Submodule.mem_orthogonal (U n) (P b)).1 horthB w
          (gaussianDegreeSpace_mono hpn hw)
        rw [hmass_decomp, inner_add_right, hhi, add_zero] at hlo
        exact hlo
      have hPa_mem : P a ∈ U n := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
      have hinner_ab : ⟪P a, P b⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (U n) (P b)).1 horthB _ hPa_mem
      have hEigB := hEig n b hb horthB
      have hGaB : ⟪P b, P (G a)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' (U n) (P b)).1 horthB _
          (gaussianDegreeSpace_generator_mem ha)
      have hAGb : ⟪P a, P (G b)⟫_ℝ = 0 := by
        rw [hEigB, real_inner_smul_right, hinner_ab, mul_zero]
      have hmass : ‖P q‖ ^ 2 = ‖P a‖ ^ 2 + ‖P b‖ ^ 2 := by
        rw [hmass_decomp, norm_add_sq_real, hinner_ab, mul_zero, add_zero]
      have hform : ⟪P q, P (G q)⟫_ℝ =
          ⟪P a, P (G a)⟫_ℝ + ((n + 1 : ℕ) : ℝ) * ‖P b‖ ^ 2 := by
        rw [hmass_decomp, hgen_decomp]
        simp only [inner_add_left, inner_add_right, hGaB, hAGb, add_zero, zero_add]
        rw [hEigB, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hle : (p : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hpn
      rw [hmass, hform, mul_add]
      exact add_le_add (ih a ha horthA) (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    · exact gaussianPolynomialQuadratic_zero_of_low (by omega) hq ho

end ThermalCrystals.Ground
