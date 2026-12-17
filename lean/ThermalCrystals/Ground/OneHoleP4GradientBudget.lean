import ThermalCrystals.Ground.OneHoleP4TagRelabel

/-! # Summed Cartesian loss of the occupied fourth-moment gate

The occupation prefactor is differentiated in every particle coordinate.
The two signs separately vanish off their half-line, so their square
costs can be combined without an extra multiplicity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol
open private greenProjection_surjective_aux from ThermalCrystals.Ground.GreenRepSmear

/-- The occupation and crossed-cutoff factors in the p=4 gate, summed
over the selected slot at a fixed differentiated slot and direction. -/
private theorem p4_cutoff_direction_sq {N : ℕ} (c : Fin N → ℝ)
    (hc : ∀ i, c i ^ 2 ≤ 1) (k : Fin N) (d : ℝ) :
    let A := ∑ i, c i ^ 2;
    let B := 1 + A;
    (∑ i, ((if i = k then d else 0) * Real.sqrt B +
      c i * (c k * d / Real.sqrt B))^2) ≤ 4 * B * d^2 := by
  classical
  intro A B
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 < B := by dsimp only [B]; linarith
  have hs : (Real.sqrt B)^2 = B := Real.sq_sqrt hB.le
  have hck : 0 ≤ c k ^ 2 := sq_nonneg _
  let u (i : Fin N) := (if i = k then d else 0) * Real.sqrt B
  let v (i : Fin N) := c i * (c k * d / Real.sqrt B)
  have hu : ∑ i, (u i)^2 = B * d^2 := by
    simp only [u, mul_pow, apply_ite (fun x : ℝ => x^2), zero_pow (by decide : (2:ℕ) ≠ 0),
      hs, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hv : ∑ i, (v i)^2 = (A * c k ^ 2 / B) * d^2 := by
    simp only [v, mul_pow, div_pow, ← Finset.sum_mul, hs]
    change A * (c k ^ 2 * d ^ 2 / B) = _
    ring
  have hv' : (A * c k ^ 2 / B) * d^2 ≤ d^2 := by
    have h : A * c k ^ 2 / B ≤ 1 := (div_le_one hB).mpr (by
      dsimp only [B]
      linarith [mul_le_mul_of_nonneg_left (hc k) hA])
    simpa using mul_le_mul_of_nonneg_right h (sq_nonneg d)
  have hBD : d^2 ≤ B * d^2 := le_mul_of_one_le_left (sq_nonneg _) (by dsimp only [B]; linarith)
  have hp (i : Fin N) : (u i + v i)^2 ≤ 2*(u i)^2 + 2*(v i)^2 := by
    nlinarith only [sq_nonneg (u i-v i)]
  calc
    _ ≤ ∑ i, (2*(u i)^2 + 2*(v i)^2) := Finset.sum_le_sum fun i _ => hp i
    _ = 2*(B*d^2) + 2*((A*c k^2/B)*d^2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, hv]
    _ ≤ _ := by linarith only [hv', hBD]

end ThermalCrystals.Ground
