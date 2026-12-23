module

public import ThermalCrystals.Ground.NormingTestCutoff
public import ThermalCrystals.Ground.TwoHoleExteriorEnergy

/-! Products of a symmetric cutoff and a smooth multiplier are controlled by the multiplier and its
gradient where the cutoff is nonzero; the sharp two-hole symbol gives clearance from both centers.
-/

@[expose] public noncomputable section
open Set Metric
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

/-- The sharp two-hole symbol does not depend on the order of the two centres. -/
theorem twoHoleSymbol_comm (c R : Cell) (δ : ℝ) (n : ℕ) :
    twoHoleSymbol c R δ n = twoHoleSymbol R c δ n := by
  have hs : twoHoleSupport c R δ n = twoHoleSupport R c δ n := by
    ext p
    simp only [twoHoleSupport, mem_ofPred_eq]
    exact forall_congr' fun _ => and_comm
  simp only [twoHoleSymbol, hs]

/-- On the sharp symbol at reduced scale `a / l`, every spectator keeps torus distance `b` from
both physical centres once `‖toCoordCLM Λ‖ b < 2 a`. -/
theorem twoHoleSymbol_torusDist {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l) {c R : Phys} {a b : ℝ}
    (fit : ‖toCoordCLM Λ‖ * b < 2 * a) {n : ℕ} {p : TwoColumnIndex n}
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l:ℝ)) n p = 1) (i : Fin n) :
    TorusDistGe (Λ.supercell l hl) b ((p.2.2.2 i).1 - greenProjection (Λ.supercell l hl) c) ∧
      TorusDistGe (Λ.supercell l hl) b ((p.2.2.2 i).1 - greenProjection (Λ.supercell l hl) R) := by
  have mem : p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l:ℝ)) n := by
    by_contra h
    simp [twoHoleSymbol, h] at one
  have fit' : ‖toCoordCLM Λ‖ * (0 + b) < 2 * a := by rwa [zero_add]
  have exc := twoHoleSupport_excludes_orbitals hl (le_of_eq (dist_self c))
    (le_of_eq (dist_self R)) fit' fit' mem i
  exact ⟨torusDist_of_notMem_orbital (p := p.2.2.2 i) exc.1,
    torusDist_of_notMem_orbital (p := p.2.2.2 i) exc.2⟩

/-- A cutoff times a bounded multiplier. For a cutoff `χ` with values in `[0, 1]` and gradient bound
`B`, and a symbol `h` with `|h| ≤ 1` and squared gradient at most `L` wherever `χ ≠ 0`, the product
is a cutoff: `|χ h| ≤ 1`, it is symmetric when both factors are, and its squared gradient is at most
`2 (B + L)` everywhere. -/
theorem cutoff_multiplier_bound {S : Lattice} {n : ℕ} {χ h : Rep n} (Gχ : FirstDerivatives S χ)
    (Dh : FirstDerivatives S h) (range : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (cost : ∀ q, ∑ i, ∑ j, (Gχ.d i j q) ^ 2 ≤ B)
    (active : ∀ q, χ q ≠ 0 → |h q| ≤ 1 ∧ ∑ i, ∑ j, (Dh.d i j q) ^ 2 ≤ L) :
    (∀ q, |(χ * h) q| ≤ 1) ∧
      ∀ q, ∑ i, ∑ j, ((normingProductFirst Gχ Dh).d i j q) ^ 2 ≤ 2 * (B + L) := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · change |χ q * h q| ≤ 1
    by_cases z : χ q = 0
    · simp [z]
    rw [abs_mul, abs_of_nonneg (range q).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (range q).2).trans (active q z).1
  · have hb := normingProductFirst_bound Gχ Dh range hL hB cost
      (fun q z => active q z) (A := 1) q
    simpa only [one_pow, one_mul] using hb

end ThermalCrystals.Ground
