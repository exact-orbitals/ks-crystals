module

public import ThermalCrystals.Ground.LocalFlowEnergies
public import ThermalCrystals.Ground.GroundFieldEnergy
public import ThermalCrystals.GibbsLocalKinetic

/-!
# Covers of a ball by balls of a fixed radius

A closed ball of radius `R` is covered by the closed balls of radius `2h` about the `(2⌈R/h⌉ +
1)³` points of a cubic grid of spacing `h`. The same holds for the images of the balls in the
torus, and the number of electrons in a finite union of sets is at most the sum of the numbers in
the sets.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

namespace LocalEnergy

/-- The number of grid points of the unit grid that cover a ball of radius `D ≥ 1`. -/
theorem grid_card_le {D : ℝ} (hD : 1 ≤ D) :
    (Fintype.card (Fin 3 → Fin (2 * ⌈D / 1⌉₊ + 1)) : ℝ) ≤ 125 * D ^ 3 := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ D / 1 by positivity)
  rw [div_one] at hceil
  have card : ((2 * ⌈D / 1⌉₊ + 1 : ℕ) : ℝ) ≤ 5 * D := by
    push_cast
    rw [div_one]
    linarith
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg (2 * ⌈D / 1⌉₊ + 1)) card 3
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  nlinarith

/-- The image of the ball of radius `R` in the torus is covered by the images of the balls of
radius `2h` about the grid points. -/
theorem torusBall_subset_grid (S : Lattice) (c : Phys) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    torusBall S c R ⊆ ⋃ j : Fin 3 → Fin (2 * ⌈R / h⌉₊ + 1),
      torusBall S (c + integerGrid h ⌈R / h⌉₊ j) (2 * h) := by
  unfold torusBall
  rw [← image_iUnion]
  exact image_mono (closedBall_subset_grid c R hh)

/-- The image of a ball in the torus is contained in the image of every ball that contains it. -/
theorem torusBall_mono (S : Lattice) {c c' : Phys} {R R' : ℝ}
    (h : R + dist c c' ≤ R') : torusBall S c R ⊆ torusBall S c' R' :=
  image_mono (closedBall_subset_closedBall' h)

/-- The image of a ball in the torus is the translate of the image of the ball about the origin.
-/
theorem mem_radialCoreBall_iff_sub (S : Lattice) (c : Phys) (R : ℝ) (θ : Cell) :
    θ ∈ torusBall S c R ↔ θ - toCell (toCoord S c) ∈ torusBall S 0 R := by
  have sub (u v : Phys) :
      toCell (toCoord S (u - v)) = toCell (toCoord S u) - toCell (toCoord S v) := by
    rw [show toCoord S (u - v) = toCoord S u - toCoord S v from Matrix.mulVec_sub _ _ _]
    rfl
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v - c, ?_, sub v c⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hv
  · rintro ⟨u, hu, hθ⟩
    refine ⟨u + c, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hu
    · have h := sub (u + c) c
      rw [add_sub_cancel_right] at h
      change toCell (toCoord S u) = _ at hθ
      rw [h] at hθ
      exact sub_left_injective hθ

/-- The indicator of a finite union is at most the sum of the indicators. -/
theorem indicator_iUnion_le_sum {α ι R : Type*} [Fintype ι] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] (U : ι → Set α) {b : R} (hb : 0 ≤ b) (x : α) :
    (⋃ j, U j).indicator (fun _ => b) x ≤ ∑ j, (U j).indicator (fun _ => b) x := by
  classical
  have pos (j : ι) : 0 ≤ (U j).indicator (fun _ => b) x := indicator_nonneg (fun _ _ => hb) x
  by_cases hx : x ∈ ⋃ j, U j
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [indicator_of_mem hx]
    calc
      b = (U j).indicator (fun _ => b) x := (indicator_of_mem hj fun _ => b).symm
      _ ≤ _ := Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ j)
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun j _ => pos j

/-- The expectation of a finite sum of nonnegative functions, each with expectation at most `C`,
is at most the number of terms times `C`. -/
theorem lintegral_ofReal_mul_sum_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) {a C : ℝ} (ha : 0 ≤ a) (f : ι → α → ℝ)
    (hf : ∀ j, Measurable (f j)) (h0 : ∀ j x, 0 ≤ f j x)
    (h : ∀ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (a * ∑ j, f j x) ∂μ ≤
      ENNReal.ofReal (a * ((Fintype.card ι : ℝ) * C)) := by
  calc
    (∫⁻ x, ENNReal.ofReal (a * ∑ j, f j x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal a * ∑ j, ENNReal.ofReal (f j x) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j x]
    _ = ENNReal.ofReal a * ∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hf j).ennreal_ofReal),
        lintegral_finsetSum _ fun j _ => (hf j).ennreal_ofReal]
    _ ≤ ENNReal.ofReal a * ∑ _j : ι, ENNReal.ofReal C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) bot_le
    _ = ENNReal.ofReal (a * ((Fintype.card ι : ℝ) * C)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

section Count

variable {N : ℕ}

/-- The number of electrons in a finite union of sets is at most the sum of the numbers in the
sets. -/
theorem electronCount_iUnion_le {ι : Type*} [Fintype ι] (U : ι → Set Cell)
    (x : Fin N → Cell × Fin 2) :
    electronCount (⋃ j, U j) x ≤ ∑ j, electronCount (U j) x := by
  simp only [electronCount_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => indicator_iUnion_le_sum U zero_le_one _

end Count

end LocalEnergy

end ThermalCrystals.Ground
