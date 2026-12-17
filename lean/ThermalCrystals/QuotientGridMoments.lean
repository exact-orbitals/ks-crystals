import ThermalCrystals.QuotientThermal
import ThermalCrystals.BottomLower.Moments

/-! Apply the scalar finite-temperature estimate of `GridStrictGround` to exactly the
shifted polynomial weights used for the quotient orbitals. -/
open MeasureTheory Set Filter
noncomputable section
namespace ThermalCrystals.QuotientThermal

private lemma shifted_poly_le {B u e : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ B) (he : -B ≤ e) (n : ℕ) :
    (1+|e-u|)^n ≤ (2+2*B)^n * (1 + (max e 0)^n) := by
  have ha : |e| ≤ max e 0+B := abs_le.mpr ⟨by linarith [le_max_right e 0], by linarith [le_max_left e 0]⟩
  have hd : 1+|e-u| ≤ 1+2*B+max e 0 := by linarith [abs_sub e u]
  have hx : 0 ≤ max e 0 := le_max_right _ _
  have hD : 0 ≤ (2+2*B)^n := by positivity
  by_cases h : max e 0 ≤ 1
  · apply (pow_le_pow_left₀ (by positivity) (by linarith : 1+|e-u| ≤ 2+2*B) n).trans
    nlinarith [mul_nonneg hD (pow_nonneg hx n)]
  · have h1 : 1 ≤ max e 0 := (lt_of_not_ge h).le
    have hle : 1+|e-u| ≤ (2+2*B)*max e 0 := by
      nlinarith [mul_nonneg hB (sub_nonneg.mpr h1)]
    apply (pow_le_pow_left₀ (by positivity) hle n).trans
    rw [mul_pow]
    nlinarith

/-- One constant controls every centered grid and all polynomially growing orbitals
from its summed occupation q-moment. Both the bottom-energy reference and the lower
spectral floor can use the same bound B. The FD chemical potential here is zero. -/
theorem shifted_moment_of_grid_occupation {β q B : ℝ} (hβ : 0 < β) (hq : q < 1) (hB : 0 ≤ B)
    (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) {u M : ℝ}, |u| ≤ B →
    (∀ j i, -B ≤ energy R j i) →
    (∀ j, Summable fun i => fd β 0 (energy R j i)^q) →
    ((G:ℝ)^3)⁻¹ * (∑ j : Fin 3 → Fin G, ∑' i, fd β 0 (energy R j i)^q) ≤ M →
    (∀ j, Summable fun i => fd β 0 (energy R j i) * (1+|energy R j i-u|)^n) ∧
      moment R (fun j i => (1+|energy R j i-u|)^n) ≤ C*M := by
  obtain ⟨C₀,hC₀,h₀⟩ := BottomLower.fd_positive_moment_bound hβ hq (r := 0) le_rfl
  obtain ⟨Cₙ,hCₙ,hₙ⟩ := BottomLower.fd_positive_moment_bound hβ hq (r := (n:ℝ)) n.cast_nonneg
  let D := (2+2*B)^n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := D*(C₀+Cₙ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro L v ρ G R u M hu hbot hqsum hM
  have hh (x : ℝ) (hx : -B ≤ x) : fd β 0 x * (1+|x-u|)^n ≤ C * fd β 0 x ^q := by
    have hm := mul_le_mul_of_nonneg_left (shifted_poly_le hB hu hx n) (fd_pos β 0 x).le
    have hp := hₙ x
    rw [Real.rpow_natCast] at hp
    have hmass := h₀ x
    rw [Real.rpow_zero,mul_one] at hmass
    have hs := mul_le_mul_of_nonneg_left (add_le_add hmass hp) hD
    change fd β 0 x * (1+|x-u|)^n ≤ D * (C₀+Cₙ) * _
    dsimp [D] at *
    linarith only [hm,hs]
  have hsum j : Summable fun i => fd β 0 (energy R j i) * (1+|energy R j i-u|)^n :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (fd_pos _ _ _).le (by positivity))
      (fun i => hh _ (hbot j i)) ((hqsum j).mul_left C)
  refine ⟨hsum, ?_⟩
  unfold moment
  calc
    _ ≤ ((G:ℝ)^3)⁻¹ * ∑ j : Fin 3 → Fin G, C * ∑' i, fd β 0 (energy R j i)^q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact ((hsum j).tsum_le_tsum (fun i => hh _ (hbot j i)) ((hqsum j).mul_left C)).trans_eq (tsum_mul_left ..)
    _ = C*(((G:ℝ)^3)⁻¹ * ∑ j : Fin 3 → Fin G, ∑' i, fd β 0 (energy R j i)^q) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ C*M := mul_le_mul_of_nonneg_left hM hC

end ThermalCrystals.QuotientThermal
