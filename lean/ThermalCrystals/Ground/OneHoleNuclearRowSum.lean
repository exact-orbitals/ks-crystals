import ThermalCrystals.Ground.OneHoleNuclearSix

/-! # An ensemble sum preserves a uniform bound on the donor average -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground

def oneHoleNuclear_rows (F : ℕ → Fin 2 → ℝ≥0∞) : ℝ≥0∞ := ∑' r, ∑ σ, F r σ

theorem oneHoleNuclear_rows_mono {F G : ℕ → Fin 2 → ℝ≥0∞} (h : ∀ r σ, F r σ ≤ G r σ) :
    oneHoleNuclear_rows F ≤ oneHoleNuclear_rows G :=
  ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun σ _ => h r σ

theorem oneHoleNuclear_rows_add (F G : ℕ → Fin 2 → ℝ≥0∞) :
    oneHoleNuclear_rows (fun r σ => F r σ + G r σ) =
      oneHoleNuclear_rows F + oneHoleNuclear_rows G := by
  simp only [oneHoleNuclear_rows,Finset.sum_add_distrib,ENNReal.tsum_add]

theorem oneHoleNuclear_rows_mul (C : ℝ≥0∞) (F : ℕ → Fin 2 → ℝ≥0∞) :
    oneHoleNuclear_rows (fun r σ => C * F r σ) = C * oneHoleNuclear_rows F := by
  simp only [oneHoleNuclear_rows,← Finset.mul_sum,ENNReal.tsum_mul_left]

theorem oneHoleNuclear_rows_mean {J : ℕ} (hJ : 0 < J)
    (F : Fin J → ℕ → Fin 2 → ℝ≥0∞) {B : ℝ≥0∞}
    (h : ∀ t, oneHoleNuclear_rows (F t) ≤ B) :
    oneHoleNuclear_rows (fun r σ => oneHoleNuclear_mean fun t => F t r σ) ≤ B := by
  unfold oneHoleNuclear_mean
  rw [oneHoleNuclear_rows_mul]
  have eq : oneHoleNuclear_rows (fun r σ => ∑ t, F t r σ) =
      ∑ t, oneHoleNuclear_rows (F t) := by
    unfold oneHoleNuclear_rows
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact tsum_congr fun r => Finset.sum_comm
  rw [eq]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun t _ => h t)).trans_eq ?_
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (inv_pos.mpr hj).le,
    inv_mul_cancel₀ hj.ne',ENNReal.ofReal_one,one_mul]

end ThermalCrystals.Ground
