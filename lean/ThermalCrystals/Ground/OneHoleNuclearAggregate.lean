import ThermalCrystals.Ground.OneHoleNuclearRowSum

/-! # Summing six prices without multiplying the local energy by the bank size -/

noncomputable section
open scoped ENNReal
namespace ThermalCrystals.Ground

private abbrev Row := ℕ → Fin 2 → ℝ≥0∞

private theorem mean_price {J : ℕ} (hJ : 0 < J) (f : Fin J → Row)
    {C k : ℝ≥0∞} (h : ∀ t, oneHoleNuclear_rows (f t) ≤ C * k) :
    oneHoleNuclear_rows (fun r σ => oneHoleNuclear_mean fun t => f t r σ) ≤ C * k :=
  oneHoleNuclear_rows_mean hJ f h

/-- The same cut budget bounds the Hardy integral and every cutoff
commutator. The signed estimate has already averaged its donors. -/
theorem oneHoleNuclear_aggregate {J : ℕ} (hJ : 0 < J)
    (X : Row) (d b g r v : Fin J → Row) (field hardy : Row)
    {D B G R V F H P L h k : ℝ≥0∞} (hk : 1 ≤ k)
    (hX : ∀ i s, X i s ≤ 12 *
      (oneHoleNuclear_mean (fun t => d t i s) + oneHoleNuclear_mean (fun t => b t i s) +
       oneHoleNuclear_mean (fun t => g t i s) + oneHoleNuclear_mean (fun t => r t i s) +
       L * oneHoleNuclear_mean (fun t => v t i s) + 2 * (P * (field i s + h * hardy i s))))
    (hd : ∀ t, oneHoleNuclear_rows (d t) ≤ D * k)
    (hb : ∀ t, oneHoleNuclear_rows (fun i s => hardy i s + b t i s) ≤ B)
    (hg : ∀ t, oneHoleNuclear_rows (g t) ≤ G)
    (hr : ∀ t, oneHoleNuclear_rows (r t) ≤ R * k)
    (hv : ∀ t, oneHoleNuclear_rows (v t) ≤ V * k)
    (hf : oneHoleNuclear_rows field ≤ F * k) (hh : h ≤ H * k) :
    oneHoleNuclear_rows X ≤ 12 * (D + B + G + R + L * V + 2 * (P * (F + H * B))) * k := by
  have lift (x : ℝ≥0∞) : x ≤ x*k := by simpa using mul_le_mul' (le_refl x) hk
  have bh (t) : oneHoleNuclear_rows hardy + oneHoleNuclear_rows (b t) ≤ B := by
    rw [← oneHoleNuclear_rows_add]; exact hb t
  have hc : oneHoleNuclear_rows hardy ≤ B := le_self_add.trans (bh ⟨0,hJ⟩)
  have hb' (t) : oneHoleNuclear_rows (b t) ≤ B*k :=
    (le_add_self.trans (bh t)).trans (lift B)
  have hg' (t) := (hg t).trans (lift G)
  have signed := add_le_add hf (mul_le_mul' hh hc)
  refine (oneHoleNuclear_rows_mono hX).trans ?_
  rw [oneHoleNuclear_rows_mul]
  simp only [oneHoleNuclear_rows_add,oneHoleNuclear_rows_mul]
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mean_price hJ d hd) (mean_price hJ b hb')) (mean_price hJ g hg'))
    (mean_price hJ r hr)) (mul_le_mul' le_rfl (mean_price hJ v hv)))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl signed)))).trans_eq ?_
  simp only [mul_add,add_mul]
  ac_rfl

end ThermalCrystals.Ground
