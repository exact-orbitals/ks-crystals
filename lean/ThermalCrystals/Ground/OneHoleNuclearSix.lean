import Mathlib

/-! # Finite physical rows before the ensemble sum

The vacancy inequality contributes two and the squared norm of six
vectors contributes six. Only the signed Coulomb row must be averaged
over the bank before it is estimated. All other rows can be priced
for a single donor, uniformly in that donor.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground

private abbrev ModePair := Fin 2 × (Fin 3 → ℤ)

def oneHoleNuclear_mean {J : ℕ} (F : Fin J → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((J : ℝ)⁻¹) * ∑ t, F t

private theorem six_norm {V : Type*} [NormedAddCommGroup V] (a b c d e f : V) :
    ‖a+b+c+d+e+f‖^2 ≤ 6 * (‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2+‖f‖^2) := by
  let v : Fin 6 → V := ![a,b,c,d,e,f]
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ v) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖))
  simpa [v,Fin.sum_univ_succ,add_assoc] using h

private theorem mean_real {J : ℕ} (f : Fin J → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ t, f t) = oneHoleNuclear_mean (fun t => ENNReal.ofReal (f t)) := by
  rw [oneHoleNuclear_mean, ENNReal.ofReal_mul (by positivity : 0 ≤ (J : ℝ)⁻¹),
    ENNReal.ofReal_sum_of_nonneg (fun t _ => hf t)]

private theorem spin_price {J : ℕ} (I : Finset (Fin 3 → ℤ)) (c : Fin J → ModePair → ℝ)
    (W : ℝ≥0∞) (hc : ∀ s : Fin 2,
      ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ t, ∑ i ∈ I, c t (s,i)) ≤ W) :
    ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ t, ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ I, c t p) ≤ 2 * W := by
  simp only [Finset.sum_product,Fin.sum_univ_two,Finset.sum_add_distrib,mul_add]
  rw [two_mul]
  exact ENNReal.ofReal_add_le.trans (add_le_add (hc 0) (hc 1))

/-- The first five entries are donor, signed cutoff, gate, source and
shift. The last vector is the signed Coulomb replacement. -/
theorem oneHoleNuclear_six {V : Type*} [NormedAddCommGroup V] {J : ℕ}
    (I : Finset (Fin 3 → ℤ)) (x : ModePair → ℝ)
    (a b c d e f : Fin J → ModePair → V) (W : ℝ≥0∞)
    (hx : ∀ p, x p ≤ 2 * ((J : ℝ)⁻¹ * ∑ t, ‖a t p+b t p+c t p+d t p+e t p+f t p‖^2))
    (hf : ∀ s : Fin 2, ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ t, ∑ i ∈ I, ‖f t (s,i)‖^2) ≤ W) :
    let U : Finset ModePair := Finset.univ ×ˢ I
    let m := fun g : Fin J → ModePair → V =>
      oneHoleNuclear_mean (fun t => ENNReal.ofReal (∑ p ∈ U, ‖g t p‖^2))
    ENNReal.ofReal (∑ p ∈ U, x p) ≤ 12 * (m a + m b + m c + m d + m e + 2 * W) := by
  intro U m
  let R (g : Fin J → ModePair → V) := (J : ℝ)⁻¹ * ∑ t, ∑ p ∈ U, ‖g t p‖^2
  have eq (g) : ENNReal.ofReal (R g) = m g :=
    mean_real (fun t => ∑ p ∈ U, ‖g t p‖^2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bound : (∑ p ∈ U, x p) ≤ 12 * (R a + R b + R c + R d + R e + R f) := by
    refine (Finset.sum_le_sum fun p _ => (hx p).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t _ => six_norm (a t p) (b t p) (c t p) (d t p) (e t p) (f t p))
        (by positivity)) (by norm_num))).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [R, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12),ENNReal.ofReal_ofNat]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_
    (spin_price I (fun t p => ‖f t p‖^2) W hf)))
  rw [← eq a, ← eq b, ← eq c, ← eq d, ← eq e]
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
      le_rfl)) le_rfl)

end ThermalCrystals.Ground
