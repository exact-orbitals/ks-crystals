module

public import ThermalCrystals.H1Basics
public import ThermalCrystals.FreeElectrons

/-! The Bloch form is Lipschitz continuous in the quasi-momentum. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.SpectralLimit

/-- The sum of the absolute values of the `j`-th column of the reciprocal basis. -/
def axisScale (L : Lattice) (j : Fin 3) : ℝ :=
  (2 * Real.pi) * ∑ i, |L.A⁻¹ i j|

private lemma axisScale_nonneg (L : Lattice) (j : Fin 3) : 0 ≤ axisScale L j := by
  unfold axisScale
  positivity

private lemma momentum_eq (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    L.momentum κ n j = 2 * Real.pi * ∑ i, L.A⁻¹ i j * ((n i : ℝ) + κ i) := rfl

private lemma momentum_sub_le (L : Lattice) (κ η : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    |L.momentum κ n j - L.momentum η n j| ≤ axisScale L j * ‖κ-η‖ := by
  rw [momentum_eq, momentum_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  unfold axisScale
  rw [mul_assoc (2*Real.pi), Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (κ-η) i) (abs_nonneg _)

private lemma momentum_le (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    |L.momentum κ n j| ≤ axisScale L j * (2*(1+∑ i, (n i : ℝ)^2)) := by
  rw [momentum_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  unfold axisScale
  rw [mul_assoc (2*Real.pi), Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi := hκ i (Set.mem_univ i)
  have hsum := Finset.single_le_sum (f := fun l => (n l : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    |(n i : ℝ) + κ i| ≤ |(n i : ℝ)| + |κ i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hi.1]
      nlinarith [sq_abs (n i : ℝ), sq_nonneg (|(n i : ℝ)| - 1), hi.2]

/-- A Lipschitz constant for the kinetic symbol on the reduced zone, which depends only on the
lattice. -/
def kineticLipschitz (L : Lattice) : ℝ := 2*∑ j, (axisScale L j)^2

theorem kinetic_symbol_lipschitz (L : Lattice) {κ η : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hη : η ∈ BZ) (n : Fin 3 → ℤ) :
    |L.kin κ n - L.kin η n| ≤ kineticLipschitz L * ‖κ-η‖ * (1+∑ i, (n i : ℝ)^2) := by
  let w : ℝ := 1+∑ i, (n i : ℝ)^2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hterm (j : Fin 3) :
      |(L.momentum κ n j)^2 - (L.momentum η n j)^2| ≤
        4*(axisScale L j)^2*‖κ-η‖*w := by
    rw [sq_sub_sq, abs_mul]
    have hb := (abs_add_le (L.momentum κ n j) (L.momentum η n j)).trans
      (add_le_add (momentum_le L hκ n j) (momentum_le L hη n j))
    change _ ≤ axisScale L j*(2*w) + axisScale L j*(2*w) at hb
    have hd := momentum_sub_le L κ η n j
    exact (mul_le_mul hb hd (abs_nonneg _) (by positivity [axisScale_nonneg L j])).trans_eq (by ring)
  unfold Lattice.kin
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hterm j)) (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq ?_
  change _ = kineticLipschitz L * ‖κ-η‖ * w
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, kineticLipschitz]
  ring

/-- The Bloch forms at two quasi-momenta, on the same pair of functions, differ by at most a
constant of the lattice times the distance of the quasi-momenta times the H¹ norms. -/
theorem form_quasimomentum_sub_le (L : Lattice) (v : Cell → ℝ) {κ η : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hη : η ∈ BZ) {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) :
    ‖form L v κ f g - form L v η f g‖ ≤
      kineticLipschitz L * ‖κ-η‖ / 2 *
        ((∑' n : Fin 3 → ℤ, (1+∑ i, (n i : ℝ)^2)*‖coeff f n‖^2) +
         (∑' n : Fin 3 → ℤ, (1+∑ i, (n i : ℝ)^2)*‖coeff g n‖^2)) := by
  let D := kineticLipschitz L * ‖κ-η‖
  have hD : 0 ≤ D := by dsimp [D,kineticLipschitz]; positivity
  let w (n : Fin 3 → ℤ) : ℝ := 1 + ∑ i, (n i : ℝ)^2
  have hw (n : Fin 3 → ℤ) : 0 ≤ w n := by dsimp [w]; positivity
  have hδ := (summable_kinForm L κ hf hg).sub (summable_kinForm L η hf hg)
  unfold form
  rw [add_sub_add_right_eq_sub]
  unfold kinForm
  rw [← (summable_kinForm L κ hf hg).tsum_sub (summable_kinForm L η hf hg)]
  have hbound := ((hf.2.hasSum.add hg.2.hasSum).mul_left (D/2))
  refine (norm_tsum_le_tsum_norm hδ.norm).trans ((hδ.norm.tsum_le_tsum
    (fun n => ?_) hbound.summable).trans_eq hbound.tsum_eq)
  change ‖(L.kin κ n : ℂ) * _ - (L.kin η n : ℂ) * _‖ ≤ D/2 * _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_conj]
  have hsym := kinetic_symbol_lipschitz L hκ hη n
  change _ ≤ D*w n at hsym
  have ham := sq_nonneg (‖coeff f n‖ - ‖coeff g n‖)
  calc
    _ ≤ (D*w n) * (‖coeff f n‖*‖coeff g n‖) :=
      mul_le_mul_of_nonneg_right hsym (by positivity)
    _ ≤ (D*w n) * ((‖coeff f n‖^2+‖coeff g n‖^2)/2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hD (hw n))
    _ = _ := by change _ = D/2*(w n*‖coeff f n‖^2+w n*‖coeff g n‖^2); ring

end ThermalCrystals.SpectralLimit
