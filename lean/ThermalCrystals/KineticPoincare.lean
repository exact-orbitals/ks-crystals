module

public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.FreeElectrons

/-! The Poincaré inequality for the kinetic energy at quasimomentum zero, in Fourier space. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal
namespace ThermalCrystals.BottomLower

/-- A constant for the Poincaré inequality at quasimomentum zero. -/
def groundPoincareConst (L : Lattice) : ℝ := frobSq L / (2 * Real.pi^2)

theorem groundPoincareConst_pos (L : Lattice) : 0 < groundPoincareConst L :=
  div_pos (frobSq_pos L) (by positivity)

/-- The kinetic energy of every nonzero frequency is at least the reciprocal of this constant. -/
theorem kinetic_gap (L : Lattice) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    1 ≤ groundPoincareConst L * L.kin 0 n := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let u := fun j => (n j:ℝ)
  let w := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit,
      Matrix.transpose_one, Matrix.one_mulVec]
  have he : u i = ∑ j, L.A j i * w j := by
    conv_lhs => rw [hu]
    simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j i) w
  rw [← he] at hsq
  have hrow : (∑ j, (L.A j i)^2) ≤ frobSq L :=
    Finset.single_le_sum (f := fun i => ∑ j, (L.A j i)^2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h1 : 1 ≤ (u i)^2 := by
    apply (one_le_sq_iff_one_le_abs _).mpr
    change 1 ≤ |(n i : ℝ)|
    exact_mod_cast Int.one_le_abs hi
  have hkin : L.kin 0 n = 2*Real.pi^2*(∑ j, (w j)^2) := by
    have hvec : (fun j => (n j:ℝ)+(0 : Fin 3 → ℝ) j) = u := by ext; simp [u]
    unfold Lattice.kin Lattice.momentum
    rw [hvec]
    have hm (j : Fin 3) : (((2*Real.pi) • w) j)^2 = 4*Real.pi^2*(w j)^2 := by
      simp only [Pi.smul_apply,smul_eq_mul]; ring
    change (1/2:ℝ)*(∑ j, (((2*Real.pi) • w) j)^2) = _
    simp_rw [hm,← Finset.mul_sum]
    ring
  rw [hkin]
  calc
    1 ≤ frobSq L * ∑ j, (w j)^2 :=
      (h1.trans hsq).trans (mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by unfold groundPoincareConst; field_simp

end ThermalCrystals.BottomLower
