import ThermalCrystals.PassageDensity
import ThermalCrystals.FermiDirac
import ThermalCrystals.MeasurableEigen

/-! Fixed-grid bounds for the orbital tests. Their constants retain the actual
occupation and mesh weight and are used before the uniform elliptic estimates. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Quotient

/-- Each individual occupied spectral density is dominated by the entire
physical density, with the inverse cubature weight made explicit. -/
theorem grid_orbital_density_le {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ}
    {G : ℕ} (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    (j : Fin 3 → Fin G) (i : ℕ) :
    ∀ᵐ x ∂μcell, fd β μ ((R.E (gridPoint G j)).ε i) * ‖(R.E (gridPoint G j)).φ i x‖^2
      ≤ (G : ℝ)^3 * (L.vol * ρ x) := by
  filter_upwards [R.density] with x hx
  have hw : 0 < (G:ℝ)^3 := by positivity
  rw [hx, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  have h₁ := (R.summable j x).le_tsum i (fun n _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))
  exact h₁.trans (Finset.single_le_sum
    (f := fun k : Fin 3 → Fin G => fibreDensity β μ (R.E (gridPoint G k)) x)
    (fun k _ => Uniqueness.fibre_density_nonneg (R.E (gridPoint G k)) β μ x) (Finset.mem_univ j))

/-- The bounded-test quotient identity applies to an actual grid orbital.
This preliminary L∞ bound may depend on the mesh and orbital. -/
theorem grid_orbital_memLp_top {L : Lattice} {β μ M : ℝ} {v ρ : Cell → ℝ}
    {G : ℕ} (R : GridFDRep L β μ v ρ G) (hG : 0 < G) (hM : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (j : Fin 3 → Fin G) (i : ℕ) :
    MemLp ((R.E (gridPoint G j)).φ i) ∞ μcell := by
  let E := R.E (gridPoint G j)
  let n := fd β μ (E.ε i)
  have hn : 0 < n := fd_pos _ _ _
  apply memLp_top_of_bound (E.memL2 i).aestronglyMeasurable
    (Real.sqrt ((G:ℝ)^3 * (L.vol * M) / n))
  filter_upwards [grid_orbital_density_le R hG j i, hM] with x hx hm
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hn).2
  rw [mul_comm]
  exact hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (vol_pos L).le)
    (by positivity))

end ThermalCrystals.Quotient
