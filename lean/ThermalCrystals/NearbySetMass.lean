import ThermalCrystals.GridStrictGroundInterface

/-! Sampled-fibre averaging on the physical torus. All densities on the cell
are integrated with normalized Haar measure. The prescribed density is per
physical volume, so its integral enters with exactly one factor of `L.vol`. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Integrating the physical density on a measurable set commutes with the
finite mesh average for the given inverse and its own eigenbases. -/
theorem mesh_set_density {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hG : 0 < G) (hρ : Integrable ρ μcell) (S : Set Cell) :
    ((G : ℝ)^3)⁻¹ * ∑ j, ∫ x in S, fibreDensity β μ (R.E (gridPoint G j)) x ∂μcell =
      L.vol * ∫ x in S, ρ x ∂μcell := by
  rw [← integral_finsetSum _ (fun j _ => (Passage.grid_fibre_integrable R hρ hG j).integrableOn),
    ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (R.density.mono fun _ h => h.symm))

/-- A window projection loses at most twice the kinetic shift in the set
mass. Choosing the radius proportional to the square root of that mass
converts the count in three dimensions to a power of five halves. -/
theorem average_nearby_set_mass {L : Lattice} {G : ℕ} (hG : 0 < G)
    {m f c : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hf : 0 < f)
    (b : (Fin 3 → Fin G) → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hwindow : ∀ j, m ≤ 2/f * b j + 2*L.kin (gridPoint G j) 0)
    (hcount : ∀ r : ℝ, 0 < r → r ≤ 1 →
      c*r^3 ≤ ((G:ℝ)^3)⁻¹ * ((Finset.univ.filter fun j => 2*L.kin (gridPoint G j) 0 ≤ r^2).card:ℝ)) :
    c * f / 32 * m^(5/2 : ℝ) ≤ ((G:ℝ)^3)⁻¹ * ∑ j, b j := by
  classical
  have hw : 0 ≤ ((G:ℝ)^3)⁻¹ := by positivity
  by_cases hz : m = 0
  · subst m
    simpa using mul_nonneg hw (Finset.sum_nonneg fun j _ => hb j)
  let r := Real.sqrt m / 2
  have hr : 0 < r := half_pos (Real.sqrt_pos.2 (lt_of_le_of_ne hm (Ne.symm hz)))
  have hr2 : r^2 = m / 4 := by dsimp [r]; rw [div_pow, Real.sq_sqrt hm]; norm_num
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (r-1)]
  let J := Finset.univ.filter fun j => 2*L.kin (gridPoint G j) 0 ≤ r^2
  have hj (j) (h : j ∈ J) : f*m/4 ≤ b j := by
    have hp := (Finset.mem_filter.1 h).2
    rw [hr2] at hp
    have ha : m/2 ≤ 2/f * b j := by linarith [hwindow j]
    have ht := mul_le_mul_of_nonneg_left ha hf.le
    field_simp at ht
    linarith
  have h₁ : (J.card:ℝ) * (f*m/4) ≤ ∑ j, b j := calc
    _ = ∑ _j ∈ J, (f*m/4) := by simp
    _ ≤ ∑ j ∈ J, b j := Finset.sum_le_sum hj
    _ ≤ ∑ j, b j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hb j)
  have h₂ := mul_le_mul_of_nonneg_right (hcount r hr hr1) (show 0 ≤ f*m/4 by positivity)
  have hp : m^(5/2 : ℝ) = m*(Real.sqrt m)^3 := by
    rw [show (5/2:ℝ) = 1 + (1/2:ℝ)*3 by norm_num, Real.rpow_add (hm.lt_of_ne' hz),
      Real.rpow_one, Real.rpow_mul hm, ← Real.sqrt_eq_rpow]
    norm_cast
  rw [hp]
  calc
    _ = c*r^3 * (f*m/4) := by dsimp [r]; ring
    _ ≤ _ := h₂
    _ = ((G:ℝ)^3)⁻¹ * ((J.card:ℝ) * (f*m/4)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hw

end ThermalCrystals.GridMinimizer
