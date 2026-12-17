import ThermalCrystals.SupercellGeometry

/-!
# Physical charts for the Bloch quotient equation

The physical chart and the periodic lift use the project's lattice, Haar cell and wave
vector. On the scale below, the zeroth order coefficient of the rescaled equation is
bounded uniformly in the energy. These are geometric and scaling steps only. No elliptic estimate is assumed in this module.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientRegularity

def chartRadius (L : Lattice) : ℝ := (8 * (1 + invCoordLip L))⁻¹

theorem chartRadius_bounds (L : Lattice) :
    0 < chartRadius L ∧ chartRadius L ≤ 1/8 ∧ invCoordLip L * (2 * chartRadius L) ≤ 1/4 := by
  have h := invCoordLip_nonneg L
  have hd : 0 < 8 * (1 + invCoordLip L) := by positivity
  unfold chartRadius
  refine ⟨inv_pos.mpr hd, ?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff₀ hd (by norm_num)]
    linarith
  · field_simp
    linarith

/-- The radius of a physical interior ball for signed energy difference d. -/
def energyRadius (L : Lattice) (d : ℝ) : ℝ := chartRadius L / √(1 + |d|)

theorem energyRadius_bounds (L : Lattice) (d : ℝ) :
    0 < energyRadius L d ∧ energyRadius L d ≤ chartRadius L ∧
      (energyRadius L d)^2 * (1 + |d|) = (chartRadius L)^2 := by
  have h := (chartRadius_bounds L).1
  have h1 : 1 ≤ √(1 + |d|) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 1 + |d| by linarith [abs_nonneg d])
  have hs : 0 < √(1 + |d|) := by linarith
  unfold energyRadius
  refine ⟨div_pos h hs, div_le_self h.le h1, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- The doubled physical ball lies strictly inside one fundamental chart with
real origin chosen at the physical centre minus half a reduced unit. -/
theorem double_ball_subset_chart (L : Lattice) (c : Phys) {r : ℝ} (hr : r ≤ chartRadius L)
    {z : Phys} (hz : z ∈ ball c (2*r)) (i : Fin 3) :
    toCoord L z i ∈ Ioo (toCoord L c i - 1/2) (toCoord L c i - 1/2 + 1) := by
  have hh := (abs_toCoord_sub_le L z c i).trans (mul_le_mul_of_nonneg_left
    ((mem_ball.mp hz).le.trans (show 2*r ≤ 2*chartRadius L by linarith)) (invCoordLip_nonneg L))
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hh.trans (chartRadius_bounds L).2.2)
  constructor <;> linarith

/-- Phase angle in the project's reduced momentum convention. -/
def phaseAngle (L : Lattice) (κ : Fin 3 → ℝ) (x : Phys) : ℝ :=
  2 * Real.pi * ∑ i, κ i * toCoord L x i

theorem phaseAngle_eq_momentum (L : Lattice) (κ : Fin 3 → ℝ) (x : Phys) :
    phaseAngle L κ x = ∑ i, L.momentum κ 0 i * x i := by
  simp [phaseAngle, Lattice.momentum, toCoord, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem phaseAngle_lipschitz (L : Lattice) {κ : Fin 3 → ℝ} (hk : κ ∈ BZ) (x y : Phys) :
    |phaseAngle L κ x - phaseAngle L κ y| ≤ 6 * Real.pi * invCoordLip L * dist x y := by
  have hs (i : Fin 3) : |κ i * (toCoord L x i - toCoord L y i)| ≤ invCoordLip L * dist x y := by
    rw [abs_mul, abs_of_nonneg (hk i (mem_univ i)).1]
    exact (mul_le_mul_of_nonneg_right (hk i (mem_univ i)).2.le (abs_nonneg _)).trans
      (by simpa using abs_toCoord_sub_le L x y i)
  unfold phaseAngle
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp_rw [← mul_sub]
  calc
    _ ≤ 2 * Real.pi * ∑ i : Fin 3, |κ i * (toCoord L x i - toCoord L y i)| := by
      gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * Real.pi * ∑ _i : Fin 3, (invCoordLip L * dist x y) := by gcongr with i; exact hs i
    _ = _ := by simp; ring

theorem phase_lipschitz (L : Lattice) {κ : Fin 3 → ℝ} (hk : κ ∈ BZ) (x y : Phys) :
    ‖Complex.exp (Complex.I * (phaseAngle L κ x : ℂ)) -
      Complex.exp (Complex.I * (phaseAngle L κ y : ℂ))‖ ≤
      6 * Real.pi * invCoordLip L * dist x y := by
  set s := phaseAngle L κ x
  set t := phaseAngle L κ y
  have he : Complex.exp (Complex.I * (s:ℂ)) - Complex.exp (Complex.I * (t:ℂ)) =
      (Complex.exp (Complex.I * ((s-t : ℝ):ℂ)) - 1) * Complex.exp (Complex.I * (t:ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, norm_mul, mul_comm Complex.I (t:ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s-t)).trans (by simpa [Real.norm_eq_abs] using phaseAngle_lipschitz L hk x y)

end ThermalCrystals.QuotientRegularity
