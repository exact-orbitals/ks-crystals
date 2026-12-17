import ThermalCrystals.PassageDensity

/-! Thermal summation for representatives of the quotients of the actual grid orbitals.
FD includes both spin states. The cell Haar measure is a probability measure and
L.vol converts the prescribed physical density to occupation per cell. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace ThermalCrystals.QuotientThermal

variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

/-- Energy at the indicated node and orbital in the specified grid witness. -/
def energy (R : GridFDRep L β μ v ρ G) (j : J) (i : ℕ) : ℝ := (R.E (gridPoint G j)).ε i

/-- A spin-summed occupation-weighted moment, including the exact mesh weight. -/
def moment (R : GridFDRep L β μ v ρ G) (f : J → ℕ → ℝ) : ℝ :=
  ((G : ℝ)^3)⁻¹ * ∑ j : J, ∑' i, fd β μ (energy R j i) * f j i

/-- The true occupation sum of the chosen quotient representatives. -/
def quotientDensity (R : GridFDRep L β μ v ρ G) (χ : J → ℕ → Cell → ℂ) (x : Cell) : ℝ :=
  moment R (fun j i => ‖χ j i x‖^2)

/-- The zeroth moment is the number of particles per physical cell, not the
Haar integral of the physical density alone. -/
theorem moment_one (R : GridFDRep L β μ v ρ G) (hG : 0 < G) (hρ : Integrable ρ μcell) :
    moment R (fun _ _ => 1) = L.vol * ∫ x, ρ x ∂μcell := by
  have h := Passage.grid_setMass R hρ hG Set.univ
  simp only [setIntegral_univ] at h
  unfold moment
  simp only [mul_one]
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (Uniqueness.fibre_density_hasSum_mass (R.E (gridPoint G j)) β μ
    (R.summable j) (Passage.grid_fibre_integrable R hρ hG j)).tsum_eq

/-- Any a.e. choice of representatives of φ/g recovers the original density
with its physical volume factor. This only uses the exact grid density equation. -/
theorem quotientDensity_identity (R : GridFDRep L β μ v ρ G) (g : Cell → ℝ)
    (χ : J → ℕ → Cell → ℂ)
    (hχ : ∀ j i, (R.E (gridPoint G j)).φ i =ᵐ[μcell] fun x => (g x : ℂ) * χ j i x) :
    ∀ᵐ x ∂μcell, (g x)^2 * quotientDensity R χ x = L.vol * ρ x := by
  filter_upwards [R.density, ae_all_iff.mpr (fun j => ae_all_iff.mpr (hχ j))] with x hx hφ
  rw [hx]
  unfold quotientDensity moment
  calc
    _ = ((G : ℝ)^3)⁻¹ * ∑ j : J, (g x)^2 * ∑' i, fd β μ (energy R j i) * ‖χ j i x‖^2 := by
      rw [← Finset.mul_sum]; ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      change _ = fd β μ (energy R j i) * ‖(R.E (gridPoint G j)).φ i x‖ ^ 2
      rw [hφ j i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring

theorem quotientDensity_eq_div (R : GridFDRep L β μ v ρ G) (g : Cell → ℝ)
    (χ : J → ℕ → Cell → ℂ) (hg : ∀ᵐ x ∂μcell, 0 < g x)
    (hχ : ∀ j i, (R.E (gridPoint G j)).φ i =ᵐ[μcell] fun x => (g x : ℂ) * χ j i x) :
    quotientDensity R χ =ᵐ[μcell] fun x => L.vol * ρ x / (g x)^2 := by
  filter_upwards [quotientDensity_identity R g χ hχ, hg] with x hx hpos
  exact (eq_div_iff (pow_ne_zero _ hpos.ne')).mpr (by linarith only [hx])

private theorem abs_sq_diff_le (z w : ℂ) {H D : ℝ} (hz : ‖z‖ ≤ H) (hw : ‖w‖ ≤ H)
    (hd : ‖z-w‖ ≤ D) : |‖z‖^2-‖w‖^2| ≤ (2*H)*D := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le z w).trans hd) (abs_nonneg _)
    (by linarith [norm_nonneg z])

/-- Squaring, summing in the given spectral enumeration and averaging over the mesh
preserve a Hölder bound. Only the occupation-weighted second moment of the
individual size factors is needed. No pointwise identity between raw and regular
representatives is required. -/
theorem quotientDensity_holder (R : GridFDRep L β μ v ρ G) (χ : J → ℕ → Cell → ℂ)
    (P : J → ℕ → ℝ) {A α : ℝ}
    (hm : ∀ j, Summable fun i => fd β μ (energy R j i) * (P j i)^2)
    (hsup : ∀ j i x, ‖χ j i x‖ ≤ A*P j i)
    (hhold : ∀ j i x y, ‖χ j i x - χ j i y‖ ≤ A*P j i * dist x y ^ α) :
    (∀ x, quotientDensity R χ x ≤ A^2 * moment R (fun j i => (P j i)^2)) ∧
    ∀ x y, |quotientDensity R χ x - quotientDensity R χ y| ≤
      (2*A^2 * moment R (fun j i => (P j i)^2)) * dist x y ^ α := by
  let w (j : J) (i : ℕ) := fd β μ (energy R j i)
  have hw j i : 0 ≤ w j i := (fd_pos _ _ _).le
  let z (j : J) (x : Cell) (i : ℕ) := w j i * ‖χ j i x‖^2
  have hz j x i : z j x i ≤ A^2 * (w j i * (P j i)^2) := by
    calc
      _ ≤ w j i * (A*P j i)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hsup j i x) 2) (hw j i)
      _ = _ := by ring
  have hzs j x : Summable (z j x) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hw j i) (sq_nonneg _)) (hz j x) ((hm j).mul_left _)
  have hg : 0 ≤ ((G : ℝ)^3)⁻¹ := by positivity
  constructor
  · intro x
    unfold quotientDensity moment
    calc
      _ ≤ ((G:ℝ)^3)⁻¹ * ∑ j : J, A^2 * (∑' i, w j i * (P j i)^2) := by
        apply mul_le_mul_of_nonneg_left _ hg
        apply Finset.sum_le_sum
        intro j _
        exact ((hzs j x).tsum_le_tsum (hz j x) ((hm j).mul_left _)).trans_eq (tsum_mul_left ..)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [w]; ring
  · intro x y
    let K := 2*A^2 * dist x y ^ α
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hdiff j i : ‖z j x i - z j y i‖ ≤ K*(w j i*(P j i)^2) := by
      dsimp [z]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw j i)]
      apply (mul_le_mul_of_nonneg_left
        (abs_sq_diff_le _ _ (hsup j i x) (hsup j i y) (hhold j i x y)) (hw j i)).trans_eq
      dsimp [K]; ring
    have hsum j : |(∑' i, z j x i) - ∑' i, z j y i| ≤ K*∑' i, w j i*(P j i)^2 := by
      rw [← (hzs j x).tsum_sub (hzs j y), ← Real.norm_eq_abs]
      have hn := ((hzs j x).sub (hzs j y)).norm
      exact (norm_tsum_le_tsum_norm hn).trans
        ((hn.tsum_le_tsum (hdiff j) ((hm j).mul_left K)).trans_eq (tsum_mul_left ..))
    unfold quotientDensity moment
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ ((G:ℝ)^3)⁻¹ * ∑ j : J, |(∑' i, z j x i) - ∑' i, z j y i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hg
      _ ≤ ((G:ℝ)^3)⁻¹ * ∑ j : J, K*∑' i, w j i*(P j i)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hsum j)) hg
      _ = _ := by rw [← Finset.mul_sum]; dsimp [K,w]; ring

end ThermalCrystals.QuotientThermal
