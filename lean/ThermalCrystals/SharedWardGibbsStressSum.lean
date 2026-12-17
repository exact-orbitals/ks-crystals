import ThermalCrystals.SharedWardGibbsStress
import ThermalCrystals.GibbsPrimitiveDensity

/-! Canonical summability of the signed Ward balance at fixed physical Fourier mode. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

theorem tagCross_bound (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u v : SpaceSpinL2 S N) :
    ‖tagCross S i k u v‖ ≤ ‖u‖*‖v‖ := by
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [tagModeKet_ae S i (-k) u] with x hx
  simp [hx,tagMode,norm_mFourier_apply]

/-- All Cartesian derivatives of all tags are charged to the single physical kinetic form. -/
theorem first_trace (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    (∑ i : Fin N, ∑ j : Fin 3, ‖WardPilot.first S u i j‖^2) = 2*(sectorKin S u u).re := by
  let D := WardPilot.first S u
  have left := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      Complex.hasSum_re (sector_parseval S (D i j) (D i j))
  have right := (Complex.hasSum_re (sector_parseval S u (sectorKinOp S u hu))).mul_left 2
  have eq := left.unique (right.congr_fun (fun ⟨s,n⟩ => by
    have re_sq (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
      rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    simp only [D, re_sq,first_coefficient S u hu.memH1,sectorCoeff_kinOp,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← mul_left_comm, Complex.re_ofReal_mul, re_sq]
    simp only [sectorSymbol,Lattice.kin,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring))
  have ip (v : SpaceSpinL2 S N) : (inner ℂ v v).re = ‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖v‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simpa only [← sectorKin_eq_inner_kinOp S u u hu.memH1 hu,ip] using eq

/-- A signed stress component summed over all tags is bounded by the kinetic trace;
the estimate is uniform in the test character. -/
theorem tagStress_bound (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (k : Fin 3 → ℤ) (j a : Fin 3) :
    (∑ i : Fin N, ‖tagStress S i k u j a‖) ≤ 2*(sectorKin S u u).re := by
  rw [← first_trace S u hu]
  apply Finset.sum_le_sum
  intro i _
  let D := WardPilot.first S u i
  have cross := tagCross_bound S i k (D j) (D a)
  have flip := tagCross_bound S i k (D a) (D j)
  have iso := norm_add_le (tagCross S i k (D j) (D a)) (tagCross S i k (D a) (D j))
  have ja := Finset.single_le_sum (f:=fun b => ‖D b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have aa := Finset.single_le_sum (f:=fun b => ‖D b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  change ‖(1/2:ℂ) * _‖ ≤ ∑ b : Fin 3, ‖D b‖^2
  rw [norm_mul]
  norm_num
  nlinarith [sq_nonneg (‖D j‖-‖D a‖)]

end ThermalCrystals.SharedWard
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem GibbsCell.canonical_stress_summable (B : GibbsCell M β l hl) (k : Fin 3 → ℤ) (j a : Fin 3) :
    let S := Λ.supercell l hl
    Summable (fun n => canonicalGibbs B.levels n * (sectorKin S (B.ψ n) (B.ψ n)).re) →
      Summable (fun n => (canonicalGibbs B.levels n : ℂ) * ∑ i, tagStress S i k (B.ψ n) j a) := by
  intro S e
  apply Summable.of_norm_bounded (g:=fun n => 2 * (canonicalGibbs B.levels n * (sectorKin S (B.ψ n) (B.ψ n)).re)) (e.mul_left 2)
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (canonicalGibbs_pos _ _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (tagStress_bound S _ (B.graph n) k j a)) (canonicalGibbs_pos _ _).le

end ThermalCrystals.PhysicalBoundary
