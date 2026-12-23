module

public import ThermalCrystals.PrescribedDensityFourierOccupations
public import ThermalCrystals.FDUniformKinetic
public import ThermalCrystals.Uniqueness.GibbsL2Forms

/-! The Fermi–Dirac state of every fibre has finite kinetic energy when the potential is in `L²`.
-/

open MeasureTheory Filter
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open Uniqueness

/-- The Fermi–Dirac density matrix of every fibre has finite trace and finite kinetic energy. -/
theorem finite_fibre_kinetic {L : Lattice} {β μ : ℝ} (hβ : 0 < β)
    {v : Cell → ℝ} (hv : MemLp v 2 μcell) {κ : Fin 3 → ℝ} (hk : κ ∈ BZ)
    (E : Eigenbasis L v κ) :
    ∃ hs : Summable fun i => fd β μ (E.ε i),
      (SpectralLimit.fdMatrix β μ E hs).FiniteKinetic L κ := by
  have occ := (GibbsFormBounds.of_memLp_two (L:=L) hv).occupation hk E hβ μ
  refine ⟨occ.1,?_⟩
  obtain ⟨C,_,bound⟩ := l2_bloch_form_bound (ε:=1/2) L hv (by norm_num)
  let K i := (kinForm L κ (E.φ i) (E.φ i)).re
  let w i := fd β μ (E.ε i)
  have hKi (i) : K i ≤ 2*(E.ε i+C) := by
    obtain ⟨hi,H⟩ := bound κ hk (E.φ i) (E.eigen i).1.1
    rw [MeasurableEigen.integral_orbital_norm_sq] at H
    obtain ⟨hvφ,split⟩ := form_self_re L v κ hv.aestronglyMeasurable (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i,ite_eq_left rfl,mul_one,Complex.ofReal_re] at split
    have down : - (∫ x, v x * ‖E.φ i x‖^2 ∂μcell) ≤ ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell := by
      rw [← integral_neg]
      apply integral_mono hvφ.neg hi
      intro x
      change -(v x * ‖E.φ i x‖^2) ≤ _
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
    dsimp only [K]
    linarith only [H,split,down]
  have hfinite : Summable (fun i => w i * K i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (fd_pos ..).le
      (kinForm_self_nonneg L κ (E.eigen i).1.1)) _ ((occ.2.1.add (occ.1.mul_left C)).mul_left 2)
    intro i
    exact (mul_le_mul_of_nonneg_left (hKi i) (fd_pos ..).le).trans_eq (by ring)
  exact (FDSpectralTail.fdMatrix_kinetic_series κ E occ.1 hfinite.hasSum).choose

end ThermalCrystals.PrescribedDensity
