module

public import ThermalCrystals.SpectralLimitCompactness
public import ThermalCrystals.BlochZoneTests
public import ThermalCrystals.MeasurableEigen
public import ThermalCrystals.DensityMatrixDensity
public import ThermalCrystals.Uniqueness.ZoneDensity

/-!
# The Fermi–Dirac density matrix of a Bloch fibre

Its density is the density of the fibre, and the trace distance bounds the difference of the
masses of two densities on any set. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

/-- The Fermi–Dirac density matrix of a fibre: the orbitals of the eigenbasis `E` with occupations
`fd β μ (E.ε i)`. -/
def fdMatrix {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (β μ : ℝ)
    (E : Eigenbasis L v κ) (hs : Summable fun i => fd β μ (E.ε i)) : DensityMatrix where
  φ := E.φ
  n i := fd β μ (E.ε i)
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg _ := (fd_pos _ _ _).le
  occ_le_two _ := (fd_lt_two _ _ _).le
  trace_summable := hs

theorem fdMatrix_density {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {β μ : ℝ} {E : Eigenbasis L v κ} (hs : Summable fun i => fd β μ (E.ε i))
    (θ : Cell) : (fdMatrix β μ E hs).density θ = fibreDensity β μ E θ :=
  DensityMatrix.density_eq_tsum _ _

/-- The integral of the density against the indicator function of `s` is its mass on `s`. -/
private theorem tested_indicator (γ : DensityMatrix) {s : Set Cell} (hs : MeasurableSet s) :
    (∫ x, (indicatorConstLp ∞ hs (measure_ne_top μcell s) (1 : ℂ)) x *
      (γ.density x : ℂ) ∂μcell) = ((∫ x in s, γ.density x ∂μcell : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := measure_ne_top μcell s)
    (c := (1 : ℂ))] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

/-- The masses that two density matrices give to a set differ by at most their trace distance. -/
theorem setMass_sub_le_traceDistance (γ η : DensityMatrix) {s : Set Cell} (hs : MeasurableSet s) :
    |(∫ θ in s, γ.density θ ∂μcell) - ∫ θ in s, η.density θ ∂μcell| ≤ γ.traceDistance η := by
  let f := indicatorConstLp ∞ hs (measure_ne_top μcell s) (1 : ℂ)
  have hf : ‖f‖ ≤ 1 := by
    simpa [f] using (norm_indicatorConstLp_le (p := ∞) (hs := hs)
      (hμs := measure_ne_top μcell s) (c := (1 : ℂ)))
  have h := γ.density_test_difference_le η f
  dsimp only [f] at h
  rw [tested_indicator γ hs, tested_indicator η hs, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hf (γ.traceDistance_nonneg η)).trans_eq (mul_one _))

end ThermalCrystals.SpectralLimit
