import ThermalCrystals.ContinuumOrbitalExclusion

/-! The same-witness nuclear subtraction and the orbital exclusion.
The finite-volume physical estimates and the prescribed-target inverse are
explicit inputs to this checkpoint. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- The particular limit measure, common potential, physical mass and the two
strong cubic remainders all use the same density and distributional Laplacian.
The inverse uses the spin-two integrated Fermi density in zero chemical gauge. -/
theorem warm_endpoint_of_signed_limit {L : Lattice} {M : NeutralMotif L} {β : ℝ}
    (hβ : 0 < β) {ν : Measure Cell} {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (W : WardLimit L ν M.q (nuclear L M G)) (inverse : H2ResidualInverse L β) :
    ∃ v : Cell → ℝ,
      ν = (cellMeasure L).withDensity (fun x => ENNReal.ofReal (W.d x)) ∧
      (∫ x, W.d x ∂cellMeasure L) = M.q ∧ (∃ m > (0:ℝ), ∀ x, m ≤ W.d x) ∧
      InW2p L 2 W.d ∧ IsLaplacian L W.d W.g ∧ MemLp v 2 μcell ∧ Kato L v ∧
      (∀ φ, FormDom v φ ↔ MemH1 φ) ∧ Nonempty (BlochFDRep L β 0 v W.d) ∧
      MemLp (fun x => v x - W.g x/(4*W.d x)) 3 μcell ∧
      MemLp (fun x => v x + nuclear L M G x) 3 (cellMeasure L) ∧ WeakCellL3 L v ∧
      ∀ w μ, MemLp w 3 (cellMeasure L) → ¬ Nonempty (BlochFDRep L β μ w W.d) := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  obtain ⟨m,hm,hmin⟩ := W.floor
  have hd : MemLp W.d ∞ μcell := W.d.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have target : R1Target L 2 W.d :=
    ⟨⟨m, hm, ae_of_all _ hmin⟩, hd, hd.mono_exponent le_top, W.g, W.laplacian,
      by simpa using W.laplacianL2⟩
  obtain ⟨v, kato, rep, residual⟩ := inverse W.d W.g target W.laplacian W.laplacianL2
  have hv := W.memLp_two_of_residual residual
  have nuclearResidual := W.nuclearRemainder residual
  have weak := (weakCellL3_of_memLp L nuclearResidual).sub (nuclear_weak_not_strong_cubic M hG).1
  refine ⟨v, W.represents, W.mass, W.floor, ⟨hd.mono_exponent le_top,W.g,W.laplacian,W.laplacianL2⟩,
    W.laplacian, hv, kato, (fun _ => formDom_iff_memH1_of_memLp_two hv), rep, residual,
    nuclearResidual.smul_measure ENNReal.ofReal_ne_top, by simpa using weak,
    ?_⟩
  intro w μ hw
  have normalized := hw.smul_measure (c := ENNReal.ofReal L.vol⁻¹) ENNReal.ofReal_ne_top
  rw [cellMeasure, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (vol_pos L).le),
    inv_mul_cancel₀ (vol_pos L).ne', ENNReal.ofReal_one, one_smul] at normalized
  exact W.excludesStrong_by_orbital_equation hβ hG w μ normalized

end ThermalCrystals.PhysicalBoundary
