module

public import ThermalCrystals.PrescribedDensityKinetic
public import ThermalCrystals.PrescribedDensityTrial
public import ThermalCrystals.FibreGibbsVariational

/-! Comparison of the free energy of a Fermi–Dirac fibre with that of a trial density matrix. The
two may have different particle numbers. -/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit Uniqueness OperatorLayerEntropy

/-- The kinetic energy of the Fermi–Dirac state in one fibre. -/
def kineticTrace {L : Lattice} {v : Cell → ℝ} {k : Fin 3 → ℝ}
    (β μ : ℝ) (E : Eigenbasis L v k) : ℝ :=
  (∑' p : ℕ × (Fin 3 → ℤ), ENNReal.ofReal
    (fd β μ (E.ε p.1) * L.kin k p.2 * ‖coeff (E.φ p.1) p.2‖^2)).toReal

/-- The entropy is absorbed by half the kinetic energy, with one constant for all `β ≥ b > 0`. -/
theorem fibre_trial_comparison (L : Lattice) {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v : Cell → ℝ}, MemLp v 2 μcell →
      ∀ {k : Fin 3 → ℝ}, k ∈ BZ → ∀ E : Eigenbasis L v k,
      Integrable (fun x => |v x| * fibreDensity β 0 E x) μcell →
      ∀ γ : DensityMatrix, Function.Injective γ.operator → ∀ hT : γ.FiniteKinetic L k,
      Integrable (fun x => |v x| * γ.density x) μcell →
      kineticTrace β 0 E / 2 + (∫ x, v x * fibreDensity β 0 E x ∂μcell) ≤
        γ.kineticEnergy L k hT + C + ∫ x, v x * γ.density x ∂μcell := by
  obtain ⟨D,entropy⟩ := entropy_bound L (half_pos hb)
  let C := max D 0 / b
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hb.le
  refine ⟨C,hC,fun {β} hβ {v} hv {k} hk E hV γ hi hT hU => ?_⟩
  have hp : 0 < β := hb.trans_le hβ
  obtain ⟨hs,hF⟩ := finite_fibre_kinetic hp hv hk E
  let F := fdMatrix β 0 E hs
  have Fdens : ∀ x, F.density x = fibreDensity β 0 E x := fdMatrix_density hs
  obtain ⟨S,_,bound⟩ := (GibbsFormBounds.of_memLp_two (L:=L) hv).lower
  have hcomp := GridGibbs.fd_freeEnergy_potential_le L hk hv.aestronglyMeasurable E hp hs
    γ hi hF hT (by simpa only [fdMatrix_density] using hV) hU S (bound k hk)
  have hneg : γ.entropy (entropy_summable γ L hk hT) ≤ 0 :=
    tsum_nonpos fun i => neg_nonpos.mpr (fdEntropy_nonneg (γ.occ_nonneg i) (γ.occ_le_two i))
  let K := kineticTrace β 0 E
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hent := entropy k hk F hF
  change -(F.entropy _) ≤ b/2*K+D at hent
  have hDC : D ≤ β*C := by
    have hbc : b*C = max D 0 := by dsimp [C]; field_simp
    exact (le_max_left D 0).trans (hbc ▸ mul_le_mul_of_nonneg_right hβ hC)
  have hcost : -(F.entropy (entropy_summable F L hk hF)) / β ≤ K/2+C := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hent,hDC,mul_le_mul_of_nonneg_right hβ hK]
  change K + β⁻¹*(F.entropy _) + (∫ x, v x * F.density x ∂μcell) ≤
    γ.kineticEnergy L k hT + β⁻¹*γ.entropy _ + _ at hcomp
  simp_rw [Fdens] at hcomp
  change K/2 + _ ≤ _
  rw [neg_div,div_eq_inv_mul] at hcost
  linarith only [hcomp,hcost,mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) hneg]

end ThermalCrystals.PrescribedDensity
