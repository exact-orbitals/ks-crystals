module

public import ThermalCrystals.ReferenceMeasure
public import ThermalCrystals.PrescribedDensityGibbsTrial

/-! The mean energy of the occupied orbitals is the kinetic energy plus the mean of the potential.
-/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit Uniqueness

theorem signed_moment_eq_kinetic_potential {L : Lattice} {β μ : ℝ} (hβ : 0 < β)
    {v d : Cell → ℝ} (hv : MemLp v 2 μcell) (hd : MemLp d ∞ μcell)
    (B : BlochFDRep L β μ v d) :
    ∀ᵐ k ∂volume.restrict BZ,
      (∑' i, fd β μ ((B.E k).ε i) * (B.E k).ε i) =
        kineticTrace β μ (B.E k) + ∫ x, v x * fibreDensity β μ (B.E k) x ∂μcell := by
  have hi := hv.integrable (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_BZ,(bloch_density_mul_integrable B hd hi.abs).prod_right_ae]
    with k hk ha
  let E := B.E k
  obtain ⟨hs,hT⟩ := finite_fibre_kinetic (μ:=μ) hβ hv hk E
  let F := fdMatrix β μ E hs
  have h := (GridGibbs.occupied_form_rows L hk hv.aestronglyMeasurable F hT
    (by simpa only [F,fdMatrix_density] using ha)).2
  have he (i) : (form L v k (E.φ i) (E.φ i)).re = E.ε i := by
    rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i,ite_eq_left rfl,mul_one,Complex.ofReal_re]
  change HasSum (fun i => fd β μ (E.ε i) * (form L v k (E.φ i) (E.φ i)).re)
    (kineticTrace β μ E + ∫ x, v x*F.density x ∂μcell) at h
  simpa only [he,F,fdMatrix_density] using h.tsum_eq

theorem integrated_signed_moment {L : Lattice} {β μ : ℝ} (hβ : 0 < β)
    {v d : Cell → ℝ} (hv : MemLp v 2 μcell) (hd : MemLp d ∞ μcell)
    (B : BlochFDRep L β μ v d)
    (hK : IntegrableOn (fun k => kineticTrace β μ (B.E k)) BZ) :
    IntegrableOn (fun k => ∑' i, fd β μ ((B.E k).ε i) * (B.E k).ε i) BZ ∧
    (∫ k in BZ, ∑' i, fd β μ ((B.E k).ε i) * (B.E k).ε i) =
      (∫ k in BZ, kineticTrace β μ (B.E k)) + ∫ x, v x * d x ∂cellMeasure L := by
  have hi := hv.integrable (by norm_num)
  have hp := bloch_density_mul_integrable B hd hi
  have hs := signed_moment_eq_kinetic_potential hβ hv hd B
  refine ⟨(hK.add hp.integral_prod_left).congr (hs.mono fun _ h => h.symm),?_⟩
  rw [integral_congr_ae hs,integral_add hK hp.integral_prod_left,← integral_prod _ hp,
    bloch_density_mul_integral B hd hi]
  simp [cellMeasure,integral_smul_measure,(vol_pos L).le]

end ThermalCrystals.PrescribedDensity
