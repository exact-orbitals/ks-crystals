import ThermalCrystals.GridPositivePotential
import ThermalCrystals.GridHydrodynamicIdentity

/-! Upper-potential control from the selected grid ensemble and its distributional
Laplacian. Absolute first-moment summability is only required within each individual
fibre of the given mesh. Its value does not enter the uniform norm bound. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Hydrodynamic
open ThermalCrystals.QuotientThermal
variable {L : Lattice} {β μ : ℝ} {v ρ lap : Cell → ℝ} {G : ℕ}

theorem selected_positivePotential_Lp (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    {p m M K C₂ : ℝ} (hp : 1 ≤ p) (hm : 0 < m) (hM : 0 < M)
    (hf : ∀ᵐ x ∂μcell, m ≤ ρ x) (hub : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hv : Integrable v μcell) (hg : IsLaplacian L ρ lap)
    (hlap : eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K)
    (hE : ∀ j, Summable fun i => weight R j i * |energy R j i|)
    (hs : ∀ j, Summable fun i => weight R j i * (max (energy R j i) 0)^2)
    (hC : moment R (fun j i => (max (energy R j i) 0)^2) ≤ C₂) :
    MemLp (fun x => max (v x) 0) (ENNReal.ofReal (p0 p)) μcell ∧
    eLpNorm (fun x => max (v x) 0) (ENNReal.ofReal (p0 p)) μcell ≤
      ENNReal.ofReal ((L.vol*m)⁻¹ * √(L.vol*M*C₂) + (4*m)⁻¹ * |K|) := by
  apply positivePotential_Lp_of_grid_identity R hp hm hM hf hub hv.aestronglyMeasurable hlap hs hC
  · apply ae_all_iff.mpr
    intro j
    have hj := (grid_orbital_L1Series R hG hg.1 hub hv hE j).2.1
    exact (mode_series _ hj.1 hj.2).1.mono fun _ hx => hx.of_norm
  · exact (grid_density_potential_identity R hG hg.1 hub hv hE hg).2.2

end ThermalCrystals.Hydrodynamic
