module

public import ThermalCrystals.PrescribedDensitySpectralFourier
public import ThermalCrystals.PrescribedDensitySpectralEigenEstimate
public import ThermalCrystals.PrescribedDensitySpectralLaplacian

/-! Bounds for the Bloch orbitals in the kinetic graph norm, and uniform convergence of their
Fourier series, for potentials in an `L²` ball. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open Uniqueness ForwardRegularity
local notation "U" => C(Cell,ℂ)

/-- For potentials in an `L²` ball, `(1 + T(κ)) φᵢ` has norm at most `B (1 + |εᵢ|)`. -/
theorem eigenbasis_graph_ball (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ B > (0:ℝ), ∀ {v : Cell → ℝ}, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val, ∀ i,
        ∃ z : Lp ℂ 2 μcell, (∀ n, coeff z n = ((1+L.kin κ.val n:ℝ):ℂ)*coeff (E.φ i) n) ∧
          ‖z‖ ≤ B*(1+|E.ε i|) := by
  obtain ⟨K,hK,hφ⟩ := weak_eigen_ball_bound L hW
  refine ⟨2+K*W,by positivity,?_⟩
  intro v hv hvW κ E i
  let u := cellToLp (E.memL2 i)
  have hu : ‖u‖ = 1 := by
    simpa only [u,Uniqueness.hilbertBasis_apply,eigenvector,cellToLp] using (hilbertBasis E).orthonormal.norm_eq_one i
  have hsup := hφ hv hvW κ (E.eigen i)
  change ∀ᵐ x ∂μcell, ‖E.φ i x‖ ≤ K*(1+|E.ε i|)*‖u‖ at hsup
  rw [hu,mul_one] at hsup
  obtain ⟨F,hF,hN⟩ := Interior.orbital_laplacian (E.eigen i) hv hsup
  let z := u + (1/2:ℂ) • F
  have graph n : coeff z n = ((1+L.kin κ.val n:ℝ):ℂ)*coeff (E.φ i) n := by
    rw [show coeff z n = _ from coeff_congr_ae (Lp.coeFn_add u ((1/2:ℂ) • F)) n,
      coeff_add (Lp.memLp _) (Lp.memLp _), coeff_congr_ae (Lp.coeFn_smul (1/2:ℂ) F),
      coeff_smul,hF, show coeff u n = _ from coeff_congr_ae (E.memL2 i).coeFn_toLp n]
    push_cast
    ring
  have zn := norm_add_le u ((1/2:ℂ) • F)
  rw [hu,norm_smul] at zn
  norm_num at zn
  change ‖F‖ ≤ 2*(|E.ε i| * ‖u‖+_*‖hv.toLp v‖) at hN
  rw [hu,mul_one] at hN
  have hp : ‖hv.toLp v‖ ≤ W := by simpa only [Lp.norm_toLp,toReal_eLpNorm] using hvW
  have hb := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K*(1+|E.ε i|))
  have bound : ‖z‖ ≤ (2+K*W)*(1+|E.ε i|) := by
    change ‖u + (1/2:ℂ) • F‖ ≤ _
    nlinarith only [hb,hN,zn,abs_nonneg (E.ε i)]
  exact ⟨z,graph,bound⟩

/-- For potentials in an `L²` ball, every orbital has a continuous representative, and its partial
Fourier sums converge uniformly with an error linear in the band energy. -/
theorem eigenbasis_fourier_ball (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ B > (0:ℝ), ∀ {v : Cell → ℝ}, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val, ∀ i,
        ∃ F : U, (F : Cell → ℂ) =ᵐ[μcell] E.φ i ∧
          (∀ Q, ‖F-fourierSection Q (E.φ i)‖ ≤ fourierGraphTail L Q*(B*(1+|E.ε i|))) := by
  obtain ⟨B,hB,ball⟩ := eigenbasis_graph_ball L hW
  refine ⟨B,hB,fun {v} hv hvW κ E i => ?_⟩
  obtain ⟨z,graph,bound⟩ := ball hv hvW κ E i
  obtain ⟨G,he,ht⟩ := graph_fourier_representative (E.memL2 i) z graph
  exact ⟨G,he,fun Q => (ht Q).trans (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _))⟩

end ThermalCrystals.PrescribedDensity
