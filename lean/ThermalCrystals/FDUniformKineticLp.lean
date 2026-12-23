module

public import ThermalCrystals.FDUniformKinetic
public import ThermalCrystals.SpectralLimitLpShift
public import ThermalCrystals.TraceNormConvergence

/-! The Fermi–Dirac density matrices for potentials in an `Lᵖ` ball with `p > 3/2`: a common bound
for the kinetic energy, and convergence in trace norm from convergence in operator norm. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
@[expose] public noncomputable section
namespace ThermalCrystals.FDSpectralTail

/-- For potentials in an `Lᵖ` ball with `p > 3/2`, the kinetic energy at `κ = 0` of the
Fermi–Dirac matrix is bounded uniformly in the potential and the quasimomentum. -/
theorem fdMatrix_uniform_kinetic_zero_lp (L : Lattice) {β p W : ℝ} (hβ : 0 < β)
    (hp : 3/2 < p) (hW : 0 ≤ W) (μ : ℝ) :
    ∃ K : ℝ, ∀ {v : Cell → ℝ}, eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ,
        ∃ hs : Summable (fun i => fd β μ (E.ε i)),
          ∃ hfin : (SpectralLimit.fdMatrix β μ E hs).FiniteKinetic L 0,
            (SpectralLimit.fdMatrix β μ E hs).kineticEnergy L 0 hfin ≤ K := by
  obtain ⟨S, hS, hshift⟩ := SpectralLimit.lp_ball_common_shift L hp hW
  obtain ⟨K,hK⟩ := fdMatrix_uniform_kinetic_of_shift L hβ hS.le μ
  exact ⟨K, fun {v} hv {κ} hκ E => hK hκ E fun f hf => (hshift v hv κ hκ f hf).2⟩

/-- On an `Lᵖ` ball of potentials, two Fermi–Dirac matrices that are close in operator norm are
close in trace norm, uniformly in the potentials and the quasimomenta. -/
theorem fd_traceDistance_lt_of_operator_sub_lt (L : Lattice) {β p W : ℝ} (hβ : 0 < β)
    (hp : 3/2 < p) (hW : 0 ≤ W) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ {v w : Cell → ℝ} {κ η : Fin 3 → ℝ},
      eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      eLpNorm w (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      κ ∈ BZ → η ∈ BZ → ∀ (E : Eigenbasis L v κ) (F : Eigenbasis L w η),
      ∀ hsE : Summable (fun i => fd β μ (E.ε i)), ∀ hsF : Summable (fun i => fd β μ (F.ε i)),
      ‖(SpectralLimit.fdMatrix β μ E hsE).operator - (SpectralLimit.fdMatrix β μ F hsF).operator‖ < d →
        (SpectralLimit.fdMatrix β μ E hsE).traceDistance (SpectralLimit.fdMatrix β μ F hsF) < ε := by
  obtain ⟨K,hK⟩ := fdMatrix_uniform_kinetic_zero_lp L hβ hp hW μ
  have hz : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  obtain ⟨d,hd,h⟩ := SpectralLimit.traceDistance_lt_of_operator_sub_lt L hz K hε
  refine ⟨d,hd,?_⟩
  intro v w κ η hv hw hκ hη E F hsE hsF
  obtain ⟨_,hfinE,hKE⟩ := hK hv hκ E
  obtain ⟨_,hfinF,hKF⟩ := hK hw hη F
  exact h _ _ hfinE hfinF hKE hKF

end ThermalCrystals.FDSpectralTail
