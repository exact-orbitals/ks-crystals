module

public import ThermalCrystals.DiagonalFormConvergence
public import ThermalCrystals.SpectralLimitResolventComparison
public import ThermalCrystals.ResolventCalculus
public import ThermalCrystals.FDUniformKineticLp
public import ThermalCrystals.SpectralLimitKinetic

/-! The mass of the fibre density on any set is uniformly continuous in the quasi-momentum. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.SpectralLimit
open FDSpectralTail

/-- For a potential in Lᵖ, `p > 3/2`, the mass that the density of the fibre at `κ` gives to a set
`s` is uniformly continuous in `κ` on the reduced zone. -/
theorem fixed_fibre_setMass_uniform {L : Lattice} {β μ p W : ℝ}
    (hβ : 0 < β) (hp : 3/2 < p) (hW : 0 ≤ W) {v : Cell → ℝ}
    (hv : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (E : ∀ κ, Eigenbasis L v κ)
    (hs : ∀ κ ∈ BZ, Summable fun i => fd β μ ((E κ).ε i))
    {s : Set Cell} (hsmeas : MeasurableSet s) :
    UniformContinuousOn (fun κ => ∫ x in s, fibreDensity β μ (E κ) x ∂μcell) BZ := by
  obtain ⟨S, _, hS⟩ := lp_ball_common_shift L hp hW
  let a := kinCoercConst L / 2
  have ha : 0 < a := half_pos (kinCoercConst_pos L)
  have hdom {κ} (hκ : κ ∈ BZ) : ∀ f, MemH1 f → FormDom v f :=
    fun f hf => (hS v hv κ hκ f hf).1
  have hco {κ} (hκ : κ ∈ BZ) : CoerciveShift L v κ a S :=
    fun f hf => (hS v hv κ hκ f hf).2
  have hm : MemLp v (ENNReal.ofReal p) μcell := hv.trans_lt ENNReal.ofReal_lt_top
  let B := 4/a
  have hB : 0 < B := by dsimp [B]; positivity
  let D := kineticLipschitz L
  have hD : 0 ≤ D := by dsimp [D,kineticLipschitz]; positivity
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨d, hd, htrace⟩ := fd_traceDistance_lt_of_operator_sub_lt L hβ hp hW μ hε
  obtain ⟨r, hr, hFD⟩ := fdOperator_modulus_of_shiftedResolvent hβ μ S d hd
  refine ⟨r / (D*B+1), by positivity, ?_⟩
  intro κ hκ η hη hdist
  rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < D*B+1)] at hdist
  let u := ‖κ-η‖
  have hu : 0 ≤ u := norm_nonneg _
  have hsmall : D*u*B < r := by dsimp [u] at *; linarith only [hdist,hu]
  have hforms (f g : Cell → ℂ) (hf : MemH1 f) (hg : MemH1 g)
      (hfB : fourierEnergy f ≤ B) (hgB : fourierEnergy g ≤ B) :
      ‖form L v κ f g - form L v η f g‖ ≤ D*u*B := by
    have hk := form_quasimomentum_sub_le L v hκ hη hf hg
    change _ ≤ D*u/2 * (fourierEnergy f + fourierEnergy g) at hk
    have h := mul_le_mul_of_nonneg_left (add_le_add hfB hgB) (by positivity : 0 ≤ D*u/2)
    linarith only [hk,h]
  have hres := spectralResolvent_sub_le (E κ) (E η) hm.aestronglyMeasurable hm.aestronglyMeasurable
    (hdom hκ) (hdom hη) ha (by positivity : 0 ≤ D*u*B) (hco hκ) (hco hη) hforms
  have hop := hFD (E κ) (E η) (hs κ hκ) (hs η hη) _ _ (hres.trans_lt hsmall)
  have ht := htrace hv hv hκ hη (E κ) (E η) (hs κ hκ) (hs η hη) hop
  have hset := setMass_sub_le_traceDistance (fdMatrix β μ (E κ) (hs κ hκ))
    (fdMatrix β μ (E η) (hs η hη)) hsmeas
  simpa only [Real.dist_eq, fdMatrix_density] using hset.trans_lt ht

end ThermalCrystals.SpectralLimit
