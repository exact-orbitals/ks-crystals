import ThermalCrystals.Ground.ShortReceiver
import ThermalCrystals.Ground.OriginRowsLocal

/-! Identify the nine half-Hessian coefficients on the common subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

/-- The scalar limits supply the centred estimates. The physical readings
converge on one full-measure set for all pairs of receiver coordinates. -/
theorem quad_limit {green : T.TestGreen} {φ θ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    {b : Fin (2*T.q+1)} {L : ℝ} {quad : Fin 3 × Fin 3 → Row T.q L}
    {a : Fin 3 × Fin 3 → Chart T.q → ℂ}
    (hL : 0 < L) (mono : StrictMono θ) (conv : ∀ p, (quad p).Limit θ (a p))
    (rep : ∀ j k n, (quad (j,k)).u n =ᵐ[volume.restrict (ball 0 L)]
      fun z => T.quadRead green (φ n) (Ξ n) b z j k) :
    (∀ j k, ContinuousOn (a (j,k)) (ball 0 L)) ∧
    (∀ j k, CentredGain (a (j,k))) ∧
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ j k,
      Tendsto (fun n => T.quadRead green (φ (θ n)) (Ξ (θ n)) b z j k)
        atTop (𝓝 (a (j,k) z)) := by
  refine ⟨fun j k => (conv (j,k)).cont.mono ball_subset_closedBall,
    fun j k => ((conv (j,k)).scalar hL mono).gain,?_⟩
  have read : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ j k n,
      (quad (j,k)).u (θ n) z = T.quadRead green (φ (θ n)) (Ξ (θ n)) b z j k :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => rep j k (θ n)
  filter_upwards [read,ae_restrict_mem measurableSet_ball] with z hz mem j k
  exact ((conv (j,k)).point z (ball_subset_closedBall mem)).congr'
    (Eventually.of_forall (hz j k))

end ThermalCrystals.Ground.CFinalGDRetained
