import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.OriginReadLocal
import ThermalCrystals.Ground.OriginBoundLocal

/-! Compactness of the leading pairings and the main scalar on one tail. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary AxisBootstrap
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Extract the physical leading pairings and the actual scalar representative.
Each later scalar extraction can be made by composition with θ. In particular
the three tested axis values are not independent parameters of the limit. -/
theorem compact_origin (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    {green : T.TestGreen} {s ε U : ℝ} {b : Fin (2*T.q+1)} {i : Fin 3}
    {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hs : 0 < s) (hε : 0 < ε) (hU : 0 ≤ U) (mono : StrictMono φ)
    (read : T.testRead green s ε U b i φ Ξ)
    {L : ℝ} (r : JOrigin.Row T.q L)
    (rep : ∀ᶠ n in atTop, r.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R T.q b (Ξ n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ (a : Chart T.q → ℂ) (π : Fin 3 → ℂ),
      r.Limit θ a ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), Tendsto
        (fun n => (T.seq.ensemble (φ (θ n))).twoHoleTestedScalar (T.two (φ (θ n)))
          c R T.q b (Ξ (θ n)) z) atTop (𝓝 (a z))) ∧
      (∀ j : Fin 3, Tendsto (fun n => inner ℂ (Ξ (θ n))
        ((T.seq.ensemble (φ (θ n))).twoHoleLeadingTrace (T.two (φ (θ n))) c R Z (M.charge T.p.1) s T.q b j))
        atTop (𝓝 (π j))) ∧
      ∀ D : TheoremJLimitData T.q Z (M.charge T.p.1) L,
        D.H i = cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) i →
        (∀ j, D.ψ j 0 = π j) → False := by
  obtain ⟨B,hB,bound⟩ := T.leading_origin_bound jet h4 hs b
  let x (n : ℕ) (j : Fin 3) := inner ℂ (Ξ n)
    ((T.seq.ensemble (φ n)).twoHoleLeadingTrace (T.two (φ n)) c R Z (M.charge T.p.1) s T.q b j)
  have hx : ∀ᶠ n in atTop, ∀ j : Fin 3, ‖x n j‖ ≤ U*B := by
    filter_upwards [read,mono.tendsto_atTop.eventually bound] with n hn hb
    intro j
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hn.1 (hb j) (norm_nonneg _) hU)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.and rep)
  let ν := fun n : ℕ => n + N
  have tail (n) : N ≤ ν n := by unfold ν; omega
  have inc : StrictMono ν := fun _ _ h => Nat.add_lt_add_right h N
  let f := fun n => r.u (ν n)
  have eq : EquicontinuousOn f (closedBall (0 : Chart T.q) L) :=
    (equicontinuous_restrict_iff f).mp (((equicontinuous_restrict_iff r.u).mpr r.equi).comp ν)
  have nz : 0 ≤ max r.B (U*B) := r.nonneg.trans (le_max_left _ _)
  obtain ⟨χ,hχ,a,_,π,ha,hac,_,hp⟩ := theoremJ_extraction (C := max r.B (U*B))
    f (fun _ _ _ => 0) (fun n => x (ν n)) eq
    (fun n z hz => (r.bound _ z hz).trans (le_max_left _ _))
    (fun _ _ _ => by simpa using nz)
    (fun n j => ((hN _ (tail n)).1 j).trans (le_max_right _ _))
  let θ := fun n => ν (χ n)
  have hθ : StrictMono θ := inc.comp hχ
  refine ⟨θ,hθ,a,π,⟨ha,hac⟩,?_,hp,?_⟩
  · have point := ae_all_iff.mpr (fun n => (hN _ (tail (χ n))).2)
    filter_upwards [point, ae_restrict_mem measurableSet_ball] with z hz mem
    exact (ha z (ball_subset_closedBall mem)).congr' (Eventually.of_forall (hz))
  · intro D row matchπ
    have read' : T.testRead green s ε U b i (fun n => φ (θ n)) (fun n => Ξ (θ n)) :=
      hθ.tendsto_atTop.eventually read
    refine T.no_leading_origin hW hI hε (mono.comp hθ) read' D row ?_
    intro j
    rw [matchπ j]
    exact hp j

end ThermalCrystals.Ground.CFinalGDRetained
