import ThermalCrystals.FDUniformKinetic
import ThermalCrystals.PassageLpShift
import ThermalCrystals.PassageTraceUpgrade

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.FDSpectralTail

/-- Every chosen Bloch FD spectral presentation on an Lᵖ potential ball has bounded
fixed-reference kinetic energy for p > 3/2, uniformly in the potential and fibre. -/
theorem fdMatrix_uniform_kinetic_zero_lp (L : Lattice) {β p W : ℝ} (hβ : 0 < β)
    (hp : 3/2 < p) (hW : 0 ≤ W) (μ : ℝ) :
    ∃ K : ℝ, ∀ {v : Cell → ℝ}, eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ,
        ∃ hs : Summable (fun i => fd β μ (E.ε i)),
          ∃ hfin : (Passage.fdMatrix β μ E hs).FiniteKinetic L 0,
            (Passage.fdMatrix β μ E hs).kineticEnergy L 0 hfin ≤ K := by
  obtain ⟨S, hS, hshift⟩ := Passage.lp_ball_common_shift L hp hW
  obtain ⟨K,hK⟩ := fdMatrix_uniform_kinetic_of_shift L hβ hS.le μ
  exact ⟨K, fun {v} hv {κ} hκ E => hK hκ E fun f hf => (hshift v hv κ hκ f hf).2⟩

/-- A common modulus upgrading operator-norm differences to trace-norm differences
for two actual Bloch FD matrices. The potentials, quasi-momenta and spectral
vector labellings may differ; the Lᵖ ball, temperature and gauge are shared. -/
theorem fd_traceDistance_lt_of_operator_sub_lt (L : Lattice) {β p W : ℝ} (hβ : 0 < β)
    (hp : 3/2 < p) (hW : 0 ≤ W) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ {v w : Cell → ℝ} {κ η : Fin 3 → ℝ},
      eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      eLpNorm w (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      κ ∈ BZ → η ∈ BZ → ∀ (E : Eigenbasis L v κ) (F : Eigenbasis L w η),
      ∀ hsE : Summable (fun i => fd β μ (E.ε i)), ∀ hsF : Summable (fun i => fd β μ (F.ε i)),
      ‖(Passage.fdMatrix β μ E hsE).operator - (Passage.fdMatrix β μ F hsF).operator‖ < d →
        (Passage.fdMatrix β μ E hsE).traceDistance (Passage.fdMatrix β μ F hsF) < ε := by
  obtain ⟨K,hK⟩ := fdMatrix_uniform_kinetic_zero_lp L hβ hp hW μ
  have hz : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  obtain ⟨d,hd,h⟩ := Passage.traceDistance_lt_of_operator_sub_lt L hz K hε
  refine ⟨d,hd,?_⟩
  intro v w κ η hv hw hκ hη E F hsE hsF
  obtain ⟨_,hfinE,hKE⟩ := hK hv hκ E
  obtain ⟨_,hfinF,hKF⟩ := hK hw hη F
  exact h _ _ hfinE hfinF hKE hKF

/-- For a finite array of varying fibre nodes on each mesh, a single vanishing error
bounds every trace distance once the represented FD operators converge uniformly. -/
theorem fd_node_trace_errors {L : Lattice} {β p W μ : ℝ} (hβ : 0 < β) (hp : 3/2 < p)
    (hW : 0 ≤ W) {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {v w : ℕ → Cell → ℝ} {κ η : (n : ℕ) → J n → Fin 3 → ℝ}
    (hv : ∀ n, eLpNorm (v n) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hw : ∀ n, eLpNorm (w n) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hκ : ∀ n j, κ n j ∈ BZ) (hη : ∀ n j, η n j ∈ BZ)
    (E : ∀ n j, Eigenbasis L (v n) (κ n j)) (F : ∀ n j, Eigenbasis L (w n) (η n j))
    (hE : ∀ n j, Summable fun i => fd β μ ((E n j).ε i))
    (hF : ∀ n j, Summable fun i => fd β μ ((F n j).ε i))
    (hop : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ j,
      ‖(Passage.fdMatrix β μ (E n j) (hE n j)).operator -
        (Passage.fdMatrix β μ (F n j) (hF n j)).operator‖ < d) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n j,
      (Passage.fdMatrix β μ (E n j) (hE n j)).traceDistance
        (Passage.fdMatrix β μ (F n j) (hF n j)) ≤ e n := by
  classical
  let t (n) (j : J n) : ℝ≥0 := ⟨(Passage.fdMatrix β μ (E n j) (hE n j)).traceDistance
      (Passage.fdMatrix β μ (F n j) (hF n j)), DensityMatrix.traceDistance_nonneg _ _⟩
  let e (n) : ℝ≥0 := Finset.univ.sup (t n)
  refine ⟨fun n => (e n : ℝ), Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨d,hd,h⟩ := fd_traceDistance_lt_of_operator_sub_lt L hβ hp hW μ (half_pos hε)
    filter_upwards [hop d hd] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (e n).coe_nonneg]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    change e n ≤ (⟨ε/2, (half_pos hε).le⟩ : ℝ≥0)
    apply Finset.sup_le
    intro j _
    exact (h (hv n) (hw n) (hκ n j) (hη n j) (E n j) (F n j) (hE n j) (hF n j) (hn j)).le
  · intro n j
    exact_mod_cast (Finset.le_sup (s := Finset.univ) (f := t n) (Finset.mem_univ j))

end ThermalCrystals.FDSpectralTail
