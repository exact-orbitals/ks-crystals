import ThermalCrystals.GibbsShellFieldBudget

/-! # Full canonical expectation of the squared restored Ward work -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open WardShell

/-- Pass the shell estimate through the spectral cutoff on finite sums of
shells, then take their supremum. The field expectation may be infinite. -/
theorem sum_gibbs_restored_work (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (a : Fin 3 → ℝ) (R h₀ : ℝ) (O : Set Phys)
      (z : ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let b := toCell a
      let h := CountShell.width h₀
      let U := patch S b R h₀
      let A := CountShell.event (N := M.q*l^3) U
      IsCompact O → 0 < h₀ →
      (∀ j, ∀ c ∈ labels R (h j), ∀ v ∈ Metric.closedBall (center (h j) c) (4*h j),
        ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      (∀ j, ∀ x ∈ A j, ∀ c ∈ labels R (h j), ∀ i, theta S b (h j) c (x i).1 ≠ 0 →
        z j c x i ∈ Metric.closedBall (center (h j) c) (4*h j)) →
      (∑' j, ENNReal.ofReal ((CountShell.scale j)^2) *
        ∫⁻ x in A j, ENNReal.ofReal (B.restoredWork η a R (h j) (z j) x)
          ∂B.configurationLaw) ≤
        ENNReal.ofReal (32000*h₀^2*smearMass η.profile) *
          (∫⁻ x, ENNReal.ofReal (fieldEnergy O (fullSmearChart B η x a)) ∂B.configurationLaw)
          + ENNReal.ofReal (250*C*h₀^4) := by
  obtain ⟨C,hC,cutoff⟩ := sum_truncated_restored_work Λ η
  refine ⟨C,hC,?_⟩
  intro M l hl β B a R h₀ O z S b h U A hO ht collar anchors
  let w := fun j => ENNReal.ofReal ((CountShell.scale j)^2)
  let W := fun j x => ENNReal.ofReal (B.restoredWork η a R (h j) (z j) x)
  let work := fun J j => w j * ∫⁻ x in A j, W j x ∂B.truncatedConfigurationLaw J
  have conv (j : ℕ) : Tendsto (fun J => work J j) atTop
      (𝓝 (w j * ∫⁻ x in A j, W j x ∂B.configurationLaw)) :=
    ENNReal.Tendsto.const_mul (B.truncated_shell_tendsto
      (CountShell.measurable_event (measurable_patch ..) j) (W j)) (.inr ENNReal.ofReal_ne_top)
  apply CompleteLattice.summable.tsum_le_of_sum_le
  intro s
  apply le_of_tendsto' (tendsto_finsetSum s (fun j _ => conv j))
  intro J
  exact (CompleteLattice.summable (f := work J) |>.sum_le_tsum s (fun _ _ => bot_le)).trans
    (cutoff M l hl β B J a R h₀ O z hO ht collar anchors)

end ThermalCrystals.PhysicalBoundary
