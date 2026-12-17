import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientCap
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootGraph

/-! At a fixed wider gate the base section bounds a genuine graph
column. The projected limit is identified only after that gate. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open private wider_base_graph_mass from ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientCap

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

private theorem local_zero_tail (u : Lp H 2 μ) (W : H →L[ℂ] H) (ψ : ℝ → ℝ) :
    localizedTail 0 u W ψ =ᵐ[μ] fun x => ψ ‖x‖ • W (u x) := by
  have ht : angularTail 0 u = u := by simp [angularTail]
  have read : ⇑(W.compLp (angularTail 0 u)) =ᵐ[μ] fun x => W (u x) := by
    rw [ht]
    exact W.coeFn_compLp u
  filter_upwards [read] with x hx
  exact (Complex.coe_smul (ψ ‖x‖) (W.compLp (angularTail 0 u) x)).trans
    (congrArg (fun z : H => ψ ‖x‖ • z) hx)

/-- The identification uses only the equality seen by W. For a cut
shift the shift cutoff need be flat only on the support of W. -/
theorem physical_local_first_graph [TopologicalSpace.SeparableSpace F]
    (G : AngularChartDomain F Q H 3) (W : G.Mask) (ψ : ℝ → ℝ)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) (meas : Measurable ψ)
    (unit : ∀ r, |ψ r| ≤ 1) {δ E : ℝ} (hδ : 0 < δ)
    (q : ℕ → Lp F 2 μ) (wide : ∀ m, PhysicalRootSection G W ψ (q m) 0 0 δ E)
    (plain : ℕ → Lp H 2 μ) (v : Lp H 2 μ) (lim : WeakTo plain v)
    (flat : ∀ m, ∀ᵐ x ∂μ, W.value (G.kinetic (q m x)) = W.value (plain m x)) :
    ∃ Z : Lp F 2 μ, ‖Z‖ ^ 2 ≤ E ∧
      ∀ᵐ x ∂μ, (G.kinetic.compLp Z) x = ψ ‖x‖ • W.value (v x) := by
  choose z bound read using fun m =>
    wider_base_graph_mass G W ψ (q m) norming hψ hδ (wide m)
  have ms (m : ℕ) := memLp_localizedTail 0 (plain m) W.value ψ meas unit
  have mv := memLp_localizedTail 0 v W.value ψ meas unit
  have weak := weakTo_localizedTail lim 0 W.value ψ meas unit ms mv
  have eq (m : ℕ) : G.kinetic.compLp (z m) = (ms m).toLp _ := by
    apply Lp.ext
    filter_upwards [read m, flat m, (ms m).coeFn_toLp, local_zero_tail (plain m) W.value ψ]
      with x hr hf hs ht
    rw [hr, hf, hs, ht]
  obtain ⟨Z, kin, bd, _⟩ := physical_root_graph_limit G.kinetic z bound
    (fun m => (ms m).toLp _) eq (mv.toLp _) ⟨id, strictMono_id, weak⟩
  refine ⟨Z, ?_, ?_⟩
  · have hE : 0 ≤ E := (sq_nonneg _).trans (bound 0)
    exact (pow_le_pow_left₀ (norm_nonneg _) bd 2).trans_eq (Real.sq_sqrt hE)
  · rw [kin]
    exact mv.coeFn_toLp.trans (local_zero_tail v W.value ψ)

end ThermalCrystals.Ground.ColumnEngine
