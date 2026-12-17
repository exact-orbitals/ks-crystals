import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientCap
import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders

/-! One bound for the three physical inputs of the first quotient
step. All three use the same column family, cutoffs and regularizer. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

/-- Choose this bound before the cell, chart, shift and regularizer. -/
def physicalFirstCap (E Bd α : ℝ) (m₀ : ℕ) : ℝ :=
  max E (max (Bd * (((m₀ : ℝ) + 3) * E)) ((Bd + α) * E))

theorem physicalFirstCap_nonneg {E : ℝ} (hE : 0 ≤ E) (Bd α : ℝ) (m₀ : ℕ) :
    0 ≤ physicalFirstCap E Bd α m₀ :=
  hE.trans (le_max_left _ _)

def PhysicalFirstPayments {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3)
    (J : ℕ → G.Mask) (J₂ : ℕ → F →L[ℂ] F) (χ : ℕ → ℝ → ℝ)
    (col : List ConormalGenerator → Lp F 2 μ) (q : Lp (Lp K 2 μ) 2 μ)
    (j₀ m₀ N : ℕ) (ε δ M : ℝ) : Prop :=
    (∀ j ≤ 2*N+2, Pays (fun a => χ (j+1) a * angularWeight 0 δ a)
      (J (j+1)).value (angularTail 0 q) M) ∧
    (∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 → ∀ s ∈ ySources w,
        yMass (J₂ j) (χ j) (st.lemA ε) δ ε st.lemK (col s.column) ≤ M) ∧
    ∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      driftMass (J₂ j) ((J (j+1)).value.comp G.kinetic) (χ j) (st.lemA ε) δ st.lemK (col w) ≤ M

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The base quotient uses j+2 and both source payments use j+1.
The drift payment includes the same wider value map as the paid row. -/
theorem physical_first_caps (G : AngularChartDomain F Q (Lp K 2 μ) 3)
    (J : ℕ → G.Mask) (J₂ : ℕ → F →L[ℂ] F) {χ : ℕ → ℝ → ℝ}
    {top : ℕ} {r c : ℝ} (cuts : PhysicalRootCutoffs top r c χ)
    (col : List ConormalGenerator → Lp F 2 μ) {j₀ m₀ N : ℕ} {ε δ E Bd α : ℝ}
    (i : Fin 3) (t : ℝ) (q : Lp (Lp K 2 μ) 2 μ)
    (hplain : q = (yQuot i t).compLp (G.kinetic.compLp (col [])))
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (plain : ∀ z : Lp F 2 μ, ∫ x, ‖yQuot i t ((G.kinetic.compLp z) x)‖ ^ 2 ≤ ‖z‖ ^ 2)
    (gate : ∀ j v, ‖(J j).value (yQuot i t v)‖ ≤ ‖yQuot i t ((J (j+1)).value v)‖)
    (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ) (hE : 0 ≤ E) (hBd : 0 ≤ Bd)
    (embed : ‖G.embed‖ ^ 2 ≤ α)
    (dom : ∀ j ≤ 2*N+2, ∀ a f, ‖χ j a • J₂ j f‖ ^ 2 ≤
      Bd * ‖χ (j+1) a • (J (j+1)).full f‖ ^ 2)
    (root : PhysicalWiderRoot G J χ col j₀ m₀ (N+1) ε δ E) :
    let M := physicalFirstCap E Bd α m₀
    PhysicalFirstPayments G J J₂ χ col q j₀ m₀ N ε δ M := by
  intro M
  unfold PhysicalFirstPayments
  have hχ : ∀ j, MemLp (fun x : Phys => χ j ‖x‖) ⊤ μ := fun j =>
    (cuts.smooth j).continuous.memLp_top_of_hasCompactSupport (cuts.compact j) μ
  have cap := physical_wider_quotient_caps G J χ col (N := N) i t q hplain norming
    plain gate hχ cuts.nest hδ root
  have short : PhysicalWiderRoot G J χ col j₀ m₀ N ε δ E :=
    fun j hj => root j (by omega)
  have sources := physical_wider_source_caps G J χ col hε he hδ hE hBd embed norming J₂
    cuts.meas hχ cuts.nest dom short
  refine ⟨?_, ?_, ?_⟩
  · intro j hj f B hB f0 fm bound
    exact (cap j hj f B hB f0 fm bound).trans (mul_le_mul_of_nonneg_left
      (show E ≤ M from le_max_left _ _) hB)
  · intro j hj w st hw hs s mem
    exact ((sources j hj w st hw hs).1 s mem).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro j hj w st hw hs
    exact (sources j hj w st hw hs).2.trans
      ((le_max_right _ _).trans (le_max_right _ _))

end ThermalCrystals.Ground.ColumnEngine
