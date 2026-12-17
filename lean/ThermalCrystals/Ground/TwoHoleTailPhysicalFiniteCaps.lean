import ThermalCrystals.Ground.TwoHoleTailPhysicalFirstCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondSuccessor
import ThermalCrystals.Ground.TwoHoleTailYQuotientColumns

/-! The second step is applied to the actual finite first quotient.
The output gate only needs agreement with the plain quotient after
the gate is applied. No unmasked second graph limit enters this step. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

private theorem pays_cut_at_gate {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W L D : H →L[ℂ] H) (v : Lp H 2 μ) (wide : ℝ → ℝ) {X : ℝ}
    (agree : ∀ u, W (L u) = W (D u))
    (paid : Pays wide W (angularTail 0 (D.compLp v)) X) :
    Pays wide W (angularTail 0 (L.compLp v)) X := by
  have zero (z : Lp H 2 μ) : angularTail 0 z = z := by simp [angularTail]
  rw [zero] at paid ⊢
  intro f B hB hf hm bound
  apply paid f B hB hf hm
  filter_upwards [bound, L.coeFn_compLp v, D.coeFn_compLp v] with x hx hl hd
  rw [hl, agree] at hx
  rw [hd]
  exact hx

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Take Ci to be the first quotient at the current inner step. Use
physical_inner_cut_read for agree and physical_first_wider_sections
with reserve N+1 for root. The first two conclusions pay the base and
the retained j-kernel. The third pays the j-drift mass separately. -/
theorem physical_finite_second_caps (G : AngularChartDomain F Q (Lp K 2 μ) 3)
    (J : ℕ → G.Mask) (J₂ : ℕ → F →L[ℂ] F) {χ : ℕ → ℝ → ℝ}
    {top : ℕ} {r c : ℝ} (cuts : PhysicalRootCutoffs top r c χ)
    {Ncol : ℕ} (Ci : ConormalChartColumns G.kinetic Ncol)
    {j₀ m₀ N : ℕ} {ε δ E Bd α : ℝ} (i : Fin 3) (t : ℝ)
    (S : F →L[ℂ] F) (L : Lp K 2 μ →L[ℂ] Lp K 2 μ)
    (hS : ∀ f, G.kinetic (S f) = L (G.kinetic f))
    (agree : ∀ j ≤ 2*N+2, ∀ u, (J (j+1)).value (physicalCutOp L t u) =
      (J (j+1)).value (yQuot i t u))
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (plain : ∀ z : Lp F 2 μ, ∫ x, ‖yQuot i t ((G.kinetic.compLp z) x)‖ ^ 2 ≤ ‖z‖ ^ 2)
    (gate : ∀ j v, ‖(J j).value (yQuot i t v)‖ ≤ ‖yQuot i t ((J (j+1)).value v)‖)
    (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ) (hE : 0 ≤ E) (hBd : 0 ≤ Bd)
    (embed : ‖G.embed‖ ^ 2 ≤ α)
    (dom : ∀ j ≤ 2*N+2, ∀ a f, ‖χ j a • J₂ j f‖ ^ 2 ≤
      Bd * ‖χ (j+1) a • (J (j+1)).full f‖ ^ 2)
    (root : PhysicalWiderRoot G J χ Ci.column j₀ m₀ (N+1) ε δ E) :
    let Cij := Ci.quotient t⁻¹ S L hS
    PhysicalFirstPayments G J J₂ χ Ci.column (G.kinetic.compLp (Cij.column []))
      j₀ m₀ N ε δ (physicalFirstCap E Bd α m₀) := by
  intro Cij
  let v := G.kinetic.compLp (Ci.column [])
  have paid := physical_first_caps G J J₂ cuts Ci.column (N := N) i t
    ((yQuot i t).compLp v) rfl norming plain gate hε he hδ hE hBd embed dom root
  refine ⟨?_, paid.2⟩
  intro j hj
  have read : G.kinetic.compLp (Cij.column []) = (physicalCutOp L t).compLp v := by
    unfold Cij
    rw [ConormalChartColumns.quotient_column, physical_kinetic_cut_read G.kinetic S L hS]
  rw [read]
  exact pays_cut_at_gate (J (j+1)).value (physicalCutOp L t) (yQuot i t) v _
    (agree j hj) (paid.1 j hj)

end ThermalCrystals.Ground.ColumnEngine
