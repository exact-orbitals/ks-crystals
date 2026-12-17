import ThermalCrystals.Ground.TwoHoleTailPhysicalWeightedFirst
import ThermalCrystals.Ground.TwoHoleTailPhysicalMixedDriftTest
import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondSuccessor
import ThermalCrystals.Ground.TwoHoleTailYQuotientColumns

/-! Read the three wider derivatives from the actual first quotients
at the same root word, angular slot and regularizer. The first-step
sequence is common, but compactness need not use one subsequence. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

/-- Use chart_yQuot_weakTo_full for weak and physical_inner_cut_read
for agree. The input sections are on the literal finite family, with
reserve N+1 as used by physical_finite_second_caps. -/
theorem physical_three_wider_reads (G : AngularChartDomain F Q H 3)
    {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (step : ℕ → ℝ)
    (S : Fin 3 → ℕ → F →L[ℂ] F) (L : Fin 3 → ℕ → H →L[ℂ] H)
    (image : ∀ i m f, G.kinetic (S i m f) = L i m (G.kinetic f))
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    {j₀ m₀ N : ℕ} {ε δ E₁ : ℝ} (hδ : 0 < δ)
    (wide : ∀ i m, PhysicalWiderRoot G J χ
      (Cr.quotient (step m)⁻¹ (S i m) (L i m) (image i m)).column j₀ m₀ (N+1) ε δ E₁)
    (j : ℕ) (hj : j ≤ 2*N+2) (w : List ConormalGenerator) (hw : w.length ≤ j₀)
    (st : ConormalStage) (hs : st.slot ≤ m₀+2) (ha : 0 ≤ st.lemA ε)
    (mem : MemLp (fun x : Phys => χ (j+1) ‖x‖) ⊤ μ)
    (meas : Measurable (χ (j+1))) (unit : ∀ r, |χ (j+1) r| ≤ 1)
    (W : K →L[ℂ] K) (σ : Phys → ℝ)
    (read : ∀ v, ∀ᵐ z ∂μ, (J (j+1)).value v z = σ z • W (v z))
    (agree : ∀ i m v, (J (j+1)).value (physicalCutOp (L i m) (step m) v) =
      (J (j+1)).value (yQuot i (step m) v))
    (weak : ∀ i, WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp (Cr.column w)))
      ((G.dy i).compLp (Cr.column w))) :
    ∃ V : Fin 3 → Lp F 2 μ, (∀ i, ‖V i‖^2 ≤ E₁) ∧ ∀ᵐ x ∂μ, ∀ i, ∀ᵐ z ∂μ,
      G.kinetic (V i x) z = (angularWeight (st.lemA ε) δ ‖x‖ * χ (j+1) ‖x‖) •
        (σ z • W (G.dy i (angularTail st.lemK (Cr.column w) x) z)) := by
  let q := fun i m => (Cr.quotient (step m)⁻¹ (S i m) (L i m) (image i m)).column w
  let v := G.kinetic.compLp (Cr.column w)
  have flat (i : Fin 3) (m : ℕ) : ∀ᵐ x ∂μ, (J (j+1)).value (G.kinetic (q i m x)) =
      (J (j+1)).value (((yQuot i (step m)).compLp v) x) := by
    have eq : G.kinetic.compLp (q i m) = (physicalCutOp (L i m) (step m)).compLp v := by
      unfold q
      rw [ConormalChartColumns.quotient_column,
        physical_kinetic_cut_read G.kinetic (S i m) (L i m) (image i m)]
    filter_upwards [G.kinetic.coeFn_compLp (q i m), (physicalCutOp (L i m) (step m)).coeFn_compLp v,
      (yQuot i (step m)).coeFn_compLp v] with x he hc hp
    have got : G.kinetic (q i m x) = physicalCutOp (L i m) (step m) (v x) := by
      rw [eq] at he
      exact he.symm.trans hc
    rw [got, hp, agree]
  have each (i : Fin 3) := physical_weighted_first_graph G (J (j+1)) (χ (j+1))
    norming mem meas unit (k := st.lemK) (E := E₁) ha hδ (q i) (fun m => wide i m j (by omega) w st hw hs)
    _ _ (weak i) (flat i)
  choose V bound reads using each
  refine ⟨V, bound, ?_⟩
  exact physical_wider_tail_slices G.kinetic G.dy (J (j+1)).value W σ read
    (Cr.column w) st.lemK (fun r => angularWeight (st.lemA ε) δ r * χ (j+1) r) V reads

end ThermalCrystals.Ground.ColumnEngine
