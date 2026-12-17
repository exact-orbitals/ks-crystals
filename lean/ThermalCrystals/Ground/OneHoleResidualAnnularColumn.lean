import ThermalCrystals.Ground.OneHoleResidualSpectatorGraph
import ThermalCrystals.Ground.OneHoleFrozenForm

/-! # A column in the fixed-cell Kato graph from its kinetic action

A square-summable kinetic column controls multiplication by the frozen
potential, including all ensemble and tag-spin slices. The relative bound
here uses the Kato constant of the given cell.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GibbsNonvacuity
open private exists_oneHoleColumn_of_slices from ThermalCrystals.Ground.OneHoleFrozenForm

private theorem residual_quarter_sq {x y z b : ℝ} (hx : 0 ≤ x)
    (h : x ≤ 1 / 4 * y + b * z) :
    x ^ 2 ≤ 1 / 8 * y ^ 2 + (2 * b ^ 2) * z ^ 2 := by
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  nlinarith only [sq_nonneg (y / 4 - b * z)]

theorem oneHoleResidual_graph_of_kinetic {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e : ℝ) (u v : ColumnSpace S n)
    (kin : ∀ a σ, ∃ h : sectorMemH2 S (columnSlice u a σ),
      sectorKinOp S (columnSlice u a σ) h = columnSlice v a σ) :
    ∃ w : ColumnSpace S n,
      (⇑w =ᵐ[columnMeasure S n] fun p => (V p.2.2 : ℂ) * u p) ∧
      ‖w‖ ^ 2 ≤ 1 / 8 * ‖v‖ ^ 2 + (2 * K.b ^ 2) * ‖u‖ ^ 2 ∧
      (u, v + w - (e : ℂ) • u) ∈ oneHoleSpectatorColumnGraph K e := by
  let h₂ (a : ℕ) (σ : Fin 2) := (kin a σ).choose
  let f (a : ℕ) (σ : Fin 2) :=
    potMul V (columnSlice u a σ) (K.memLp _ (h₂ a σ))
  have bound (a : ℕ) : (∑ σ : Fin 2, ‖f a σ‖ ^ 2) ≤
      1 / 8 * (∑ σ : Fin 2, ‖columnSlice v a σ‖ ^ 2) +
      (2 * K.b ^ 2) * (∑ σ : Fin 2, ‖columnSlice u a σ‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => residual_quarter_sq (norm_nonneg _) ?_
    have he : sectorKinOp S (columnSlice u a σ) (h₂ a σ) = columnSlice v a σ :=
      (kin a σ).choose_spec
    rw [← he]
    exact K.bound _ (h₂ a σ)
  have major := ((hasSum_norm_sq_columnSlice v).mul_left (1 / 8 : ℝ)).add
    ((hasSum_norm_sq_columnSlice u).mul_left (2 * K.b ^ 2))
  have hs : Summable fun a => ∑ σ : Fin 2, ‖f a σ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      bound major.summable
  obtain ⟨w, hw⟩ := exists_oneHoleColumn_of_slices f hs
  refine ⟨w, ?_, ?_, ?_⟩
  · apply ae_columnMeasure_iff.mpr
    intro a σ
    filter_upwards [columnSlice_ae u a σ, columnSlice_ae w a σ,
      potMul_ae (columnSlice u a σ) (K.memLp _ (h₂ a σ))] with q hu hv hp
    change w (a, σ, q) = (V q : ℂ) * u (a, σ, q)
    rw [← hv, hw, ← hu]
    exact hp
  · refine hasSum_le (fun a => ?_) (hasSum_norm_sq_columnSlice w) major
    simp only [hw]
    exact bound a
  · apply (mem_oneHoleSpectatorColumnGraph_iff K e _ _).mpr
    intro a σ
    refine ⟨h₂ a σ, ?_⟩
    have sub (p q : ColumnSpace S n) :
        columnSlice (p - q) a σ = columnSlice p a σ - columnSlice q a σ :=
      (oneHoleSliceCLM S n a σ).map_sub p q
    have he : sectorKinOp S (columnSlice u a σ) (h₂ a σ) = columnSlice v a σ :=
      (kin a σ).choose_spec
    change columnSlice (v + w - (e : ℂ) • u) a σ =
      sectorKinOp S (columnSlice u a σ) (h₂ a σ) + f a σ - (e : ℂ) • columnSlice u a σ
    rw [sub, oneHoleSlice_add, oneHoleSlice_smul, hw, he]

end ThermalCrystals.Ground
