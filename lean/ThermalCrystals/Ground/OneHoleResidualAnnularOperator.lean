import ThermalCrystals.Ground.OneHoleResidualAnnularTrace
import ThermalCrystals.Ground.OneHoleResidualAnnularAction
import ThermalCrystals.Ground.OneHoleResidualAnnularKinetic

/-! # The actual one-hole commutator on the exterior graph -/

noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport
open private oneHole_ext_slices oneHoleJetProj from ThermalCrystals.Ground.OneHoleFrozenForm
open private residual_slice_correction from ThermalCrystals.Ground.OneHoleResidualAnnularKinetic

variable {S : Lattice} {n : ℕ}

theorem column_multiplier (S : Lattice) {n : ℕ} (g : GateKinetic.Rep n) :
    ∃ P : ColumnSpace S n →L[ℂ] ColumnSpace S n, ∀ u, P u = columnMult S g u := by
  obtain ⟨P, hp⟩ := lift_slices (GateKinetic.mult S g)
  refine ⟨P, fun u => ?_⟩
  apply oneHole_ext_slices
  intro a σ
  rw [hp, columnSlice_columnMult_eq]

private theorem slice_sum {ι : Type} [Fintype ι] (a : ℕ) (σ : Fin 2)
    (f : ι → ColumnSpace S n) :
    columnSlice (∑ i, f i) a σ = ∑ i, columnSlice (f i) a σ :=
  map_sum (oneHoleSliceCLM S n a σ) f Finset.univ

theorem commutatorSlice_eq (z : Cell) (d : ℝ) (u : ColumnSpace S n)
    (a : ℕ) (σ : Fin 2) :
    commutatorSlice z d u a σ =
      -correction S (oneHoleSmoothDerivatives S n z d) (columnSlice u a σ) := by
  unfold commutatorSlice gradientSlice diagonal
  rw [GateKinetic.correction, ← neg_smul, neg_neg]
  simp only [slice_sum, columnSlice_columnMult_eq, Finset.smul_sum,
    ← Finset.sum_add_distrib, oneHoleSmoothFirstDerivatives]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul,
    add_comm]
  congr 1
  have half : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [← smul_one_smul ℂ (1 / 2 : ℝ), Complex.real_smul, mul_one, half]

/-- The graph width can be smaller than the differentiated width. No uniform
bound on the graph operator norm is needed. -/
theorem commutator_operator (S : Lattice) (n : ℕ) (z : Cell) (w d : ℝ) :
    ∃ T : oneHoleExteriorGraph S n z w →L[ℂ] ColumnSpace S n,
      ∀ v a σ, columnSlice (T v) a σ =
        commutatorSlice z d (oneHoleExteriorEmbed S n z w v) a σ := by
  let D := oneHoleSmoothDerivatives S n z d
  let ev := fun o => (oneHoleJetProj S n o).comp (oneHoleExteriorGraph S n z w).subtypeL
  choose P hp using fun g : GateKinetic.Rep n => column_multiplier S g
  let T : oneHoleExteriorGraph S n z w →L[ℂ] ColumnSpace S n :=
    ∑ i, ∑ j, ((P (D.d i j)).comp (ev (some (i,j))) +
      ((1/2 : ℝ) : ℂ) • (P (D.dd i j)).comp (ev none))
  refine ⟨T, fun v a σ => ?_⟩
  have hv : T v = ∑ i, ∑ j, (columnMult S (D.d i j) (v.val (some (i,j))) +
      (1/2 : ℝ) • columnMult S (D.dd i j) (v.val none)) := by
    simp only [T, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hp,
      Complex.coe_smul]
    <;> rfl
  rw [hv, commutatorSlice_eq]
  exact residual_slice_correction D (v.val none) (fun i j => v.val (some (i,j))) a σ
    (fun i j => ((oneHoleExteriorGraph_slice v a σ).2 i j).symm)

end ThermalCrystals.Ground.AnnularResidual
