import ThermalCrystals.Ground.OneHoleResidualLocalGradient
import ThermalCrystals.Ground.OneHoleTraceMoments

/-! # The trace commutator at two physical widths

The first derivative is charged on the specified window at the wider
trace. The slim jet supplies the diagonal term by its translated count
moment of order two.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport
open private exists_oneHoleColumn_of_slices from ThermalCrystals.Ground.OneHoleFrozenForm

private theorem column_of_slice_bound {L : Lattice} {m : ℕ}
    (f : ℕ → Fin 2 → SpaceSpinL2 L m) {B : ℝ} (hb : 0 ≤ B)
    (bound : (∑' a : ℕ, ∑ σ : Fin 2, ‖f a σ‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    ∃ v : ColumnSpace L m, (∀ a σ, columnSlice v a σ = f a σ) ∧ ‖v‖ ≤ Real.sqrt B := by
  have h : (∑' a : ℕ, ENNReal.ofReal (∑ σ : Fin 2, ‖f a σ‖ ^ 2)) ≤ ENNReal.ofReal B := by
    simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact bound
  have hs := ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hs
  obtain ⟨v, hv⟩ := exists_oneHoleColumn_of_slices f hs
  refine ⟨v, hv, Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff hb).mp ?_)⟩
  rw [← (hasSum_norm_sq_columnSlice v).tsum_eq]
  simp only [hv]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hs]
  exact h

def gradientSlice {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m)
    (a : ℕ) (σ : Fin 2) : SpaceSpinL2 L m :=
  let D := oneHoleSmoothFirstDerivatives L m z d
  ∑ i, ∑ j, GateKinetic.mult L (D.d i j)
    (hardySectorGradient L (columnSlice v a σ) i j)

def diagonal {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m) :
    ColumnSpace L m :=
  let D := oneHoleSmoothDerivatives L m z d
  ∑ i, ∑ j, columnMult L (D.dd i j) v

/-- The input to these two operators is the width-δ/4 trace. Their
derivatives are those of the width-δ mask. -/
def commutatorSlice {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ) (v : ColumnSpace L m)
    (a : ℕ) (σ : Fin 2) : SpaceSpinL2 L m :=
  gradientSlice z d v a σ + (1/2 : ℝ) • columnSlice (diagonal z d v) a σ

private theorem assemble_column {L : Lattice} {m : ℕ} (z : Cell) (d : ℝ)
    (v : ColumnSpace L m) {B D : ℝ} (hb : 0 ≤ B)
    (hg : (∑' a : ℕ, ∑ σ : Fin 2, ‖gradientSlice z d v a σ‖ₑ ^ 2) ≤ ENNReal.ofReal B)
    (hd : ‖diagonal z d v‖ ^ 2 ≤ D) :
    ∃ w : ColumnSpace L m, (∀ a σ, columnSlice w a σ = commutatorSlice z d v a σ) ∧
      ‖w‖ ≤ Real.sqrt B + 1/2 * Real.sqrt D := by
  obtain ⟨u, hu, hnorm⟩ := column_of_slice_bound _ hb hg
  refine ⟨u + (1/2 : ℝ) • diagonal z d v, ?_, (norm_add_le _ _).trans (add_le_add hnorm ?_)⟩
  · intro a σ
    unfold commutatorSlice
    have half : columnSlice ((1/2 : ℝ) • diagonal z d v) a σ =
        (1/2 : ℝ) • columnSlice (diagonal z d v) a σ :=
      (oneHoleSliceCLM L m a σ).map_smul_of_tower (1/2 : ℝ) (diagonal z d v)
    rw [oneHoleSlice_add, hu a σ, half]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hd) (by norm_num)

/-- The uniform cap is fixed before the cell and the harmonic component.
Only the localized kinetic estimate is additional to the slim jet. -/
theorem trace_commutator (hJet : oneHole_trace_jet_statement)
    (hLocal : oneHole_uniform_residual_local_kinetic_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ (A : ℝ) (L₀ : ℕ), 0 ≤ A ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
        let S := Λ.supercell l hl
        let v := oneHoleMaskedTrace E c Z (δ/4) k a
        ∃ w : ColumnSpace S (spectators M l),
          (∀ j σ, columnSlice w j σ = commutatorSlice (cellPoint S c) (δ/(l : ℝ)) v j σ) ∧
          ‖w‖ ≤ A := by
  obtain ⟨G, hG, grad⟩ := oneHole_residual_mask_gradient_budget_bound (Λ := Λ) c hδ
  obtain ⟨r, D, hr, _, diag⟩ := oneHole_residual_laplacian_column_bound (Λ := Λ) c hδ
  obtain ⟨K, LK, hK, kin⟩ := hLocal M c ρ_c Z δ hc hδ k
  obtain ⟨B, LB, hB, mass⟩ := oneHole_uniform_trace_count_moments_of_slim_jet hJet
    M c ρ_c Z (δ/4) hc (by positivity) k r hr 1
  refine ⟨Real.sqrt (G*K) + 1/2 * Real.sqrt (D^2*B), max LK LB, by positivity, ?_⟩
  intro l hl hL E a S v
  refine assemble_column (cellPoint S c) (δ/(l : ℝ)) v (D := D^2*B) (mul_nonneg hG hK) ?_ ?_
  · rw [ENNReal.ofReal_mul hG]
    exact (grad l hl (spectators M l) v).trans
      (mul_le_mul_of_nonneg_left (kin l hl (le_of_max_le_left hL) E a) bot_le)
  · exact (diag l hl (spectators M l) v).trans
      (mul_le_mul_of_nonneg_left (mass l hl (le_of_max_le_right hL) E a c) (sq_nonneg _))

end ThermalCrystals.Ground.AnnularResidual
