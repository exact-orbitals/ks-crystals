module

public import ThermalCrystals.Ground.OneHoleJetRowEquation
public import ThermalCrystals.Ground.OneHoleResidualSourceForms

/-! # Spectator kinetic action on the masked one-hole column

The derivative in the commutator is taken before slicing. The tag frequency
drops out of its symbol, so the sliced derivative has exactly the multiplier
used in the sector product rule.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier Transport ColumnRegularity

private theorem residual_slice_symbol {N n : ℕ} (S : Lattice) (hN : N = n + 1)
    {u : SpaceSpinL2 S N} (hu : sectorMemH2 S u) (i : Fin n) (j : Fin 3) :
    ∀ᵐ y ∂cellMeasure S, ∀ σ s m,
      sectorCoeff S (tagSlice S hN (hardySectorGradient S u (Fin.cast hN.symm i.succ) j)
        (y, σ)) s m = sectorGradFactor S i j m * sectorCoeff S (tagSlice S hN u (y, σ)) s m := by
  apply ae_sectorCoeff_tagSlice S hN (sectorGradFactor S i j)
  intro σ k s m
  rw [sectorCoeff_hardySectorGradient S u hu.memH1]
  subst N
  simp [sectorGradFactor, tagJoinTuple]

private theorem residual_weighted_slice {S : Lattice} {n : ℕ} (i : Fin n) (j : Fin 3)
    {u v : SpaceSpinL2 S n} {a : ℂ} (hu : sectorMemH2 S (a • u))
    (hv : ∀ s m, sectorCoeff S v s m = sectorGradFactor S i j m * sectorCoeff S u s m) :
    a • v = WeightedDerivatives.first S (a • u) i j := by
  change a • v = hardySectorGradient S (a • u) i j
  apply sector_ext_coeff S
  intro s m
  have mul (w : SpaceSpinL2 S n) : sectorCoeff S (a • w) s m = a * sectorCoeff S w s m :=
    inner_smul_right _ _ _
  rw [sectorCoeff_hardySectorGradient S _ hu.memH1, mul, mul, hv, mul_left_comm]

theorem residual_slice_correction {S : Lattice} {n : ℕ} {g : SmoothMultiplier.Rep n}
    (D : Derivatives S g) (F : ColumnSpace S n) (G : Fin n → Fin 3 → ColumnSpace S n)
    (a : ℕ) (σ : Fin 2) (hG : ∀ i j,
      columnSlice (G i j) a σ = WeightedDerivatives.first S (columnSlice F a σ) i j) :
    columnSlice (∑ i, ∑ j, (columnMult S (D.d i j) (G i j) +
      (1 / 2 : ℝ) • columnMult S (D.dd i j) F)) a σ =
        -SmoothMultiplier.correction S D (columnSlice F a σ) := by
  have sum {ι : Type} [Fintype ι] (f : ι → ColumnSpace S n) :
      columnSlice (∑ i, f i) a σ = ∑ i, columnSlice (f i) a σ :=
    map_sum (oneHoleSliceCLM S n a σ) f Finset.univ
  rw [SmoothMultiplier.correction, ← neg_smul, neg_neg]
  simp only [sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have half (u : ColumnSpace S n) :
      columnSlice ((1 / 2 : ℝ) • u) a σ = (1 / 2 : ℂ) • columnSlice u a σ := by
    have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    rw [← smul_one_smul ℂ (1 / 2 : ℝ) u, Complex.real_smul, mul_one, hc, columnSlice_smul_complex]
  rw [oneHoleSlice_add, half, columnSlice_columnMult, columnSlice_columnMult,
    hG i j, smul_add, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, add_comm]

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l
local notation "hN" => particles_succ M hl

/-- The ensemble weight and the spectator derivative commute with the same tag slice. -/
theorem ae_oneHoleResidual_slice_gradient (E : GroundCell M l hl) (i : Fin n) (j : Fin 3) :
    ∀ᵐ y ∂cellMeasure S, ∀ a σ,
      columnSlice (E.levelColumn (fun k =>
        hardySectorGradient S (E.cell.ψ k) (Fin.cast (particles_succ M hl).symm i.succ) j) y) a σ =
      WeightedDerivatives.first S (columnSlice (E.column y) a σ) i j := by
  let d := fun k => hardySectorGradient S (E.cell.ψ k) (Fin.cast (particles_succ M hl).symm i.succ) j
  have hd : ∀ᵐ y ∂cellMeasure S, ∀ a σ s m,
      sectorCoeff S (tagSlice S hN (d a) (y, σ)) s m =
        sectorGradFactor S i j m * sectorCoeff S (tagSlice S hN (E.cell.ψ a) (y, σ)) s m :=
    ae_all_iff.2 fun a => residual_slice_symbol S hN (E.cell.graph a) i j
  filter_upwards [E.ae_columnSlice_levelColumn d, E.ae_columnSlice_levelColumn E.cell.ψ,
    E.ae_columnSlice_column, hd] with y dy fy ky hy a σ
  have hf : columnSlice (E.column y) a σ =
      (Real.sqrt (E.weight a * ((M.q * l ^ 3 : ℕ) : ℝ)) : ℂ) •
        tagSlice S hN (E.cell.ψ a) (y, σ) := fy a σ
  obtain ⟨h₂, _⟩ := (ky a σ).2
  rw [hf] at h₂
  change columnSlice (E.levelColumn d y) a σ = _
  rw [dy a σ, hf]
  exact residual_weighted_slice i j h₂ (hy a σ)

/-- The spectator kinetic product rule identifies the commutator of the smooth one-hole mask at the
reduced width. -/
theorem ae_oneHoleResidual_masked_kinetic (E : GroundCell M l hl) (c : Phys) (δ : ℝ) :
    let B := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
    ∀ᵐ x : Phys, ∀ a σ,
      ∃ h₂ : sectorMemH2 S (columnSlice (B (E.chartColumn c x)) a σ),
        sectorKinOp S (columnSlice (B (E.chartColumn c x)) a σ) h₂ =
          columnSlice (B (E.restKinColumn (reducePosition S (c + x)))) a σ -
          columnSlice (oneHoleResidualCommutatorColumn E c δ x) a σ := by
  intro B
  let D := oneHoleSmoothDerivatives S n (reducePosition S c) (δ / (l : ℝ))
  let G := fun (y : Cell) (i : Fin n) (j : Fin 3) =>
    E.levelColumn (fun k => hardySectorGradient S (E.cell.ψ k) (Fin.cast (particles_succ M hl).symm i.succ) j) y
  have grad : ∀ᵐ y ∂cellMeasure S, ∀ i j a σ,
      columnSlice (G y i j) a σ = WeightedDerivatives.first S (columnSlice (E.column y) a σ) i j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_oneHoleResidual_slice_gradient E i j
  filter_upwards [ae_chart_of_ae_cellMeasure E.ae_columnSlice_column c,
    ae_chart_of_ae_cellMeasure grad c] with x hx gx a σ
  let y := reducePosition S (c + x)
  have hrest : ∃ h : sectorMemH2 S (columnSlice (E.chartColumn c x) a σ),
      sectorKinOp S (columnSlice (E.chartColumn c x) a σ) h =
        columnSlice (E.restKinColumn y) a σ := (hx a σ).2
  have hc : columnSlice (oneHoleResidualCommutatorColumn E c δ x) a σ =
      -SmoothMultiplier.correction S D (columnSlice (E.chartColumn c x) a σ) :=
    residual_slice_correction D (E.chartColumn c x) (G y) a σ (fun i j => gx i j a σ)
  obtain ⟨h, hr⟩ := hrest
  dsimp only [B]
  rw [oneHoleSmoothMask_slice, oneHoleSmoothMask_slice]
  obtain ⟨h₂, he⟩ := SmoothMultiplier.graph_mult S D _ h
  exact ⟨h₂, he.trans (by rw [hr, hc, sub_neg_eq_add])⟩

end

end ThermalCrystals.Ground
