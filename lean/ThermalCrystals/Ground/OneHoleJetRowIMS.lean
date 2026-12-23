module

public import ThermalCrystals.Ground.OneHoleJetRowJets
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-! A real spectator multiplier satisfies the localization identity for the one-hole regular form
and commutes with its displacement increment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier

/-! ## Multiplier norm -/

/-- A multiplier acts on column vectors with norm at most its supremum. -/
theorem norm_columnMult_le {S : Lattice} {n : ℕ} (h : Rep n) (v : ColumnSpace S n) :
    ‖columnMult S h v‖ ≤ ‖h‖ * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae h v] with p hp
  rw [hp, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm p.2.2) (norm_nonneg _)

/-! ## The kinetic pair -/

/-- The localization identity for the one-hole kinetic pair. -/
theorem re_oneHoleKineticPair_cutoff_ims {S : Lattice} {n : ℕ} {c_cell : Cell} {δ : ℝ}
    {gate : Rep n} (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, gate (q ∘ π) = gate q)
    {v : ColumnSpace S n} (hv : OneHoleFormDomain c_cell δ v) :
    (oneHoleKineticPair (columnMult S gate v) (columnMult S gate v)).re =
      (oneHoleKineticPair (columnMult S gate (columnMult S gate v)) v).re +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) v‖ ^ 2 := by
  have hu := hv.mult d sym
  have hw := hu.mult d sym
  have ha := Complex.reCLM.hasSum (oneHoleKineticPair_summable hu hu).hasSum
  have hb := Complex.reCLM.hasSum (oneHoleKineticPair_summable hw hv).hasSum
  have hc : HasSum (fun k => ∑ i, ∑ j, ∑ σ : Fin 2,
      ‖mult S (d.d i j) (columnSlice v k σ)‖ ^ 2)
      (∑ i, ∑ j, ‖columnMult S (d.d i j) v‖ ^ 2) := by
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
    simpa only [columnSlice_columnMult] using
      hasSum_norm_sq_columnSlice (columnMult S (d.d i j) v)
  have key (k : ℕ) :
      Complex.reCLM (∑ σ : Fin 2, sectorKin S (columnSlice (columnMult S gate v) k σ)
        (columnSlice (columnMult S gate v) k σ)) =
      Complex.reCLM (∑ σ : Fin 2, sectorKin S
          (columnSlice (columnMult S gate (columnMult S gate v)) k σ) (columnSlice v k σ)) +
        (1/2 : ℝ) * ∑ i, ∑ j, ∑ σ : Fin 2, ‖mult S (d.d i j) (columnSlice v k σ)‖ ^ 2 := by
    simp only [Complex.reCLM_apply, Complex.re_sum, columnSlice_columnMult]
    have row (σ : Fin 2) := d.ims (columnSlice v k σ) (hv.memH1 k σ)
    have flip (σ : Fin 2) : (sectorKin S (mult S gate (mult S gate (columnSlice v k σ)))
        (columnSlice v k σ)).re =
        (sectorKin S (columnSlice v k σ) (mult S gate (mult S gate (columnSlice v k σ)))).re := by
      rw [← sectorKin_conj S (columnSlice v k σ), Complex.conj_re]
    simp only [row, flip, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  unfold oneHoleKineticPair
  exact ha.unique ((hb.add (hc.mul_left (1/2 : ℝ))).congr_fun fun k => key k)

/-! ## The potential pairing -/

/-- Real spectator multiplication commutes with the potential pairing. -/
theorem integral_potential_columnMult {S : Lattice} {n : ℕ} (V : ColumnIndex n → ℝ)
    (gate : Rep n) (u w : ColumnSpace S n) :
    ∫ p, (V p : ℂ) * (conj (columnMult S gate (columnMult S gate u) p) * w p) ∂columnMeasure S n =
      ∫ p, (V p : ℂ) * (conj (columnMult S gate u p) * columnMult S gate w p)
        ∂columnMeasure S n := by
  refine integral_congr_ae ?_
  filter_upwards [columnMult_ae gate (columnMult S gate u), columnMult_ae gate u,
    columnMult_ae gate w] with p h1 h2 h3
  rw [h1, h2, h3, map_mul, map_mul, Complex.conj_ofReal]
  ring

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

/-- Moving a spectator multiplier across the regular pair changes only the kinetic pairing,
independently of the displacement and charge. -/
theorem oneHoleRegularFormPair_cutoff_sub_kinetic (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x : Phys) (gate : Rep n_spec) (u w : ColumnSpace S n_spec) :
    E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate u)) w -
        E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate u) (columnMult S gate w) =
      oneHoleKineticPair (columnMult S gate (columnMult S gate u)) w -
        oneHoleKineticPair (columnMult S gate u) (columnMult S gate w) := by
  unfold oneHoleRegularFormPair
  rw [integral_potential_columnMult (fun p => E.oneHoleRegularPotential g c_cell Z x p.2.2)]
  ring

/-- The localization identity for the regular one-hole pair at every displacement and charge. -/
theorem oneHoleRegularFormPair_cutoff_ims (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (δ Z : ℝ) (x : Phys) {gate : Rep n_spec}
    (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n_spec)) q, gate (q ∘ π) = gate q)
    {v : ColumnSpace S n_spec} (hv : OneHoleFormDomain c_cell δ v) :
    (E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate v) (columnMult S gate v)).re =
      (E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate v)) v).re +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) v‖ ^ 2 := by
  have hk := re_oneHoleKineticPair_cutoff_ims d sym hv
  have hp := integral_potential_columnMult
    (fun p => E.oneHoleRegularPotential g c_cell Z x p.2.2) gate v v
  unfold oneHoleRegularFormPair
  rw [Complex.add_re, Complex.add_re, hk, hp]
  ring

/-- Spectator multiplication commutes with the displacement increment of the regular pair. -/
theorem oneHoleRegularFormPair_increment_mul (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x y : Phys) (gate : Rep n_spec) (u w : ColumnSpace S n_spec) :
    E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate u)) w -
        E.oneHoleRegularFormPair g c_cell Z y (columnMult S gate (columnMult S gate u)) w =
      E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate u) (columnMult S gate w) -
        E.oneHoleRegularFormPair g c_cell Z y (columnMult S gate u) (columnMult S gate w) := by
  have hx := E.oneHoleRegularFormPair_cutoff_sub_kinetic g c_cell Z x gate u w
  have hy := E.oneHoleRegularFormPair_cutoff_sub_kinetic g c_cell Z y gate u w
  linear_combination hx - hy

end GroundCell

end ThermalCrystals.Ground
