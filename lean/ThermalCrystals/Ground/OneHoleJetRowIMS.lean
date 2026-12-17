import ThermalCrystals.Ground.OneHoleJetRowJets
import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-! # Gate localization of the one-hole regular form

A real spectator gate with continuous first derivatives localizes the one-hole regular form:
the form of the gated vector equals the form against the doubly gated vector plus the
gradient energy of the gate. The kinetic part is the sector identity
`GateKinetic.FirstDerivatives.ims`, summed over the slices of the column. The potential part
is a real multiplication operator, so it commutes with the gate.

Since the gate commutes with the potential at every displacement, the displacement
increment of the regular form commutes with the gate. A gate multiplies column vectors with
norm at most its supremum.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

/-! ## Norm bound for a gate -/

/-- A gate multiplies column vectors with norm at most its supremum. -/
theorem norm_columnMult_le {S : Lattice} {n : ℕ} (h : Rep n) (v : ColumnSpace S n) :
    ‖columnMult S h v‖ ≤ ‖h‖ * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae h v] with p hp
  rw [hp, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm p.2.2) (norm_nonneg _)

/-! ## The kinetic pair -/

/-- **Gate IMS for the one-hole kinetic pair.** -/
theorem re_oneHoleKineticPair_gate_ims {S : Lattice} {n : ℕ} {c_cell : Cell} {δ : ℝ}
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

/-- A real gate moves across a real potential pairing. -/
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

/-- Moving the gate across the regular pair changes it only through the kinetic pair, by an
amount independent of the displacement and the charge. -/
theorem oneHoleRegularFormPair_gate_sub_kinetic (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x : Phys) (gate : Rep n_spec) (u w : ColumnSpace S n_spec) :
    E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate u)) w -
        E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate u) (columnMult S gate w) =
      oneHoleKineticPair (columnMult S gate (columnMult S gate u)) w -
        oneHoleKineticPair (columnMult S gate u) (columnMult S gate w) := by
  unfold oneHoleRegularFormPair
  rw [integral_potential_columnMult (fun p => E.oneHoleRegularPotential g c_cell Z x p.2.2)]
  ring

/-- **Gate IMS for the one-hole regular pair**, at every displacement and charge. -/
theorem oneHoleRegularFormPair_gate_ims (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (δ Z : ℝ) (x : Phys) {gate : Rep n_spec}
    (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n_spec)) q, gate (q ∘ π) = gate q)
    {v : ColumnSpace S n_spec} (hv : OneHoleFormDomain c_cell δ v) :
    (E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate v) (columnMult S gate v)).re =
      (E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate v)) v).re +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) v‖ ^ 2 := by
  have hk := re_oneHoleKineticPair_gate_ims d sym hv
  have hp := integral_potential_columnMult
    (fun p => E.oneHoleRegularPotential g c_cell Z x p.2.2) gate v v
  unfold oneHoleRegularFormPair
  rw [Complex.add_re, Complex.add_re, hk, hp]
  ring

/-- The increment of the regular pair between two displacements commutes with the gate, for
all column vectors. -/
theorem oneHoleRegularFormPair_sub_gate' (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x y : Phys) (gate : Rep n_spec) (u w : ColumnSpace S n_spec) :
    E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate (columnMult S gate u)) w -
        E.oneHoleRegularFormPair g c_cell Z y (columnMult S gate (columnMult S gate u)) w =
      E.oneHoleRegularFormPair g c_cell Z x (columnMult S gate u) (columnMult S gate w) -
        E.oneHoleRegularFormPair g c_cell Z y (columnMult S gate u) (columnMult S gate w) := by
  have hx := E.oneHoleRegularFormPair_gate_sub_kinetic g c_cell Z x gate u w
  have hy := E.oneHoleRegularFormPair_gate_sub_kinetic g c_cell Z y gate u w
  linear_combination hx - hy

end GroundCell

end ThermalCrystals.Ground
