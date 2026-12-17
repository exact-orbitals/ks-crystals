import ThermalCrystals.Ground.OneHoleResidualAnnularSplit
import ThermalCrystals.Ground.FieldWeightedJetMaskAndEval
import ThermalCrystals.Ground.GroundLocalBudgetCover

/-! # The local forcing on test sectors with a buffered empty hole -/

noncomputable section

open MeasureTheory Filter Set

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport FieldWeightedJets
open private oneHoleFactorDeriv from ThermalCrystals.Ground.OneHoleFrozenForm
open private oneHoleFactorDeriv_zero_of_far from ThermalCrystals.Ground.OneHoleResidualLocalGradient
open private forall_notMem_of_taggedCount_eq_zero from ThermalCrystals.Ground.FieldWeightedJetMaskAndEval

/-- Both derivatives are supported in the physical window for this width. -/
theorem outside_derivatives {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l)
    (c : Phys) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (i : Fin n) (j : Fin 3) (q : SectorConfig n) :
    let S := Λ.supercell l hl
    let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ/(l:ℝ))
    (q i).1 ∉ radialCoreBall S c (s3aBoxConst Λ * (2*δ)) →
      D.d i j q = 0 ∧ D.dd i j q = 0 := by
  intro S D outside
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have far : 4 * (δ/(l:ℝ)) < dist (cellPoint S c) (q i).1 := by
    by_contra! hn
    have hh : 4 * (δ/(l:ℝ)) < 4 * ((2*δ)/(l:ℝ)) := by gcongr; linarith
    exact outside (mem_radialCoreBall_of_dist_lt_supercell Λ hl c
      (by positivity) le_rfl (hn.trans_lt hh))
  obtain ⟨_, _, second⟩ := oneHole_residual_mask_second_bound
  refine ⟨?_, (second Λ l hl n c hδ i j q).2 far⟩
  change (∏ m ∈ Finset.univ.erase i, holeFactor (cellPoint S c) (δ/(l:ℝ)) (q m).1) *
    oneHoleFactorDeriv S (cellPoint S c) (δ/(l:ℝ)) j (q i).1 = 0
  rw [oneHoleFactorDeriv_zero_of_far S _ _ (div_pos hδ hl') far j, mul_zero]

section

variable {S : Lattice} {n : ℕ} {P : SectorConfig n → Prop}

private def vanishes (P : SectorConfig n → Prop) (v : SpaceSpinL2 S n) : Prop :=
  ∀ᵐ q ∂fermionConfigMeasure S n, P q → v q = 0

private theorem vanishes_sum {ι : Type} [Fintype ι] (f : ι → SpaceSpinL2 S n)
    (hf : ∀ i, vanishes P (f i)) : vanishes P (∑ i, f i) := by
  unfold vanishes at hf ⊢
  have hall : ∀ᵐ q ∂fermionConfigMeasure S n, ∀ i, P q → f i q = 0 := ae_all_iff.mpr hf
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f, hall] with q eq zero hq
  rw [eq, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => zero i hq

private theorem vanishes_smul (a : ℂ) {v : SpaceSpinL2 S n} (h : vanishes P v) :
    vanishes P (a • v) := by
  unfold vanishes at h ⊢
  filter_upwards [Lp.coeFn_smul a v, h] with q eq hv hq
  rw [eq, Pi.smul_apply, hv hq, smul_zero]

private theorem correction_zero {g : Rep n} (D : Derivatives S g)
    (u : SpaceSpinL2 S n) (hd : ∀ q, P q → ∀ i j, D.d i j q = 0 ∧ D.dd i j q = 0) :
    vanishes P (-correction S D u) := by
  rw [GateKinetic.correction, ← neg_smul, neg_neg]
  apply vanishes_smul
  refine vanishes_sum _ fun i => vanishes_sum _ fun j => ?_
  unfold vanishes
  let v := WardPilot.first S u i j
  let b := mult S (D.d i j) v
  filter_upwards [Lp.coeFn_add (mult S (D.dd i j) u) ((2:ℂ) • b),
    Lp.coeFn_smul (2:ℂ) b, mult_ae S (D.dd i j) u, mult_ae S (D.d i j) v]
    with q e ea eb ec hq
  obtain ⟨h₁, h₂⟩ := hd q hq i j
  rw [e, Pi.add_apply, ea, Pi.smul_apply, eb, ec, h₁, h₂]
  simp

end

/-- This is the input of the exterior a.e. constructor for the local
weak equation. It does not bound the graph action on the transition region. -/
theorem exterior_forcing (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        let u := oneHoleMaskedTrace E c Z δ k a
        ∃ F : ColumnSpace S n, ‖F‖ ≤ C ∧
          ∃ op : SpectatorOperatorDomain E (cellPoint S c) u,
          ∀ r : ℝ, s3aBoxConst Λ * (2*δ) < r → ∀ j σ,
          ∀ᵐ q ∂fermionConfigMeasure S n, taggedCount (radialCoreBall S c r) q = 0 →
            columnSlice F j σ q = sectorKinOp S (columnSlice u j σ) (op.memH2 j σ) q +
              ((holeCoulomb M l hl E.cell.green (cellPoint S c) q - E.groundEnergy : ℝ) : ℂ) *
                columnSlice u j σ q := by
  obtain ⟨C, L, hC, data⟩ := split_forcing hJet hIncrement M c ρ_c Z δ hc hδ k
  refine ⟨C, L, hC, ?_⟩
  intro l hl hL E a S n u
  obtain ⟨F, w, cap, action, read⟩ := data l hl hL E a
  refine ⟨F, cap, action.opDomain, ?_⟩
  intro r hr j σ
  let P := fun q : SectorConfig n => taggedCount (radialCoreBall S c r) q = 0
  have hw : vanishes P (columnSlice w j σ) := by
    rw [read, commutatorSlice_eq]
    refine correction_zero _ _ fun q hq i d => outside_derivatives hl c hδ i d q ?_
    exact fun hi => forall_notMem_of_taggedCount_eq_zero hq i
      (LocalBudget.radialCoreBall_mono S (c := c) (c' := c) (R := s3aBoxConst Λ * (2*δ))
        (R' := r) (by simpa using hr.le) hi)
  unfold vanishes at hw
  have sub : columnSlice (F - w) j σ = columnSlice F j σ - columnSlice w j σ :=
    (oneHoleSliceCLM S n j σ).map_sub F w
  have row := action.slice_residual j σ
  rw [sub] at row
  filter_upwards [row, hw, Lp.coeFn_sub (columnSlice F j σ) (columnSlice w j σ)]
    with q eq hz minus hq
  change (columnSlice F j σ - columnSlice w j σ) q = _ at eq
  rw [minus, Pi.sub_apply, hz hq, sub_zero] at eq
  exact eq

end ThermalCrystals.Ground.AnnularResidual
