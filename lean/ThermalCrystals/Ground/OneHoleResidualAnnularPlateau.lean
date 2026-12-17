import ThermalCrystals.Ground.OneHoleResidualAnnularOperator

/-! # Inserting the wider one-hole mask without altering the correction -/

noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport
open private oneHole_ext_slices from ThermalCrystals.Ground.OneHoleFrozenForm
open private residual_slice_correction from ThermalCrystals.Ground.OneHoleResidualAnnularKinetic

private theorem mask_absorbs {S : Lattice} {n : ℕ} (z : Cell) {w : ℝ} (hw : 0 < w)
    (v : SpaceSpinL2 S n) :
    GateKinetic.mult S (oneHoleSmoothRep z (2*w) n)
      (GateKinetic.mult S (oneHoleSmoothRep z w n) v) =
      GateKinetic.mult S (oneHoleSmoothRep z (2*w) n) v := by
  let g := oneHoleSmoothRep z (2*w) n
  let p := oneHoleSmoothRep z w n
  apply Lp.ext
  filter_upwards [mult_ae S g (GateKinetic.mult S p v), mult_ae S p v, mult_ae S g v]
    with q h h₁ h₂
  have eq : g q * p q = g q := oneHoleSmoothSymbol_padded_mul z hw n (0,0,q)
  rw [h, h₁, h₂, ← mul_assoc, ← Complex.ofReal_mul, eq]

private theorem insert_correction {S : Lattice} {n : ℕ} {g p : GateKinetic.Rep n}
    (D : Derivatives S g) (P : Derivatives S p) (le : ∀ q, p q ≤ 1)
    (keep : ∀ v, GateKinetic.mult S g (GateKinetic.mult S p v) = GateKinetic.mult S g v)
    (fix : ∀ v, GateKinetic.mult S p (GateKinetic.mult S g v) = GateKinetic.mult S g v)
    {v : SpaceSpinL2 S n} (h : sectorMemH2 S v) :
    correction S D (GateKinetic.mult S p v) = correction S D v := by
  obtain ⟨hp, _⟩ := graph_mult S P v h
  obtain ⟨hg, eg⟩ := graph_mult S D v h
  obtain ⟨hgp, egp⟩ := graph_mult S D _ hp
  apply sector_ext_coeff S
  intro s m
  let t := sectorMode S s m
  have ht := (sectorMode_memH2 S s m).memH1
  have hgt := (D.toFirst.mult_H1 t ht).1
  have eq := P.toFirst.sectorKin_mult_of_fixed le hgt (fix t) h.memH1
  rw [sectorKin_eq_inner_kinOp S _ _ hgt hp, sectorKin_eq_inner_kinOp S _ _ hgt h,
    mult_symm, mult_symm] at eq
  have pair : sectorKin S t (GateKinetic.mult S g (GateKinetic.mult S p v)) =
      sectorKin S t (GateKinetic.mult S g v) := by rw [keep]
  rw [sectorKin_eq_inner_kinOp S _ _ ht hgp, sectorKin_eq_inner_kinOp S _ _ ht hg,
    egp, eg, inner_add_right, inner_add_right, eq] at pair
  exact add_left_cancel pair

theorem correction_padded {S : Lattice} {n : ℕ} (z : Cell) {w d : ℝ}
    (hw : 0 < w) (hd : d = 2*(2*w)) {u : SpaceSpinL2 S n} (hu : sectorMemH2 S u) :
    correction S (oneHoleSmoothDerivatives S n z d)
      (GateKinetic.mult S (oneHoleSmoothRep z w n) u) =
    correction S (oneHoleSmoothDerivatives S n z d) u := by
  subst d
  let g := oneHoleSmoothRep z (2*(2*w)) n
  let p := oneHoleSmoothRep z w n
  have keep (v : SpaceSpinL2 S n) : GateKinetic.mult S g (GateKinetic.mult S p v) =
      GateKinetic.mult S g v := by
    have h := mask_absorbs z (mul_pos zero_lt_two hw) (GateKinetic.mult S p v)
    rw [mask_absorbs z hw, mask_absorbs z (mul_pos zero_lt_two hw)] at h
    exact h.symm
  have fix (v : SpaceSpinL2 S n) : GateKinetic.mult S p (GateKinetic.mult S g v) =
      GateKinetic.mult S g v := by
    refine Eq.trans ?_ (keep v)
    apply Lp.ext
    filter_upwards [mult_ae S p (GateKinetic.mult S g v), mult_ae S g (GateKinetic.mult S p v),
      mult_ae S g v, mult_ae S p v] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_left_comm]
  exact insert_correction _ (oneHoleSmoothDerivatives S n z w)
    (oneHoleSmoothRep_le_one z w n) keep fix hu

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The output correction uses the original δ mask. A graph lift of
the wider input at width δ/4 realizes that same correction almost everywhere. -/
theorem raw_correction (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    let z := cellPoint S c
    let d := δ / (l : ℝ)
    let w := (δ/4) / (l : ℝ)
    let B := oneHoleSmoothMask S n z w
    ∀ᵐ x : Phys, ∀ a σ, columnSlice (oneHoleResidualCommutatorColumn E c δ x) a σ =
      commutatorSlice z d (B (E.chartColumn c x)) a σ := by
  intro z d w B
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hw : 0 < w := by dsimp [w]; positivity
  have hd : d = 2*(2*w) := by dsimp [d,w]; ring
  let G := fun (y : Cell) (i : Fin n) (j : Fin 3) =>
    E.levelColumn (fun k => hardySectorGradient S (E.cell.ψ k)
      (Fin.cast (particles_succ M hl).symm i.succ) j) y
  have grad : ∀ᵐ y ∂cellMeasure S, ∀ i j a σ,
      columnSlice (G y i j) a σ = WardPilot.first S (columnSlice (E.column y) a σ) i j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_oneHoleResidual_slice_gradient E i j
  filter_upwards [ae_chart_of_ae_cellMeasure E.ae_columnSlice_column c,
    ae_chart_of_ae_cellMeasure grad c] with x hx gx a σ
  obtain ⟨hu, _⟩ := (hx a σ).2
  have h₂ : sectorMemH2 S (columnSlice (E.chartColumn c x) a σ) := hu
  rw [commutatorSlice_eq]
  dsimp only [B]
  rw [oneHoleSmoothMask_slice, correction_padded z hw hd h₂]
  exact residual_slice_correction (oneHoleSmoothDerivatives S n z d) (E.chartColumn c x)
    (G (cellPoint S (c+x))) a σ (fun i j => gx i j a σ)

end

end ThermalCrystals.Ground.AnnularResidual
