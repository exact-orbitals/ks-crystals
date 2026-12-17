import ThermalCrystals.Ground.TheoremJInstanceAssembly
import ThermalCrystals.Ground.TheoremJTestedScalar
import ThermalCrystals.Ground.TheoremJSecondTraceStatements
import ThermalCrystals.Ground.TheoremJScalarGainParts
import ThermalCrystals.Ground.TheoremJPhysical
import ThermalCrystals.Ground.TheoremJTestsGlue

/-!
# Theorem J (R-inst): the frozen form term

Glue for the form term `q_{(0,y)}[Θ, J₀ a_d^a]` of (I-eq) at zero displacement.

* `NormingFormRealization.evaluation_injective`: a realization's evaluation is injective
  (`‖z‖² = pair (ev z) (ev z)`).
* `NormingFormRealization.transfer_mem`: a pointwise version of `transfer`, for one vector whose
  evaluation lies in the target domain.
* `TwoHoleFormDomain.of_symbol`: a form-domain vector supported where the sharp symbol at a scale
  `b` is one lies in the form domain at every smaller hole scale.
* `GroundCell.normingExteriorForm_transfer_symbol`: transfer of such a vector to a realization with
  another Green representative and a smaller hole, with
  `‖z'‖² ≤ (1 + max (C' − C) 0) ‖z‖²`.
* `twoHoleSiteCharge_cellPoint`: the reduced site charge at a centre is `centreCharge`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic

namespace NormingFormRealization

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {D : Set K} {p : K → K → ℂ}

/-- **The evaluation of a realization is injective.** -/
theorem evaluation_injective (Q : NormingFormRealization K D p)
    (hp : p 0 0 = 0) : Function.Injective Q.evaluation := by
  intro z w hzw
  have h0 : Q.evaluation (z - w) = 0 := by rw [map_sub, hzw, sub_self]
  have h := Q.represents (z - w) (z - w)
  rw [h0, hp] at h
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h)

/-- **Pointwise transfer** of one realization vector whose evaluation lies in the target
domain. -/
theorem transfer_mem {D' : Set K} {p' : K → K → ℂ} (Q : NormingFormRealization K D p)
    (Q' : NormingFormRealization K D' p') {A : ℝ} (z : Q.Carrier) (hz : Q.evaluation z ∈ D')
    (hp : (p' (Q.evaluation z) (Q.evaluation z)).re ≤ A * ‖z‖ ^ 2) :
    ∃ z' : Q'.Carrier, Q'.evaluation z' = Q.evaluation z ∧ ‖z'‖ ^ 2 ≤ A * ‖z‖ ^ 2 := by
  obtain ⟨z', hz'⟩ := (Q'.mem_domain_iff _).mp hz
  refine ⟨z', hz', ?_⟩
  have h := Q'.represents z' z'
  rw [hz'] at h
  have hn : ‖z'‖ ^ 2 = (inner ℂ z' z').re := (inner_self_eq_norm_sq (𝕜 := ℂ) z').symm
  rw [hn, h]
  exact hp

end NormingFormRealization

/-- A form-domain vector supported where the sharp symbol at scale `b` is one lies in the form
domain at every hole scale `δ' ≤ b`. -/
theorem TwoHoleFormDomain.of_symbol {S : Lattice} {n : ℕ} {c R : Cell} {δ δ' b : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v) (hδ' : δ' ≤ b)
    (hs : ∀ᵐ p ∂columnMeasure' S n, v p ≠ 0 → twoHoleSymbol c R b n p = 1) :
    TwoHoleFormDomain c R δ' v where
  fermion := hv.fermion
  memH1 := hv.memH1
  kin_summable := hv.kin_summable
  exterior := by
    filter_upwards [hs] with p hp hp'
    by_contra hne
    have h1 := hp hne
    have hmem : p ∈ twoHoleSupport c R b n := by
      by_contra hn
      simp [twoHoleSymbol, Set.indicator_of_notMem hn] at h1
    exact hp' (twoHoleSupport_anti hδ' n hmem)

/-- The reduced site charge at a centre is the centre charge. -/
theorem twoHoleSiteCharge_cellPoint {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : Phys) : twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c) = centreCharge M c := by
  rw [centreCharge_eq_siteCharge M l hl c]
  rfl

/-- At a nucleus, the reduced site charge is the charge of its site. -/
theorem twoHoleSiteCharge_cellPoint_nucleus {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) (p_R : (_ : M.Site) × (Fin 3 → ℤ)) :
    twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) (crystalNucleus M p_R)) =
      M.charge p_R.1 := by
  rw [twoHoleSiteCharge_cellPoint, centreCharge_eq_charge M (rfl : crystalNucleus M p_R = _)]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- **Transfer of a symbol-supported vector** to a realization with another Green representative
and a hole scale below the symbol scale. -/
theorem normingExteriorForm_transfer_symbol {hN : M.q * l ^ 3 = n + 2}
    {g g' : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Cell}
    {δ δ' b C C' : ℝ} (hcR : R - c ≠ 0) (hδ' : δ' ≤ b) (Q : Γ.NormingExteriorForm hN g c R δ C)
    (Q' : Γ.NormingExteriorForm hN g' c R δ' C') (z : Q.Carrier)
    (hs : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, Q.evaluation z p ≠ 0 →
      twoHoleSymbol c R b n p = 1) :
    ∃ z' : Q'.Carrier, Q'.evaluation z' = Q.evaluation z ∧
      ‖z'‖ ^ 2 ≤ (1 + max (C' - C) 0) * ‖z‖ ^ 2 := by
  have hdom : TwoHoleFormDomain c R δ (Q.evaluation z) := (Q.mem_domain_iff _).mpr ⟨z, rfl⟩
  refine NormingFormRealization.transfer_mem Q Q' z (hdom.of_symbol hδ' hs) ?_
  set u := Q.evaluation z
  have hz : ‖z‖ ^ 2 = (Γ.twoHoleShiftedFormPair hN g c R C 0 0 u u).re := by
    rw [← Q.represents z z]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  have hu : ‖u‖ ≤ ‖z‖ :=
    (Q.evaluation.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have hu2 : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have e : (Γ.twoHoleShiftedFormPair hN g' c R C' 0 0 u u).re =
      (Γ.twoHoleShiftedFormPair hN g c R C 0 0 u u).re + (C' - C) * ‖u‖ ^ 2 := by
    rw [Γ.twoHoleShiftedFormPair_zero_eq hN g' g hcR C' u u]
    simp only [twoHoleShiftedFormPair, Complex.add_re, Complex.re_ofReal_mul,
      show (inner ℂ u u).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u]
    ring
  change (Γ.twoHoleShiftedFormPair hN g' c R C' 0 0 u u).re ≤ _
  rw [e, ← hz]
  have hm : (C' - C) * ‖u‖ ^ 2 ≤ max (C' - C) 0 * ‖z‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hu2 (le_max_right _ _))
  linarith

/-- The shifted pair vanishes at `(0, 0)`. -/
theorem twoHoleShiftedFormPair_zero_zero {hN : M.q * l ^ 3 = n + 2}
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (C : ℝ)
    (x y : Phys) : Γ.twoHoleShiftedFormPair hN g c R C x y 0 0 = 0 := by
  have h := Γ.twoHoleShiftedFormPair_smul hN g c R C x y 0 0 0 0
  simpa using h

end GroundCell

end ThermalCrystals.Ground
