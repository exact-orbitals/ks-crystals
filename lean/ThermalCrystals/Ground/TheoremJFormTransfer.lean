import ThermalCrystals.Ground.NormingExteriorForm

/-!
# Theorem J glue: transfer between realizations of the frozen exterior form

The norming package and Theorem M each choose a realization
`NormingExteriorForm` of the shifted frozen form, with their own hole radius and shift. A vector of
one realization is a vector of the other when the first hole is at least as large, with a norm
bound from the shift difference.

* `twoHoleSupport_anti`, `TwoHoleFormDomain.anti`: a larger hole gives a smaller form domain.
* `NormingFormRealization.transfer`: generic transfer along a domain inclusion.
* `GroundCell.normingExteriorForm_transfer`: `‖z'‖² ≤ (1 + max (C' − C) 0) ‖z‖²`.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

theorem twoHoleSupport_anti {c R : Cell} {δ δ' : ℝ} (h : δ' ≤ δ) (n : ℕ) :
    twoHoleSupport c R δ n ⊆ twoHoleSupport c R δ' n := fun _ hp i =>
  ⟨(mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).1,
    (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).2⟩

theorem TwoHoleFormDomain.anti {S : Lattice} {n : ℕ} {c R : Cell} {δ δ' : ℝ} (h : δ' ≤ δ)
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v) : TwoHoleFormDomain c R δ' v where
  fermion := hv.fermion
  memH1 := hv.memH1
  kin_summable := hv.kin_summable
  exterior := by
    filter_upwards [hv.exterior] with p hp hp'
    exact hp fun h' => hp' (twoHoleSupport_anti h n h')

namespace NormingFormRealization

/-- Transfer of a realization vector along a domain inclusion, with a bound on the target pair. -/
theorem transfer {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {D D' : Set K}
    {p p' : K → K → ℂ} (Q : NormingFormRealization K D p) (Q' : NormingFormRealization K D' p')
    (hD : D ⊆ D') {A : ℝ}
    (hp : ∀ z : Q.Carrier, (p' (Q.evaluation z) (Q.evaluation z)).re ≤ A * ‖z‖ ^ 2)
    (z : Q.Carrier) : ∃ z' : Q'.Carrier, Q'.evaluation z' = Q.evaluation z ∧ ‖z'‖ ^ 2 ≤ A * ‖z‖ ^ 2 := by
  have hz : Q.evaluation z ∈ D := (Q.mem_domain_iff _).mpr ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := (Q'.mem_domain_iff _).mp (hD hz)
  refine ⟨z', hz', ?_⟩
  have h := Q'.represents z' z'
  rw [hz'] at h
  have hn : ‖z'‖ ^ 2 = (inner ℂ z' z').re := (inner_self_eq_norm_sq (𝕜 := ℂ) z').symm
  rw [hn, h]
  exact hp z

end NormingFormRealization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- **Transfer between two frozen exterior realizations** of the same ensemble: from hole radius
`δ` and shift `C` to hole radius `δ' ≤ δ` and shift `C'`. -/
theorem normingExteriorForm_transfer {hN : M.q * l ^ 3 = n + 2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Cell}
    {δ δ' C C' : ℝ} (hδ : δ' ≤ δ) (Q : Γ.NormingExteriorForm hN g c R δ C)
    (Q' : Γ.NormingExteriorForm hN g c R δ' C') (z : Q.Carrier) :
    ∃ z' : Q'.Carrier, Q'.evaluation z' = Q.evaluation z ∧
      ‖z'‖ ^ 2 ≤ (1 + max (C' - C) 0) * ‖z‖ ^ 2 := by
  refine NormingFormRealization.transfer Q Q' (fun v hv => TwoHoleFormDomain.anti hδ hv)
    (fun z => ?_) z
  set u := Q.evaluation z
  have hz : ‖z‖ ^ 2 = (Γ.twoHoleShiftedFormPair hN g c R C 0 0 u u).re := by
    rw [← Q.represents z z]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  have hu : ‖u‖ ≤ ‖z‖ :=
    (Q.evaluation.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have hu2 : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have e : (Γ.twoHoleShiftedFormPair hN g c R C' 0 0 u u).re =
      (Γ.twoHoleShiftedFormPair hN g c R C 0 0 u u).re + (C' - C) * ‖u‖ ^ 2 := by
    simp only [twoHoleShiftedFormPair, Complex.add_re, Complex.re_ofReal_mul,
      show (inner ℂ u u).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u]
    ring
  change (Γ.twoHoleShiftedFormPair hN g c R C' 0 0 u u).re ≤ _
  rw [e, ← hz]
  have hm : (C' - C) * ‖u‖ ^ 2 ≤ max (C' - C) 0 * ‖z‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hu2 (le_max_right _ _))
  nlinarith

end GroundCell
end ThermalCrystals.Ground
