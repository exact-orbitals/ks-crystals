import ThermalCrystals.Ground.TwoHoleTailWeights

/-!
# Changing the exterior form scale

The 2B (`twoHole_conormal_tail_2B_statement`) induction runs on a physical conormal chart built from a norming exterior form at a
finer hole scale than the form `Q` (scale `δ/2`) named in the 2B statement, so that every
padded mask stays inside the plateau of the chart's column mask. Both forms realize the
same shifted regular pair `twoHoleShiftedFormPair` and differ only in their domain and in
the shift. On a vector in both domains their carrier norms differ by the shift difference
times the column norm (`NormingExteriorForm.norm_sq_eq_of_evaluation`).
-/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Cell}

/-- The squared carrier norm of a norming exterior form is the regular form plus the shift. -/
theorem NormingExteriorForm.norm_sq_eq {δ C : ℝ} (Q : Γ.NormingExteriorForm hN g c R δ C)
    (w : Q.Carrier) :
    ‖w‖ ^ 2 = (Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c)
        (twoHoleSiteCharge M l hl R) 0 0 (Q.evaluation w) (Q.evaluation w)).re +
      C * ‖Q.evaluation w‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, Q.represents]
  simp only [twoHoleShiftedFormPair, inner_self_eq_norm_sq_to_K]
  change (_ + _ : ℂ).re = _
  rw [Complex.add_re]
  congr 1
  simp [Complex.mul_re, pow_two]

/-- Two norming exterior forms with the same centres: on a common vector the squared
carrier norms differ by the shift difference times the squared column norm. -/
theorem NormingExteriorForm.norm_sq_eq_of_evaluation {δ₁ δ₂ C₁ C₂ : ℝ}
    (Q₁ : Γ.NormingExteriorForm hN g c R δ₁ C₁) (Q₂ : Γ.NormingExteriorForm hN g c R δ₂ C₂)
    (w₁ : Q₁.Carrier) (w₂ : Q₂.Carrier) (h : Q₁.evaluation w₁ = Q₂.evaluation w₂) :
    ‖w₁‖ ^ 2 = ‖w₂‖ ^ 2 + (C₁ - C₂) * ‖Q₂.evaluation w₂‖ ^ 2 := by
  rw [NormingExteriorForm.norm_sq_eq Q₁ w₁, NormingExteriorForm.norm_sq_eq Q₂ w₂, h]
  ring

/-- A vector of the column space with the support and regularity of the coarser form's
domain has a carrier preimage. -/
theorem NormingExteriorForm.exists_preimage {δ C : ℝ} (Q : Γ.NormingExteriorForm hN g c R δ C)
    {v : ColumnSpace' (Λ.supercell l hl) n} (hv : TwoHoleFormDomain c R δ v) :
    ∃ w : Q.Carrier, Q.evaluation w = v :=
  (NormingFormRealization.mem_domain_iff Q v).mp hv

end GroundCell

end ThermalCrystals.Ground
