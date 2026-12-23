module

public import ThermalCrystals.Ground.LiftedMode
public import ThermalCrystals.Ground.ColumnMode

/-! # The lifted modes of the two-tag column

the lifted mode `U_d` of the masked column and its source are the radial lifts of
the part of degree `d` in the cusp gauge and of the source of that part. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

namespace GroundCell
open Interacting Transport LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}

attribute [local instance] InnerProductSpace.complexToReal

/-- The lifted mode from the coefficient of the column in the cusp gauge of the second tag. -/
theorem liftedMode_eq (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ) (d : ℕ)
    (a : Fin (2 * d + 1)) (z : MixedSobolev.PartialWaveSpace d × Phys) :
    Γ.twoHoleLiftedMode hn c R Z ζ d a z = (‖z.1‖⁻¹ ^ d * Real.exp (Z / (d + 1) * ‖z.1‖)) •
      angCoeff ⟨d, a⟩ (fun x => Γ.twoHoleGaugedColumn hn c R ζ (x, z.2)) ‖z.1‖ := by
  have pull : angCoeff ⟨d, a⟩ (fun x => Γ.twoHoleGaugedColumn hn c R ζ (x, z.2)) ‖z.1‖ =
      Real.exp (ζ * ‖z.2‖) •
        angCoeff ⟨d, a⟩ (fun x => Γ.twoHoleChartColumn hn c R (x, z.2)) ‖z.1‖ :=
    angCoeff_radial (fun _ => Real.exp (ζ * ‖z.2‖)) (norm_nonneg _)
  rw [pull, twoHoleLiftedMode, twoHoleHarmonicCoeff, twoHoleKappa, smul_smul, smul_smul,
    Real.exp_add]
  refine congrArg (· • _) ?_
  ring

/-- The potential on the axis on a smaller ball. -/
theorem AxisPotential.mono {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' r s : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    {A : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} (h : Γ.AxisPotential Q T r A)
    (hs : s ≤ r) : Γ.AxisPotential Q T s A where
  cont := h.cont.mono (ball_subset_ball hs)
  bound := h.bound.imp fun _ hB y hy => hB y (ball_subset_ball hs hy)
  form y hy := h.form y (ball_subset_ball hs hy)

/-- The lifted modes at one cell size, from the bounds for the part of degree
`d`, with the potential `A` on the axis and the equation of the lifts against every form vector that
the mask fixes. -/
theorem ModeBounds.lifted {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {a : Fin (2 * d + 1)}
    {r₀ r₁ B C : ℝ} {χ : ℝ × Phys → ℝ} {Cl : ℕ → ℕ → ℝ} (lift : BallLift d a r₀ r₁ χ Cl)
    (one : ∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) (hr : r₀ ≤ r₁)
    (h : Γ.ModeBounds hn c R Q T d (centreCharge M c) (centreCharge M R) r₁ B) (hB : 0 ≤ B)
    (column : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r₁ r₁ →
      Γ.nearColumn hn c R r₁ z = Γ.twoHoleGaugedColumn hn c R (centreCharge M R) (jointTagCoords z))
    (h₀ : ∀ p s, 0 ≤ Cl p s) (h₁ : Cl (d + 4) 2 ≤ C) (h₂ : Cl (d + 3) 3 ≤ C)
    (h₃ : Cl (d + 3) 2 ≤ C) (h₄ : Cl (d + 2) 2 ≤ C) :
    ∃ mode source form A, Γ.LiftedModeJets hn g c R Q T d a r₀ (C * B) mode source form ∧
      Γ.AxisPotential Q T r₀ A ∧ ∀ Θ : Q.Carrier, LocalTest (realEvaluation Q) T T Θ →
        ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
          LiftedLaw (realEvaluation Q) A (C' + centreCharge M R ^ 2 / 2) (centreCharge M R)
            (centreCharge M c / (d + 1)) Θ mode source form z := by
  obtain ⟨G, A, source⟩ := h.source
  obtain ⟨L, W, V, lifts⟩ := lift.mode one hr hB h.mode source.bound h₀ h₁ h₂ h₃ h₄
  refine ⟨L, W, V, A, ?_, source.axis.mono hr, fun Θ t => lifts.law (source.law Θ t)⟩
  exact
  { mode_jet := lifts.first
    mode_bound := lifts.first_bound
    mode_jet_three := lifts.second
    mode_bound_three := lifts.second_bound
    form_jet := lifts.form
    form_bound := lifts.form_bound
    evaluation := lifts.image
    source_jet := lifts.source
    source_bound := lifts.source_bound
    mode_radial := ⟨fun q => χ q • (q.1⁻¹ ^ d) • angCoeff ⟨d, a⟩ (tagSliceAt
      ((tagBall r₁ r₁).indicator (modeColumn T d (centreCharge M c) (Γ.nearColumn hn c R r₁)))
        q.2) q.1, lifts.value⟩
    source_radial := ⟨fun q => χ q • (q.1⁻¹ ^ d) • angCoeff ⟨d, a⟩ (tagSliceAt
      ((tagBall r₁ r₁).indicator G) q.2) q.1, lifts.source_value⟩
    mode_eq := by
      filter_upwards [lifts.value, ae_lift d radius_pos, ae_lift d (modeColumn_coeff T d a
        (centreCharge M c) (Γ.nearColumn hn c R r₁) column)] with z h₁ pos h₂ hX hy
      have hX' := mem_ball_zero_iff.mp hX
      have hy' := mem_ball_zero_iff.mp hy
      refine lift_eq T h₁ (one _ _ pos.le hX' hy) (angCoeff_indicator pos (hX'.trans_le hr)
        (hy'.trans_le hr) _ _) (h₂ (hX'.trans_le hr) (hy'.trans_le hr))
        (Γ.liftedMode_eq hn c R _ _ d a z) rfl
    source_eq := by
      filter_upwards [lifts.source_value, ae_lift d radius_pos, ae_lift d (source.coeff a)]
        with z h₁ pos h₂ hX hy
      have hX' := mem_ball_zero_iff.mp hX
      have hy' := mem_ball_zero_iff.mp hy
      refine lift_eq T h₁ (one _ _ pos.le hX' hy) (angCoeff_indicator pos (hX'.trans_le hr)
        (hy'.trans_le hr) _ _) (h₂ (hX'.trans_le hr) (hy'.trans_le hr)) rfl ?_
      rw [twoHoleKappa]
      ring }

end GroundCell

end ThermalCrystals.Ground
