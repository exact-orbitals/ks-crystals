import ThermalCrystals.Ground.ColdYForm
import ThermalCrystals.Ground.ColdIncomingMode
import ThermalCrystals.Ground.FirstLiftModeColumn
import ThermalCrystals.Ground.PhysicalSecondTagMask
import ThermalCrystals.Ground.ColdRootForm

/-! # The Y seed for each physical mode of the sharp tail

Depth four of the sharp tail gives the unit mode with the δ/2 mask.
Its kinetic jet and its local form lifts come from the same cell.
Only the values at the empty word are compared. The lower form
preimages need no estimate uniform in the cell.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic LiftRegularity GroundCell

/-- Read the physical mode from the empty word on the retained ball. -/
theorem retainedValue {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {d : ℕ} {b D : ℝ} {f : PartialWaveSpace d × Phys → K}
    {U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K}
    (jet : G1RetainedModeJet (d := d) b D f U) :
    f =ᵐ[volume.restrict (ball 0 b)] U [] [] :=
  jet.2.2.mono fun _ => Eq.symm

attribute [local instance] InnerProductSpace.complexToReal

/-- Choose one bound before the cell and degree. For each mode use the same
jet for every admissible form and each pair of interior cutoffs. -/
theorem sharpSeed (m : ℕ) (Z : ℝ) {r s b C ε : ℝ}
    (hb : 0 < b) (hr : b < min r 1 / 4) (hs : b < s)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ δ o ρ Csh : ℝ}
      {μ : NeutralSmear}, GreenSmear ρ μ.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) δ r s o μ ρ Csh C l hl E hn →
    let S := Λ.supercell l hl
    ‖toCoordCLM S‖ * b < 1/2 →
    ∀ d ≤ m, ∀ i : Fin (2*d+1),
      let f := E.twoHoleLiftedMode hn c R Z ζ d i
      let J := E.twoHolePhysicalSmoothMask c R (δ/2)
      ∃ U, G1RetainedModeJet (d := d) b D (fun z => J (f z)) U ∧
        ∀ (g : GreenLocalRepresentative S E.cell.green) (C₀ : ℝ)
          (Q : RootExteriorForm E hn g c R δ C₀)
          (χ : Cutoff (2*d+3)) (η : Cutoff 3),
          tsupport (⇑χ) ⊆ ball 0 (b/2) → tsupport (⇑η) ⊆ ball 0 (b/2) →
          Nonempty (YSeed (Q.evaluation.restrictScalars ℝ) (topZeroBox χ η (U [] []))) := by
  obtain ⟨D, hD, rows⟩ := modeAt m Z hb hr hs hC he he'
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E hn c R ζ δ o ρ Csh μ hμ cell S fit d hd i f J
  have br : b ≤ r := by linarith [min_le_left r (1 : ℝ)]
  obtain ⟨U, kinetic⟩ := rows E hμ cell 3 (by decide) (δ := δ/2) (by ring) d hd i .one
  have jet : G1RetainedModeJet (d := d) b D (fun z => J (f z)) U := by
    simpa only [E.twoHoleWeightW1Mul_one, ContinuousLinearMap.id_apply] using kinetic
  obtain ⟨V, base, order, forms⟩ := E.firstLift_ordered_mode_form cell hC (by linarith)
    hb br hs.le fit d i 4 (by decide) 0 0 le_rfl (by norm_num) le_rfl zero_le_one
  have root : V [] =ᵐ[volume.restrict (ball 0 b)] (fun z => J (f z)) := by
    change V [] =ᵐ[volume.restrict (ball 0 b)] (fun z =>
      E.twoHoleDepthSmoothMask c R δ 4 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (f z))) at base
    simpa only [twoHoleDepthSmoothMask, show 8*δ/(2:ℝ)^4 = δ/2 by ring,
      E.twoHoleWeightW1Mul_one, ContinuousLinearMap.id_apply] using base
  refine ⟨U, jet, ?_⟩
  intro g C₀ Q χ η sx sy
  let I := Q.evaluation.restrictScalars ℝ
  apply seedOfJet (p := d) I χ η jet.1
  exact formRowsOfOrdered order I (physicalEvaluation_injective Q) χ η sx sy
    (fun v hv => forms g C₀ Q v (by omega)) (jet.1.memLp [] [] (by simp) (by simp))
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (half_le_self hb.le))
      (root.trans (retainedValue jet)))

end ThermalCrystals.Ground.ColdGain
