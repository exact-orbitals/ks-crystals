import ThermalCrystals.Ground.TheoremJInstanceVolume
import ThermalCrystals.Ground.PhysicalGaugedJoint
import ThermalCrystals.Ground.GenericMultiplierTagLadder
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # A carrier section of the masked chart column

Let `Q` be a norming Hilbert realization of the two-hole form domain at hole scale `δ`, and let
`J₀` be the smooth two-hole mask at the same scale. On the chart ball of radius `ρ` about the two
centres, the masked chart column `z ↦ J₀ F(z)` is the evaluation of one square-integrable
`Q.Carrier`-valued field `W`. The field is the joint form-norm representative of the localized
ground column (`twoColumn_joint_gauged_form`) with trivial second-site gauge, read where both tag
cutoffs equal one. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Carrier section** for given tag cutoffs. If both cutoffs equal one on the balls of radius
`ρ` about `c` and `R`, then on the chart ball of radius `ρ` the masked chart column is, almost
everywhere, the evaluation of one `L²` field with values in the realization carrier. -/
theorem exists_carrierSection_of_cutoffs (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    {g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} (c R : Phys) {δJ C : ℝ}
    (hδ : 0 < δJ)
    (Q : E.NormingExteriorForm hN' g' (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ C)
    (cut : FieldTagCutoffs (Λ.supercell l hl)) {ρ : ℝ}
    (hχ : EqOn cut.χ 1 (ball c ρ)) (hη : EqOn cut.η 1 (ball R ρ)) :
    ∃ W : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)),
      ∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
        Q.evaluation (W z) =
          twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (E.twoHoleChartColumn hN c R z) := by
  have inj : Function.Injective Q.evaluation :=
    NormingFormRealization.evaluation_injective Q (E.twoHoleShiftedFormPair_zero_zero g' _ _ C 0 0)
  obtain ⟨u, hu⟩ := E.twoColumn_joint_gauged_form hN c R hδ Q.evaluation inj
    (fun v => Q.mem_domain_iff v) cut 0
  refine ⟨u, ?_⟩
  filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_ball] with z hz hmem
  rw [hz]
  have h1 : ‖z.1‖ < ρ := (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hmem)
  have h2 : ‖z.2‖ < ρ := (norm_snd_le z).trans_lt (mem_ball_zero_iff.1 hmem)
  have e1 : cut.χ (z.1 + c) = 1 := hχ (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_right])
  have e2 : cut.η (z.2 + R) = 1 := hη (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_right])
  simp only [e1, e2, cuspGauge, zero_mul, Real.exp_zero, mul_one, one_smul]
  rfl

end GroundCell

end ThermalCrystals.Ground
