import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordShift
import ThermalCrystals.Ground.PhysicalSecondTagLp

/-! # Restore the reference shift of the paired physical form -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity TopZero PhysicalBoundary
open private form_test_int from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordTransfer
open private pair_smul from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordShift

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : M.q * l ^ 3 = n + 2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {pad C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hN g X Y pad C}
    (F : PhysicalSecondTagFields Q a D B)

local notation "K" => ColumnSpace' (Λ.supercell l hl) n

/-- Read the shift of the matched top column only on the test support.
This recovers the physical operator in the same fibre as the bottom form. -/
theorem m2_top_zero_word_form {d : ℕ} (θ : Q.Carrier) {Θ : K} (matchθ : Q.evaluation θ = Θ)
    {O : Set (Chart d)} (hO : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (inside : tsupport ψ ×ˢ tsupport φ ⊆ O)
    {W : Chart d → Q.Carrier} (hW : MemLp W 2 volume)
    {u : Chart d → K} (hu : MemLp u 2 volume)
    (top : (fun z => Q.evaluation (W z)) =ᵐ[volume.restrict O] u) :
    pair ψ φ (fun z => m3ReceiverForm F θ z.2 (W z)) +
        C • pair ψ φ (fun z => inner ℂ Θ (u z)) =
      pair ψ φ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)) := by
  have it := form_test_int hO hy (m3ReceiverForm F θ) (m3ReceiverForm_continuous F θ)
    hψ hcψ hφ hcφ inside hW
  have ms : MemLp (fun z => C • inner ℂ Θ (u z)) 2 volume :=
    ((innerSL ℂ Θ).comp_memLp' hu).const_smul C
  have im := pair_integrable hψ.continuous hcψ hφ.continuous hcφ ms
  rw [← pair_smul]
  unfold pair
  rw [← integral_add it im]
  apply integral_congr_ae
  rw [EventuallyEq, ae_restrict_iff' hO] at top
  filter_upwards [top] with z hz
  rw [← smul_add]
  by_cases h : z ∈ O
  · have eval : m3ReceiverForm F θ z.2 (W z) =
        inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z) -
          (C : ℂ) * inner ℂ (Q.evaluation θ) (Q.evaluation (W z)) := rfl
    rw [eval, matchθ, hz h, Complex.real_smul (x := C) (z := inner ℂ Θ (u z)), sub_add_cancel]
  · have outside : z ∉ tsupport (twoHoleTheoremMTensor ψ φ) :=
      fun q => h (inside (twoHoleTheoremMTensor_tsupport ψ φ q))
    have e := image_eq_zero_of_notMem_tsupport outside
    change ψ z.1 * φ z.2 = 0 at e
    rw [e, zero_smul, zero_smul]

/-- The real part of the restored physical form has the operator on
the solution, as required in the receiver-outer graph tensor. -/
theorem m2_top_zero_word_real (ha : 0 < a) (θ u : Q.Carrier) (y : Phys) :
    (inner ℂ (F.op 0 Fin.elim0 y θ) u).re = inner ℝ (F.op 0 Fin.elim0 y u) θ :=
  (real_inner_eq_re_inner ℂ (F.op 0 Fin.elim0 y θ) u).symm.trans
    ((F.symmetric ha 0 Fin.elim0 y θ u).trans (real_inner_comm (F.op 0 Fin.elim0 y u) θ))

end ThermalCrystals.Ground.GroundCell
