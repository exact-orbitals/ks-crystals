import ThermalCrystals.Ground.PhysicalSecondTagFields
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverForm
import ThermalCrystals.Ground.TwoHoleTheoremMMaskedBase

/-! # Theorem M: the raw complex form test on the physical receiver chart -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
  {E : GroundCell M l hl} {hN : M.q * l ^ 3 = n + 2}
  {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {X Y : Cell} {δ C a D : ℝ} {B : ℕ → ℝ}
  {Q : E.NormingExteriorForm hN g X Y δ C}

local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n

/-- The complex receiver functional associated with the zeroth physical
operator, after removing just the reference norm shift. This is on the
very same carrier used by the kinetic/form mixed jet, with no choice
of pointwise linear functionals. -/
def m3ReceiverForm (F : PhysicalSecondTagFields Q a D B) (θ : Q.Carrier)
    (y : Phys) : Q.Carrier →L[ℂ] ℂ :=
  twoHoleTheoremM_receiverFormProbe (fun p => F.op 0 Fin.elim0 p θ)
    ((innerSL ℂ (Q.evaluation θ)).comp Q.evaluation) C y

theorem m3ReceiverForm_continuous (F : PhysicalSecondTagFields Q a D B) (θ : Q.Carrier) :
    Continuous (m3ReceiverForm F θ) :=
  twoHoleTheoremM_receiverFormProbe_continuous
    ((F.continuous 0 Fin.elim0).clm_apply continuous_const) _ C

theorem m3ReceiverForm_test_memLp (F : PhysicalSecondTagFields Q a D B)
    (θ : Q.Carrier) (ζ : ℝ) {φ : Phys → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • m3ReceiverForm F θ y) 2 volume :=
  twoHoleTheoremM_receiver_form_weight_memLp (m3ReceiverForm_continuous F θ) ζ hφ hcφ

/-- Realization of the actual complex regular form on the physical chart.
The imaginary part is obtained by testing the same real patch identity
against `I • v`. The shift commutes with that readout. -/
theorem m3ReceiverForm_apply (F : PhysicalSecondTagFields Q a D B)
    (θ : Q.Carrier) {y : Phys} (hy : y ∈ closedBall (0 : Phys) a) (v : Q.Carrier) :
    m3ReceiverForm F θ y v =
      E.twoHoleRegularFormPair hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
        0 y (Q.evaluation θ) (Q.evaluation v) := by
  let w : Phys → Q.Carrier := fun p => F.op 0 Fin.elim0 p θ
  let r : Q.Carrier →L[ℂ] ℂ := (innerSL ℂ (Q.evaluation θ)).comp Q.evaluation
  let A : Q.Carrier → ℂ := fun z => referenceChartPair Q θ z (0, y)
  have hre (z : Q.Carrier) : (inner ℂ (w y) z).re = (A z).re := by
    have h := F.patch_pair 0 Fin.elim0 y hy θ z
    change (inner ℂ (w y) z).re = secondTagMatrixJet Q 0 Fin.elim0 y θ z at h
    simpa only [A, secondTagMatrixJet, iteratedFDeriv_zero_apply] using h
  have hI (z : Q.Carrier) : A (Complex.I • z) = Complex.I * A z := by
    have h := E.twoHoleShiftedFormPair_smul hN g X Y C (0 : Phys) y
      (Q.evaluation θ) (Q.evaluation z) 1 Complex.I
    simpa only [A, referenceChartPair, map_smul, one_smul, map_one, one_mul] using h
  have h := twoHoleTheoremM_receiverFormProbe_apply w r C y A hre hI v
  rw [show m3ReceiverForm F θ y = twoHoleTheoremM_receiverFormProbe w r C y from rfl, h]
  simp only [A, r, referenceChartPair, twoHoleShiftedFormPair, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, add_sub_cancel_right]

/-- If the bare masked harmonic coefficient equals the inverse-gauged
image of the M2 form base on the chart, its tested regular-form value is
the same inverse gauge times the complex M2 receiver probe. -/
theorem m3ReceiverForm_ae_bare {d : ℕ} (F : PhysicalSecondTagFields Q a D B)
    (θ : Q.Carrier) (κ ζ : ℝ) (O : Set (PartialWaveSpace d × Phys)) (hO : MeasurableSet O)
    (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    (V : PartialWaveSpace d × Phys → Q.Carrier) (W : PartialWaveSpace d × Phys → H)
    (read : W =ᵐ[volume.restrict O] fun z =>
      ((Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖) : ℝ) : ℂ) • Q.evaluation (V z)) :
    (fun z => E.twoHoleRegularFormPair hN g X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) 0 z.2
      (Q.evaluation θ) (W z)) =ᵐ[volume.restrict O]
      (fun z => (Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)) • m3ReceiverForm F θ z.2 (V z)) := by
  filter_upwards [read, ae_restrict_mem hO] with z hz hm
  let s := Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)
  have hw : W z = Q.evaluation ((s : ℂ) • V z) := by
    simpa only [map_smul] using hz
  change E.twoHoleRegularFormPair hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
    0 z.2 (Q.evaluation θ) (W z) = s • m3ReceiverForm F θ z.2 (V z)
  rw [hw, ← m3ReceiverForm_apply F θ (hy z hm), map_smul, Complex.coe_smul]


/-- Instantiate the bare form base with the ordinary M2 compatibility
between the kinetic and carrier jets on one physical chart. The parameter
`δmask` is the reduced spectator mask (M2 uses `8δ/l`), separate from the
possibly larger carrier of the reference realization. -/
theorem m3ReceiverForm_ae_of_masked_jet {d : ℕ} (F : PhysicalSecondTagFields Q a D B)
    (θ : Q.Carrier) (κ ζ δmask : ℝ) (O : Set (PartialWaveSpace d × Phys))
    (hO : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    (bare U : PartialWaveSpace d × Phys → H)
    (V : PartialWaveSpace d × Phys → Q.Carrier)
    (base : U =ᵐ[volume.restrict O] fun z =>
      (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) • twoHoleSmoothMask S n X Y δmask (bare z))
    (compat : (fun z => Q.evaluation (V z)) =ᵐ[volume.restrict O] U) :
    (fun z => E.twoHoleRegularFormPair hN g X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) 0 z.2
      (Q.evaluation θ) (twoHoleSmoothMask S n X Y δmask (bare z))) =ᵐ[volume.restrict O]
      (fun z => twoHoleTheoremM_inverseGauge κ ζ z • m3ReceiverForm F θ z.2 (V z)) :=
  m3ReceiverForm_ae_bare F θ κ ζ O hO hy V (fun z => twoHoleSmoothMask S n X Y δmask (bare z))
    (twoHoleTheoremM_form_base_readout S X Y δmask κ ζ Q.evaluation O bare U V base compat)

end ThermalCrystals.Ground.GroundCell
