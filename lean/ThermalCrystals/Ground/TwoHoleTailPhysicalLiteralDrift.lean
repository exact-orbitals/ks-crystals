import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad
import ThermalCrystals.Ground.TwoHoleTailPhysicalMaskFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalYForm

/-! The actual Bf, J₂ and Wj passed to the single normalized drift payment. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (η : Phys → ℝ) (h : Phys) (sm : ContDiff ℝ ∞ (fun y => η (y-h)))
    (cp : HasCompactSupport (fun y => η (y-h)))

def PhysicalDriftPayment (J J₂ wide : (supportedChart E inj mY).Mask)
    (c ζ ζmax Cη A : ℝ) : Prop :=
  DriftPayment (F := ↥(graph (embed E mY))) (V := Lp K 2 μ)
    (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY))
    (Lp K 2 μ) (((c:ℂ)*ζ) • driftForm E inj mY η h sm cp)
    J.full J₂.full (wide.value.comp (supportedChart E inj mY).kinetic) ζmax Cη A

private theorem drift_dy_le (f : graph (embed E mY)) :
    ∑ i, ‖(supportedChart E inj mY).dy i f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have split := chart_norming (embed E mY) (embed_injective E inj mY) f
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq split.symm

private theorem drift_scalar_read (c ζ : ℝ) (a w : graph (embed E mY)) :
    (((c:ℂ)*ζ) • driftForm E inj mY η h sm cp) a w =
      ((c:ℂ)*ζ) * driftCommutator E inj mY η h sm cp a w := by
  change ((c:ℂ)*ζ) * driftForm E inj mY η h sm cp a w = _
  exact congrArg (fun z : ℂ => ((c:ℂ)*ζ) * z) (driftForm_apply E inj mY η h sm cp a w)

theorem physical_drift_payment [TopologicalSpace.SeparableSpace K]
    {c ζ ζmax Cη A : ℝ} (hch : |c| * ‖h‖ ≤ 1) (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax)
    (hη : ∀ y, |η y| ≤ Cη) (hA : 0 ≤ A)
    (J J₂ wide : (supportedChart E inj mY).Mask)
    (move : ∀ i u, driftComm _ (cutMul _ sm cp) (-h) i (J.value u) =
      J₂.value (driftComm _ (cutMul _ sm cp) (-h) i u))
    (pad : ∀ i v, ‖J₂.derivative i v‖ ≤ A * ‖wide.value v‖) :
    PhysicalDriftPayment E inj mY η h sm cp J J₂ wide c ζ ζmax Cη A := by
  exact physical_drift_source_paid (H := Lp K 2 μ) E inj mY η h sm cp hch hζ hζm hη hA
    (drift_dy_le E inj mY) J J₂ wide.value move pad (((c:ℂ)*ζ) • driftForm E inj mY η h sm cp)
    (drift_scalar_read E inj mY η h sm cp c ζ)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

/-- Use the derivative bound chosen at h₀ and top, before choosing the
cell, shift, or angular mode. The sign inside the moved commutator has
already been accounted for by the normalized payment. -/
theorem physical_literal_drift_payment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C α : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile)
    (c R : Phys) (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (top : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (j : ℕ) (hj : j ≤ top) (η : Phys → ℝ) (h : Phys) (small : ‖h‖ < h₀)
    (sm : ContDiff ℝ ∞ (fun y => η (y-h))) (cp : HasCompactSupport (fun y => η (y-h)))
    {cₛ ζmax Cη : ℝ} (hch : |cₛ| * ‖h‖ ≤ 1) (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax)
    (hη : ∀ y, |η y| ≤ Cη) :
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    PhysicalDriftPayment (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY η h sm cp
      (conormalDriftRadialGate Q ha mY (d j) (sg j) hh₀ j)
      (conormalDriftRadialGateShift Q ha mY (d j) (sg j) hh₀ j h)
      (conormalDriftRadialGate Q ha mY (d (j+1)) (sg (j+1)) hh₀ (j+1)) cₛ ζ ζmax Cη A := by
  intro d sg
  have pad := physical_rung_radial_derivative_pad_of_bound Γ Q ha mY ηs hηs c R Z ζ r_obs p q δg
    hδg hh₀ top bound j hj h small
  exact physical_drift_payment (conormalEvaluation Q α) (conormalEvaluation_injective Q ha)
    mY η h sm cp hch hζ hζm hη hA _ _ _
    (physical_driftRadialGate_move Q ha mY (d j) (sg j) hh₀ j h _ (cutMul _ sm cp)) pad

end ThermalCrystals.Ground.GroundCell
