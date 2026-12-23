module

public import ThermalCrystals.Ground.TransportContactKernel
public import ThermalCrystals.Ground.TransportNuclearPotential
public import ThermalCrystals.CellMeasure

/-!
# Averages of a Green representative over the lifts

`average_greenRepresentative_eq`: the `η`-average of a representative over the lifts is the smear
potential. The averaged function is measurable, and the lifts are translated by lattice vectors.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## Torus facts -/

/-- A local representative is measurable: it is continuous off one point. -/
theorem measurable_greenRepresentative {S : Lattice} {G : Cell → ℝ}
    (Ĝ : GreenLocalRepresentative S G) : Measurable Ĝ.value :=
  measurable_of_continuousOn_compl_singleton 0 Ĝ.continuous

/-- Lattice vectors project to the origin. -/
theorem reducePosition_latticeVector (S : Lattice) (m : Fin 3 → ℤ) :
    reducePosition S (greenLatticeVector S m) = 0 := by
  change toCell (toCoord S (fromCoord S fun i => (m i : ℝ))) = 0
  rw [toCoord_fromCoord]
  funext i
  change ((m i : ℝ) : UnitAddCircle) = 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩

/-! ## One nucleus: the smear potential -/

/-- **The `η`-average of a representative over the lifts is the smear potential.** For a
periodic Green function `G`, any local representative `Ĝ`, a smooth radial smear `η` and every
`θ`, the function `y ↦ η(y) Ĝ(θ - [y])` (`[y] = reducePosition S y`) is integrable and its integral
is `smearPotential S G η θ`. -/
theorem average_greenRepresentative_eq {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (Ĝ : GreenLocalRepresentative S G) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η)
    (θ : Cell) :
    Integrable (fun y => η y * Ĝ.value (θ - reducePosition S y)) (volume : Measure Phys) ∧
      ∫ y, η y * Ĝ.value (θ - reducePosition S y) ∂(volume : Measure Phys) =
        smearPotential S G η θ := by
  set g : Cell → ℝ := fun ζ => Ĝ.value (θ - ζ) with hg_def
  have hmp := measurePreserving_sub_left_cell θ
  have hGint : Integrable Ĝ.value μcell := hG.1.congr Ĝ.ae_eq.symm
  have hgμ : Integrable g μcell := hmp.integrable_comp_of_integrable hGint
  have hgc : Integrable g (ENNReal.ofReal S.vol • μcell) := hgμ.smul_measure ENNReal.ofReal_ne_top
  have hloc : LocallyIntegrable (S.lift g) volume := locallyIntegrable_lift_of_cell S hgc
  have hint : Integrable (fun y => η y • S.lift g y) volume :=
    hloc.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.hasCompactSupport
  have hpair := greenPeriodize_pairing S hη.hasCompactSupport hint
  refine ⟨hint, ?_⟩
  change ∫ y, η y • S.lift g y = _
  rw [← hpair, smearPotential, greenConvolution]
  have hae : (fun ζ => Ĝ.value (θ - ζ)) =ᵐ[μcell] fun ζ => G (θ - ζ) :=
    hmp.quasiMeasurePreserving.ae_eq_comp Ĝ.ae_eq
  refine integral_congr_ae ((Measure.ae_smul_measure hae _).mono fun ζ hζ => ?_)
  change greenPeriodize S η ζ * Ĝ.value (θ - ζ) = G (θ - ζ) * greenPeriodize S η ζ
  rw [show Ĝ.value (θ - ζ) = G (θ - ζ) from hζ, mul_comm]

/-! ## The nuclear potential is measurable -/

section Nuclear

variable {Λ : Lattice}

attribute [local instance] NeutralMotif.fintypeSite

/-- The nuclear potential is measurable. -/
theorem measurable_nuclearPotential_reducePosition (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {S : Lattice} {G : Cell → ℝ} (Ĝ : GreenLocalRepresentative S G) :
    Measurable fun y : Phys => nuclearPotential M l hl Ĝ.value (reducePosition S y) := by
  have hv := measurable_greenRepresentative Ĝ
  unfold nuclearPotential
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun σ _ => ?_
  have hm : Measurable fun y : Phys => reducePosition S y - nucleusCell M l hl j σ :=
    (continuous_sub_right _).measurable.comp (measurable_reducePosition S)
  exact measurable_const.mul (hv.comp hm)

end Nuclear

end Transport

end ThermalCrystals.Ground
