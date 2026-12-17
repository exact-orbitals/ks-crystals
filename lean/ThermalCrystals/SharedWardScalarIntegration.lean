import ThermalCrystals.SharedWardSpectatorCancellation
import ThermalCrystals.SharedWardKineticStress
import ThermalCrystals.SmoothGateKinetic

/-! Signed integration by parts for regularized pair and restored-field potentials
of actual physical graph vectors, before removing the collision cutoff. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- The weak scalar Ward force equals the negative classical derivative of the
real potential in the tagged physical direction, tested against that same wave. -/
theorem scalar_force_ibp (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) {W : C(SectorConfig N,ℝ)}
    (G : GateKinetic.Derivatives S W) :
    let D := WardPilot.first S u i j
    (∫ x, (W x:ℂ) * tagMode i k x *
      (I * (S.momentum 0 k j : ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
      ∂fermionConfigMeasure S N) =
    -(∫ x, (G.d i j x:ℂ)*tagMode i k x*(conj (u x)*u x) ∂fermionConfigMeasure S N) := by
  intro D
  let Q := GateKinetic.mult S W u
  obtain ⟨qH,_⟩ := GateKinetic.graph_mult S G u hu
  have L := (sector_axis_pair_deriv S (tagModeKet S i (-k) u) Q qH.memH1 i j).sub
    (sector_axis_pair_deriv S (tagModeKet S i (-k) Q) u hu.memH1 i j)
  have slope := (tested_kinetic_deriv S i j k u Q hu.memH1).unique L
  rw [axisPairDerivative_eq_inner_first S _ Q qH.memH1,axisPairDerivative_eq_inner_first S _ u hu.memH1] at slope
  have read := (scalar_force_readout S i j k u Q hu.memH1 W (GateKinetic.mult_ae S W u)).2
  have comm : tagModeKet S i (-k) Q = GateKinetic.mult S W (tagModeKet S i (-k) u) := by
    apply Lp.ext
    filter_upwards [tagModeKet_ae S i (-k) Q,GateKinetic.mult_ae S W u,
      GateKinetic.mult_ae S W (tagModeKet S i (-k) u),tagModeKet_ae S i (-k) u] with x hQ hu' hg ht
    rw [hQ,hg,ht,show Q x = _ from hu']
    ring
  rw [show WardPilot.first S Q i j = _ from (GateKinetic.directional_product S G u hu i j).1,
    inner_add_right,comm,GateKinetic.mult_symm,add_sub_cancel_right] at slope
  have rep : inner ℂ (tagModeKet S i (-k) u) (GateKinetic.mult S (G.d i j) u) =
      ∫ x, (G.d i j x:ℂ)*tagMode i k x*(conj (u x)*u x) ∂fermionConfigMeasure S N := by
    change tagCross S i k u (GateKinetic.mult S (G.d i j) u) = _
    rw [tagCross_integral]
    apply integral_congr_ae
    filter_upwards [GateKinetic.mult_ae S (G.d i j) u] with x hx
    rw [hx]
    ring
  rw [slope,rep] at read
  exact neg_eq_iff_eq_neg.mp read.symm

end ThermalCrystals.SharedWard
