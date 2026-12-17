import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphForm
import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference
import ThermalCrystals.Ground.TwoHoleTheoremMForcingCompatibility
import ThermalCrystals.Ground.LiftVaryingCoulombFlux
import ThermalCrystals.Ground.PhysicalSecondTagFlux

/-! # Carry the same X graph across the receiver form comparison -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem transportReferenceGraph {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (J : F →L[ℝ] H) (R : G →L[ℝ] F) {D : ℝ} (hD : 1 ≤ D)
    (norm : ‖R‖ ≤ Real.sqrt D) (u : energyGraph n (J.comp R)) :
    let E := J.comp R
    ∃ v : energyGraph n J, energyValue (n := n) J v = energyValue (n := n) E u ∧
      energyTransverse (n := n) J v = R.compLpL 2 volume (energyTransverse (n := n) E u) ∧
      (∀ i, energyGradient (n := n) J i v = energyGradient (n := n) E i u) ∧
      ‖v‖ ≤ Real.sqrt D * ‖u‖ := by
  intro E
  let q := R.compLpL 2 volume (energyTransverse (n := n) E u)
  let dx := fun i => energyGradient (n := n) E i u
  have val : J.compLpL 2 volume q = energyValue (n := n) E u :=
    fiber_comp R J (energyTransverse (n := n) E u)
  have weak : HasHilbertWeakGradientN (J.compLpL 2 volume q) (fun i => dx i) := by
    rw [val]
    exact energyValue_gradient E u
  let v := energyOf (n := n) J q dx weak
  have tr : energyTransverse (n := n) J v = q := rfl
  have gr (i : Fin n) : energyGradient (n := n) J i v = energyGradient (n := n) E i u := gradient_rowsOf q dx i
  refine ⟨v, val, tr, gr, ?_⟩
  have hd := zero_lt_one.trans_le hD
  have est : ‖q‖ ≤ Real.sqrt D * ‖energyTransverse (n := n) E u‖ :=
    (R.compLpL 2 volume).le_of_opNorm_le (R.norm_compLpL_le.trans norm) _
  have sq := pow_le_pow_left₀ (norm_nonneg _) est 2
  rw [mul_pow, Real.sq_sqrt hd.le] at sq
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity : 0 ≤ Real.sqrt D * ‖u‖)).mp
  rw [mul_pow, Real.sq_sqrt hd.le]
  have hu := energy_inner (n := n) E u u
  have hv := energy_inner (n := n) J v v
  simp only [tr, gr, real_inner_self_eq_norm_sq] at hu hv
  rw [hu, hv, mul_add]
  exact add_le_add sq (le_mul_of_one_le_left (by positivity) hD)

local instance varyingGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Convert only the y fibre of the X graph. This keeps the complete
kinetic X column and each X gradient. The norm cost is exactly the
comparison bound for the reference y graph. -/
theorem topZero_reference_graph (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {D : ℝ} (hD : 1 ≤ D)
    (bounds : ∀ᵐ y ∂volume, ∀ z : F, (1/D) * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z ∧
      inner ℝ (B y z) z ≤ D * ‖z‖ ^ 2)
    (u : energyGraph n ((energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap)) :
    let J := energyValue (n := 3) I
    let R := T.toGraph.toContinuousLinearMap
    let E := J.comp R
    ∃ v : energyGraph n J, energyValue (n := n) J v = energyValue (n := n) E u ∧
      energyTransverse (n := n) J v = R.compLpL 2 volume (energyTransverse (n := n) E u) ∧
      (∀ i, energyGradient (n := n) J i v = energyGradient (n := n) E i u) ∧
      ‖v‖ ≤ Real.sqrt D * ‖u‖ := by
  intro J R E
  have hd := zero_lt_one.trans_le hD
  have norm : ‖R‖ ≤ Real.sqrt D := by
    simpa only [one_div, inv_inv] using varyingGraph_norm I B T (one_div_pos.mpr hd)
      ((div_le_one hd).mpr hD) hD bounds
  exact transportReferenceGraph (n := n) J R hD norm u

end ThermalCrystals.Ground.LiftRegularity
