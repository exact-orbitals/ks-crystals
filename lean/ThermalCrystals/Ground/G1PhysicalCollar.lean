import ThermalCrystals.Ground.G1PhysicalCollarStatements
import ThermalCrystals.Ground.G1SignedFieldAverage
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Function.L2Space

/-! # Off-centre field budgets for the regular first-tag potential -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- A translated radial reproduction identity gives an all-orders bound on the
regular potential tensor using the field energy on a fixed observation ball.
The kernel and the direction at the last slot stay fixed as `x` varies. -/
private theorem g1_norming_radial_tensor_budget {P κ : Phys → ℝ} (hP : ContDiff ℝ ∞ P) {r : ℝ}
    (hκ : GreenSmear r κ) (C : ℝ) (d : ℕ) (v : Fin (d + 1) → Phys) (x : Phys)
    (mean : ∀ᶠ y in 𝓝 x, (∫ t, P (y + t) ∂twoHoleRadialLaw κ) = P y - C)
    (R : ℝ) (hfit : ‖x‖ + r ≤ R) :
    |iteratedFDeriv ℝ (d + 1) P x v| ≤
      Real.sqrt (∫ t in closedBall (0 : Phys) R, |fderiv ℝ P t (v (Fin.last d))| ^ 2) *
        Real.sqrt (∫ t in closedBall (0 : Phys) r, |iteratedFDeriv ℝ d κ (-t) (Fin.init v)| ^ 2) := by
  let S := closedBall (0 : Phys) r
  let O := closedBall (0 : Phys) R
  let w := fun t : Phys => iteratedFDeriv ℝ d κ (-t) (Fin.init v)
  have origin : G1OriginTensorFormula volume (twoHoleRadialLaw κ) S d v w := by
    intro Q C' hQ hQmean
    exact norming_radial_tensor hQ hκ C' hQmean d v
  let e := MeasurableEquiv.addLeft x
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hsub : e '' S ⊆ O := by
    rintro z ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((norm_add_le x t).trans (by
      have htr : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
      linarith))
  have hF : Continuous (fun t : Phys => fderiv ℝ P t (v (Fin.last d))) :=
    (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw : Continuous w :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.init v)).continuous.comp
      (hκ.smooth.continuous_iteratedFDeriv (m := d) (by simp))).comp continuous_neg
  exact g1_offCentre_tensor_budget_holds volume (twoHoleRadialLaw κ) S O d v w origin
    P C hP x mean e he (fun _ => rfl) hsub
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2
      ((hF.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
      ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)))

end ThermalCrystals.Ground

/-! # Sharp support gives the cleared physical chart used by G1 -/

noncomputable section
open Set Metric

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy
open private greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- On the mask's sharp support, the actual one-tag increment agrees
throughout the cleared chart with the globally smooth restored potential
minus its value at zero. The equality is local in the tag variable but the
smooth representative retains the fixed original restoration centre. -/
private theorem g1_oneTag_eq_regular_on_support {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) {a t D : ℝ} (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (hp : p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let q := p.2.2.2
    let P := normingRegularTag M l hl G η X (fun i => (q i).1)
    EqOn (fun x => twoHoleOneTagIncrement M l hl g X x q) (fun x => P x - P 0) (ball 0 t) := by
  intro S X q P
  have hi := (le_max_right t ρ).trans_lt inj
  have hinj := (le_max_left t ρ).trans_lt inj
  have ei (x : Phys) (hx : ‖x‖ < t) (i : Fin n) :
      TorusDistGe S ρ ((q i).1 - (X + greenProjection S x)) := by
    have ex : dist (c + x) c ≤ t := by simpa [dist_eq_norm] using hx.le
    have exc := (twoHoleSupport_excludes_packets hl ex ((le_of_eq (dist_self R)).trans ht.le)
      fit fit hp i).1
    simpa only [greenProjection_add] using torusDist_of_notMem_packet (p := q i) exc
  have nu (x : Phys) (hx : ‖x‖ < t) (j) (s) (h : nucleusCell M l hl j s ≠ X) :
      TorusDistGe S ρ ((X + greenProjection S x) - nucleusCell M l hl j s) := by
    simpa only [greenProjection_add] using twoHole_nuclear_clearance M l hl sep
      (by linarith only [hx, clear] : ‖x‖ + ρ ≤ D) j s h
  have agree (x : Phys) (hx : ‖x‖ < t) : P x =
      twoHoleTaggedPotential M l hl g.value q (X + greenProjection S x) +
        twoHoleSiteCharge M l hl X * twoHolePoleCorrection g x - 2 * (pointShortMass η.profile / S.vol) := by
    have e := normingRegularTag_eq_regular M l hl hG g η hη hi X q x (hx.trans hinj) (ei x hx) (nu x hx)
    have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
    rwa [two, neg_mul, ← sub_eq_add_neg] at e
  intro x hx
  have hzero := agree 0 (by simpa using ht)
  have hx' := agree x (mem_ball_zero_iff.mp hx)
  dsimp only
  rw [hx', hzero, greenProjection_zero, add_zero]
  unfold twoHoleOneTagIncrement
  ring

end ThermalCrystals.Ground
namespace ThermalCrystals.Ground

/-- Checked physical radial-reproduction and translated-window estimate. -/
theorem g1_norming_radial_tensor_budget_holds : g1_norming_radial_tensor_budget_statement := by
  intro P κ hP r hκ C d v x mean R hfit
  exact g1_norming_radial_tensor_budget hP hκ C d v x mean R hfit

/-- Checked sharp-cutoff equality with the smooth one-tag representative. -/
theorem g1_oneTag_eq_regular_on_support_holds : g1_oneTag_eq_regular_on_support_statement := by
  intro Λ M l hl G hG g η ρ hη n hN c R a t D ht fit sep clear inj p hp
  exact g1_oneTag_eq_regular_on_support M l hl hG g η hη hN c R ht fit sep clear inj p hp

end ThermalCrystals.Ground
