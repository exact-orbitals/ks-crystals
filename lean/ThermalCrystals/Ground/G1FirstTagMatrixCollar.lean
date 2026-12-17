import ThermalCrystals.Ground.G1FirstTagMatrixCollarStatements
import ThermalCrystals.Ground.TwoHoleFormLower
import ThermalCrystals.Ground.TwoHoleExteriorEnergy

/-! # Supply compact collar clearance and the bounded sharp field factor -/

noncomputable section
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

open private greenProjection_add isOpen_greenOffPole
  from ThermalCrystals.GreenLocalRepresentative
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy
open private packet_pair_clearance from ThermalCrystals.Ground.TwoHoleFormLower

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

theorem g1_firstTag_matrix_collar_holds : E.g1_firstTag_matrix_collar_statement := by
  intro η ρ hη c R Z ζ o δ i t D ht hfit hsep hDt X Y a U hXY
  have hxDist (x : Phys) (hx : ‖x‖ ≤ t) : dist (c+x) c ≤ t := by
    simpa [dist_eq_norm] using hx
  have hyDist (y : Phys) (hy : ‖y‖ ≤ t) : dist (R+y) R ≤ t := by
    simpa [dist_eq_norm] using hy
  refine ⟨?_, ?_, isOpen_greenOffPole S, ?_, ?_⟩
  · intro x hx q k
    have hR : dist R R ≤ t := by simpa only [dist_self] using ht.le
    let p : ColumnIndex' n := (0,0,0,q.val)
    have hpA : p ∈ twoHoleSupport (greenProjection S c) (greenProjection S R) ((δ/2)/(l:ℝ)) n :=
      q.property
    have hh := @twoHoleSupport_excludes_packets Λ l n hl c R (c+x) R t t t t (δ/2)
      (hxDist x hx.le) hR hfit hfit p hpA k
    have hp : q.val k ∉ twoHolePacketSet S (c+x) t := hh.1
    have hclear : TorusDistGe S t ((q.val k).1 - greenProjection S (c+x)) :=
      torusDist_of_notMem_packet hp
    rw [greenProjection_add S c x] at hclear
    exact hclear
  · intro x hx j b hb
    have hxt : ‖x‖ + t ≤ D := calc
      ‖x‖ + t = t + ‖x‖ := add_comm _ _
      _ ≤ t + t := add_le_add le_rfl hx.le
      _ ≤ D := hDt
    have hh := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := t) hsep hxt j b hb
    have hclear := TorusDistGe.ne_zero ht hh
    rw [greenProjection_add S c x] at hclear
    exact hclear
  · intro y hy x hx
    have htx : ‖x‖ ≤ t := (mem_ball_zero_iff.mp hx).le.trans (by linarith)
    have hty : ‖y‖ ≤ t := (mem_ball_zero_iff.mp hy).le.trans (by linarith)
    have hh : Disjoint (twoHolePacketSet S (c+x) t) (twoHolePacketSet S (R+y) t) :=
      disjoint_twoHolePacketSet (hl := hl) (δ := δ/2) (hxDist x htx) (hyDist y hty) hfit hfit hXY
    have hgap := TorusDistGe.ne_zero (show 0 < t + t by positivity) (packet_pair_clearance hh)
    change greenProjection S (R - c + y - x) ≠ 0
    rw [show R - c + y - x = (R + y) - (c + x) by abel,
      ThermalCrystals.PhysicalBoundary.greenProjection_sub S (R+y) (c+x)]
    exact hgap
  · let F := E.twoHoleFieldSymbol η c R Z ζ o
    let z := ((8 * δ) / (2 : ℝ)^i) / (l : ℝ)
    let A := twoHoleSupport X Y a n
    let W := E.twoHoleWeightRep η hη c R Z ζ o 1 0
    have hFrep : F = fun p => W p.2.2.2 := by
      funext p
      change E.twoHoleFieldFn η c R Z ζ o (fun k => (p.2.2.2 k).1) =
        E.twoHoleWeightFn η c R Z ζ o 1 0 (fun k => (p.2.2.2 k).1)
      simp only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one]
    have hFm : Measurable F := by
      rw [hFrep]
      exact W.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hFpos (p : ColumnIndex' n) : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ o _
    have hFabs (p : ColumnIndex' n) : |twoHoleSmooth X Y z n p / F p| ≤ 1 := by
      have hp : 0 < F p := zero_lt_one.trans_le (hFpos p)
      rw [abs_div, abs_of_pos hp, div_le_one hp]
      exact (abs_twoHoleSmooth_le X Y z n p).trans (hFpos p)
    change BddSymbol (A.indicator (fun p => twoHoleSmooth X Y z n p / F p))
    refine ⟨((measurable_twoHoleSmooth _ _ _ _).div hFm).indicator
      (measurableSet_twoHoleSupport _ _ _ _), 1, ?_⟩
    intro p
    by_cases hp : p ∈ A
    · simpa only [indicator_of_mem hp] using hFabs p
    · simp only [indicator_of_notMem hp, abs_zero, zero_le_one]

end ThermalCrystals.Ground.GroundCell
